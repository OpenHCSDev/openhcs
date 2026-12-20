"""Runtime artifact binding authorities for CellProfiler modules."""

from __future__ import annotations
from collections.abc import Callable, Mapping, Sequence
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.context.processing_context import ExecutingContext

from openhcs.core.boundary_coercion import require_instance

from dataclasses import dataclass, replace
from enum import Enum
import inspect
from typing import TypeAlias, get_origin

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.function_patterns import (
    InvocationArtifactInputEdgePlan,
    MainFlowInputProjection,
)
from arraypipe.callable.variable_component_stack_requirement import VariableComponentStackRequirementRequest
from arraypipe.measurements.measurement_table_joins import shared_measurement_row_axis_domain
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
)
from arraypipe.object_labels.object_label_variants import ObjectLabelSet
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.payload.runtime_plane_projection import RuntimeSliceProjectableValue
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSliceProjectableValue,
    SourceBindingPlaneAxis,
)
from arraypipe.array_callable.object_label_execution_modes import object_label_input_execution_mode_from_callable
from arraypipe.array_steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
    RuntimeFunctionOutput,
    RuntimePayload,
)

from openhcs.interop.cellprofiler.image_normalization import (
    attach_source_image_provenance,
    normalize_cellprofiler_image_payload,
)
from openhcs.interop.cellprofiler.runtime.adapter import (
    CellProfilerRuntimeAdapter,
)

from functools import singledispatch
from arraypipe.artifacts.payloads import NoMainFlowOutput


@singledispatch
def coerce_cp_callable_argument(value: object) -> RuntimeCallableArgument:
    raise TypeError(f"Unsupported RuntimeCallableArgument payload: {type(value).__name__}")

@coerce_cp_callable_argument.register(
    type(None) | bool | int | float | str | Enum
    | RuntimeSliceProjectableValue | RuntimeArrayData | ExecutingContext
)
def _(value: RuntimeCallableArgument) -> RuntimeCallableArgument:
    return value

@coerce_cp_callable_argument.register(bytes | bytearray)
def _(value: bytes | bytearray) -> RuntimeCallableArgument:
    raise TypeError(f"Unsupported RuntimeCallableArgument payload: {type(value).__name__}")

@coerce_cp_callable_argument.register(Mapping)
def _(value: Mapping[str, object]) -> RuntimeCallableArgument:
    return {str(k): coerce_cp_callable_argument(v) for k, v in value.items()}

@coerce_cp_callable_argument.register(tuple)
def _(value: tuple[object, ...]) -> RuntimeCallableArgument:
    return tuple(coerce_cp_callable_argument(v) for v in value)

@coerce_cp_callable_argument.register(Sequence)
def _(value: Sequence[object]) -> RuntimeCallableArgument:
    return [coerce_cp_callable_argument(v) for v in value]


CellProfilerMainFlowItem: TypeAlias = RuntimePayload | RuntimeSliceProjectableValue
CellProfilerFunctionOutput: TypeAlias = (
    CellProfilerMainFlowItem
    | NoMainFlowOutput
    | tuple[CellProfilerMainFlowItem, ...]
)


@singledispatch
def _coerce_cp_main_flow_item(value: object) -> CellProfilerMainFlowItem:
    raise TypeError(f"Unsupported RuntimeFunctionOutput payload: {type(value).__name__}")

@_coerce_cp_main_flow_item.register(RuntimePayload)
def _(value: RuntimePayload) -> CellProfilerMainFlowItem:
    return value


@_coerce_cp_main_flow_item.register(RuntimeSliceProjectableValue)
def _(value: RuntimeSliceProjectableValue) -> CellProfilerMainFlowItem:
    return value


@singledispatch
def coerce_cp_function_output(value: object) -> CellProfilerFunctionOutput:
    return _coerce_cp_main_flow_item(value)

@coerce_cp_function_output.register(NoMainFlowOutput)
def _(value: NoMainFlowOutput) -> CellProfilerFunctionOutput:
    return value

@coerce_cp_function_output.register(tuple)
def _(value: tuple[object, ...]) -> CellProfilerFunctionOutput:
    return tuple(_coerce_cp_main_flow_item(item) for item in value)


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeInputBindingRequest:
    """Exact compiled artifact context for one callable invocation."""

    adapter: CellProfilerRuntimeAdapter
    kwargs: RuntimeCallableKwargs
    current_image: ImagePayload
    selected_object_inputs: tuple[ArtifactSpec, ...] | None = None

    @classmethod
    def for_image(
        cls,
        adapter: CellProfilerRuntimeAdapter,
        current_image: object,
        *,
        kwargs: RuntimeCallableKwargs | None = None,
    ) -> RuntimeInputBindingRequest:
        """Build an input-binding request for one image carrier."""
        return cls(
            adapter=adapter,
            kwargs={} if kwargs is None else kwargs,
            current_image=ImagePayload.of(current_image),
        )

    def __post_init__(self) -> None:
        declared_inputs = self.adapter.request.selected_artifact_input_specs()
        if self.selected_object_inputs is None:
            return
        declared_refs = declared_inputs.ref_set()
        selected_refs = ArtifactSpecCollection(self.selected_object_inputs).ref_set()
        if not selected_refs.issubset(declared_refs):
            raise ValueError(
                "Selected object inputs must belong to the callable input "
                f"set, got undeclared refs {selected_refs - declared_refs!r}."
            )

    def require_string_kwarg(self, name: str) -> str:
        """Return one required non-empty string from this exact invocation."""

        value = self.kwargs.get(name)
        if not isinstance(value, str) or not value.strip():
            raise ValueError(f"{self.module_name} requires non-empty kwarg {name!r}.")
        return value

    @property
    def module_name(self) -> str:
        """Return the nominal module name carried by the callable contract."""

        module_name = self.adapter.request.require_callable_contract().module_name
        if not isinstance(module_name, str) or not module_name:
            raise ValueError("CellProfiler callable contract requires a module name.")
        return module_name

    @property
    def declared_inputs(self) -> ArtifactSpecCollection:
        """Return active compiled input declarations in callable ABI order."""

        return self.adapter.request.selected_artifact_input_specs()

    @property
    def input_edges(self) -> tuple[InvocationArtifactInputEdgePlan, ...]:
        """Return exact compiled input occurrences in declaration order."""

        return tuple(self.adapter.request.artifact_inputs.values())

    def input_edge_for_spec(
        self,
        spec: ArtifactSpec,
    ) -> InvocationArtifactInputEdgePlan:
        """Return one value-equivalent compiled occurrence for a declaration."""

        edge = self.adapter.request.require_artifact_input_edge(spec.ref())
        if edge.spec != spec:
            raise ValueError(
                f"{self.module_name} compiled input occurrence drifts from its "
                f"declared spec {spec!r}: {edge.spec!r}."
            )
        return edge

    @property
    def parameter_input_edges(self) -> tuple[InvocationArtifactInputEdgePlan, ...]:
        """Return compiled input edges that bind exact callable parameters."""

        return tuple(
            edge
            for edge in self.input_edges
            for _param in edge.spec.as_parameter_binding_tuple()
        )

    @property
    def object_inputs(self) -> tuple[ArtifactSpec, ...]:
        """Return the exact object inputs selected for this binding pass."""

        inputs = (
            self.declared_inputs.specs
            if self.selected_object_inputs is None
            else self.selected_object_inputs
        )
        return ArtifactSpecCollection(inputs).of_artifact_type(ObjectLabelsArtifactType)

    @property
    def unbound_object_inputs(self) -> tuple[ArtifactSpec, ...]:
        """Return object inputs not already owned by the special-input ABI."""

        parameter_refs = frozenset(
            edge.spec.ref() for edge in self.parameter_input_edges
        )
        return tuple(
            spec for spec in self.object_inputs if spec.ref() not in parameter_refs
        )

    @property
    def image_inputs(self) -> tuple[ArtifactSpec, ...]:
        """Return image artifacts assigned to special-input parameters."""

        return tuple(
            edge.spec
            for edge in self.parameter_input_edges
            if edge.spec.artifact_type is ImageArtifactType
        )

    @property
    def primary_image_inputs(self) -> tuple[ArtifactSpec, ...]:
        """Return image declarations carried by the ordinary main image argument."""

        parameter_refs = frozenset(
            edge.spec.ref() for edge in self.parameter_input_edges
        )
        return tuple(
            spec
            for spec in self.declared_inputs.of_artifact_type(ImageArtifactType)
            if spec.ref() not in parameter_refs
        )

    def with_object_inputs(
        self,
        object_inputs: tuple[ArtifactSpec, ...],
    ) -> RuntimeInputBindingRequest:
        """Restrict object binding to an exact compiled input subset."""

        return replace(self, selected_object_inputs=object_inputs)

    @property
    def func(self) -> Callable[..., object]:
        """Return the canonical callable owned by the compiled contract."""
        raw_fn = self.adapter.request.require_callable_contract().resolve_canonical_raw_callable()
        if not callable(raw_fn):
            raise TypeError(f"Expected callable contract target, got {type(raw_fn).__name__}")
        return raw_fn

    @property
    def declared_measurement_specs(self) -> tuple[ArtifactSpec, ...]:
        """Return measurement artifacts explicitly declared for this runtime binding."""
        return tuple(
            spec
            for spec in self.declared_inputs
            if spec.artifact_type is MeasurementsArtifactType
        )

    def declared_measurement_tables(self) -> tuple[MeasurementTable, ...]:
        """Return measurement tables from artifacts explicitly declared as inputs."""
        measurement_specs = self.declared_measurement_specs
        if not measurement_specs:
            return ()
        tables: list[MeasurementTable] = []
        slice_axis = MeasurementRowAxisField.SLICE_INDEX
        for spec in measurement_specs:
            spec_tables = tuple(
                require_instance(record.data, MeasurementTable)
                for record in self.adapter.artifact_input_records(
                    spec.name,
                    MeasurementsArtifactType,
                )
            )
            shared_measurement_row_axis_domain(spec.name, spec_tables, slice_axis)
            tables.extend(spec_tables)
        return tuple(tables)

    def main_flow_value(
        self,
        spec: ArtifactSpec,
        *,
        projection: MainFlowInputProjection = (
            MainFlowInputProjection.DECLARED_SOURCE_IMAGE
        ),
    ) -> RuntimeCallableArgument:
        """Project one exact callable input from the current OpenHCS image flow."""

        current_image = self.current_image
        if projection.passes_complete_payload:
            return current_image
        return current_image.project_main_flow_input(
            spec,
            primary_image_inputs=self.primary_image_inputs,
        )

    def stack_broadcast_source_value(
        self,
        source_ref: ArtifactSpecRef,
    ) -> RuntimeCallableArgument:
        """Resolve the exact image payload owning a stack-broadcast input."""

        if source_ref.artifact_type is not ImageArtifactType:
            raise TypeError(
                f"{self.module_name} stack-broadcast source {source_ref!r} must "
                "be an image artifact."
            )
        if source_ref in self.declared_inputs.ref_set():
            source_spec = self.declared_inputs.by_ref(source_ref)
            source_edge = self.input_edge_for_spec(source_spec)
            return normalize_cellprofiler_image_payload(
                attach_source_image_provenance(
                    source_edge.spec.name,
                    self.artifact_value(source_edge),
                )
            )

        return self.current_image.project_stack_broadcast_source(
            source_ref,
            module_name=self.module_name,
        )

    def admitted_input_spec(
        self,
        edge: InvocationArtifactInputEdgePlan,
    ) -> ArtifactSpec:
        """Admit an exact input against the current selected declarations."""

        spec = edge.spec
        declared = self.declared_inputs.by_ref(spec.ref())
        if declared != spec:
            raise ValueError(
                f"{self.module_name} does not declare artifact input {spec.ref()!r}."
            )
        return spec

    def artifact_value(
        self,
        edge: InvocationArtifactInputEdgePlan,
    ) -> RuntimeCallableArgument:
        """Resolve one declaration from exactly one compiled runtime authority."""

        spec = self.admitted_input_spec(edge)
        source_plan = self.adapter.request.source_binding_plan
        source_binding = source_plan.binding_for_artifact_ref(spec.ref())
        source_artifact_binding = (
            edge.for_edge_artifact_value(source_binding)
        )
        primary_projection = (
            edge.main_flow_projection if source_artifact_binding is None else None
        )
        runtime_edge = (
            edge.unprojected_storage_edge(primary_projection)
        )
        authority_count = sum(
            (
                source_artifact_binding is not None,
                runtime_edge is not None,
                primary_projection is not None,
            )
        )
        if authority_count != 1:
            raise ValueError(
                f"{self.module_name} input {spec.ref()!r} must resolve through "
                "exactly one source binding, main-flow payload, or compiled input "
                f"edge; found {authority_count}."
            )
        if source_artifact_binding is not None:
            value = coerce_cp_callable_argument(
                replace(
                    self.adapter.request, source_payload=self.current_image,
                ).source_artifact_payload(spec.ref())
            )
        elif runtime_edge is not None:
            runtime_input = self.adapter.request.runtime_artifact_input(
                runtime_edge,
                backend=self.adapter.backend,
            )
            value = coerce_cp_callable_argument(
                runtime_input.composed_value(
                    runtime_input.records(
                        self.adapter.request.context.runtime_value_store
                    )
                )
            )
        else:
            main_flow_projection = edge.main_flow_projection
            if main_flow_projection is None:
                raise ValueError(
                    f"{self.module_name} input {spec.ref()!r} consumes main flow "
                    "without a compiled projection."
                )
            value = self.main_flow_value(
                spec,
                projection=main_flow_projection,
            )
        return value

    def artifact_value_for_spec(
        self,
        spec: ArtifactSpec,
    ) -> RuntimeCallableArgument:
        """Resolve a declaration whose occurrences share one runtime authority."""

        return self.artifact_value(self.input_edge_for_spec(spec))

    @staticmethod
    def build_object_label_set_from_image(
        spec: ArtifactSpec,
        value: ImagePayload,
    ) -> ObjectLabelSet:
        metadata = value.metadata
        return SourceImageObjectLabelBuildRequest(
            image=value,
            labels=value.data,
            plane_projection=RuntimePlaneAxisValueProjection.from_source_declaration(
                metadata.plane_axis,
                metadata.source_provenance,
            ),
        ).label_set(
            name=spec.name,
            source_image_name=spec.name,
        )

    def object_label_set_for_value(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> ObjectLabelSet:
        return require_instance(
            value, ImagePayload, "object-label artifact"
        ).record_as_object_label_set(self, spec)

    @staticmethod
    def normalized_image_runtime_input_value(
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> RuntimeCallableArgument:
        return normalize_cellprofiler_image_payload(
            attach_source_image_provenance(spec.name, value)
        )

    @staticmethod
    def measurement_rows_runtime_input_value(
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> RuntimeCallableArgument:
        if not isinstance(value, MeasurementTable):
            raise TypeError(
                f"Measurement artifact {spec.name!r} requires a "
                f"MeasurementTable, got {type(value).__name__}."
            )
        return value.rows

    def label_payload_for(self, spec: ArtifactSpec) -> ObjectLabelValue:
        return self.object_label_set_for_value(
            spec, self.artifact_value_for_spec(spec)
        )

    def label_argument_for(
        self,
        spec: ArtifactSpec,
        parameter_name: str,
    ) -> ObjectLabelValue:
        """Bind the nominal object-label artifact without erasing its semantics."""

        del parameter_name
        return self.project_label_argument(self.label_payload_for(spec))

    def project_label_argument(self, payload: ObjectLabelValue) -> ObjectLabelValue:
        """Project an already resolved label payload to this invocation's plane."""
        execution_mode = object_label_input_execution_mode_from_callable(self.func)
        stack_requirement = (
            self.adapter.request.require_callable_contract().variable_component_stack_requirement
        )
        image_stack_required = (
            stack_requirement is not None
            and stack_requirement.is_required(
                VariableComponentStackRequirementRequest(
                    func=self.func,
                    kwargs=self.kwargs,
                )
            )
        )
        if execution_mode.preserves_full_stack(
            image_stack_required=image_stack_required
        ):
            return payload
        return payload.plane_axis.project_current_plane_labels(self, payload)

    def current_plane_relationship_for(
        self, spec: ArtifactSpec
    ) -> RuntimeCallableArgument:
        """Return a relationship payload projected to the invocation plane."""
        relationship = self.adapter.get_relationship(
            spec.name,
        )
        plane_index = self.relationship_runtime_slice_index()
        if plane_index is None:
            return relationship
        return relationship.handle_current_plane_relationship_for(self, plane_index)

    def project_leading_plane_labels(
        self,
        payload: ObjectLabelValue,
    ) -> ObjectLabelValue:
        plane_count = payload.declared_plane_count()
        if plane_count is None:
            raise ValueError(
                "Slice-aligned object labels require a declared plane count."
            )
        plane_index = payload.plane_axis.plane_index(
            self.adapter,
            payload.source_aliases,
        )
        if plane_index is None:
            return payload
        projection = RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=payload.plane_axis,
            source_aliases=payload.source_aliases,
            plane_index=plane_index,
            axis_size=plane_count,
        )
        return require_instance(
            RuntimeSliceProjection.value_for_slice(payload, projection),
            ObjectLabelValue,
            label="projected object labels",
        )

    # Cross-package hook invoked by arraypipe's project_current_plane_labels
    _project_leading_plane_labels = project_leading_plane_labels

    def relationship_runtime_slice_index(self) -> int | None:
        """Return the relationship row slice index for true runtime-slice groups."""
        plane_index = self.adapter.runtime_slice_plane_index()
        if plane_index is None:
            return None
        if self.object_inputs_projected_by_source_binding_axis():
            return None
        return plane_index

    def object_inputs_projected_by_source_binding_axis(self) -> bool:
        """Return whether object inputs are already scoped by source binding."""
        return any(
            labels.plane_axis.matches_leading_plane_axis(SourceBindingPlaneAxis)
            and labels.source_aliases_select_one_plane()
            for labels in map(self.label_payload_for, self.object_inputs)
        )

    def runtime_value(
        self,
        edge: InvocationArtifactInputEdgePlan,
        *,
        for_parameter: bool = False,
    ) -> RuntimeCallableArgument:
        """Load one declared runtime artifact for callable binding."""

        spec = edge.spec
        return spec.artifact_type.handle_runtime_value(
            spec, edge, self, for_parameter, RuntimeCallableArgument
        )

    def runtime_value_for_spec(
        self,
        spec: ArtifactSpec,
    ) -> RuntimeCallableArgument:
        """Load a declaration whose occurrences share one runtime authority."""

        return self.runtime_value(self.input_edge_for_spec(spec))

    def bind_parameters(self) -> dict[str, RuntimeCallableArgument]:
        """Bind compiled input edges to exact callable parameters."""

        signature = inspect.signature(self.func, eval_str=True)
        edges_by_parameter: dict[str, list[InvocationArtifactInputEdgePlan]] = {}
        for edge in self.parameter_input_edges:
            parameter_name = edge.spec.parameter_name
            if parameter_name is None:
                raise RuntimeError("Parameter input edge lost its compiled name.")
            if parameter_name not in signature.parameters:
                raise ValueError(
                    f"{self.module_name} compiled input edge targets absent callable "
                    f"parameter {parameter_name!r}."
                )
            edges_by_parameter.setdefault(parameter_name, []).append(edge)
        bound: dict[str, RuntimeCallableArgument] = {}
        for parameter_name, edges in edges_by_parameter.items():
            parameter = signature.parameters[parameter_name]
            values = tuple(
                self.runtime_value(edge, for_parameter=True)
                for edge in edges
            )
            accepts_sequence = get_origin(parameter.annotation) in (
                Sequence,
                tuple,
                list,
            )
            if accepts_sequence:
                bound[parameter_name] = values
            elif len(values) == 1:
                bound[parameter_name] = values[0]
            elif len(values) > 1:
                if any(
                    edge.spec.artifact_type.handle_bind_parameters for edge in edges
                ):
                    raise TypeError(
                        f"{self.module_name} scalar runtime input "
                        f"{parameter_name!r} can align repeated inputs "
                        "only for image artifacts."
                    )
                bound[parameter_name] = AlignedImageStack(values)
            else:
                raise ValueError(
                    f"{self.module_name} compiled parameter {parameter_name!r} "
                    "has no artifact input edges."
                )
        return bound

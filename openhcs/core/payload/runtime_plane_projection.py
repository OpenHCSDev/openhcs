"""Nominal runtime plane projection semantics."""

from __future__ import annotations
from abc import ABC
from abc import abstractmethod
from dataclasses import dataclass, replace
import numpy as np
from arraybridge.devices import Device
from metaclass_registry import AutoRegisterMeta
from collections.abc import Callable, Sequence
from typing import Any, ClassVar, cast
from typing import Self

from openhcs._presence import OptionalPresence
from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.payload.plane_provenance import PlaneMetadata, PlaneProvenance
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.source.source_image_provenance import SourceImageProvenance



class RuntimeSliceProjectableValue(ABC):
    """A runtime value that owns how it splits into runtime slices.

    Every owned runtime value family joins this ABC; ``RuntimeSliceProjection``
    only handles foreign values (arrays, containers, primitives) itself.
    """

    def runtime_slice_count(self) -> int | None:
        """Return the declared runtime-slice count, or None without that axis."""
        return self.declared_plane_axis.runtime_slice_count_for(self)

    def preserved_runtime_slice_context(self) -> RuntimePlaneAxisValueProjection | None:
        """Return the preserved runtime-slice projection declared by this value."""
        slice_count = self.runtime_slice_count()
        if slice_count is None:
            return None
        return RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis,
            axis_size=slice_count,
        )

    def _non_slice_axis_runtime_slice_count(self) -> int | None:
        """Return the runtime-slice count when this value's axis is not runtime_slice."""
        return None

    def _slice_axis_runtime_slice_count(self) -> int | None:
        """Return the runtime-slice count when this value's axis is runtime_slice."""
        return None

    def _value_for_non_slice_axis(
        self, context: RuntimePlaneAxisValueProjection
    ) -> Any:
        """Project this value for a non-runtime-slice axis context."""
        del context
        return self

    def _value_for_runtime_slice_axis(
        self, context: RuntimePlaneAxisValueProjection
    ) -> Any:
        """Project this value for a runtime-slice axis context."""
        del context
        return self

    def materialization_plane_projection(
        self,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return an explicit plane projection carried for materialization, if any."""
        return None

    @property
    def declared_plane_axis(self) -> type[RuntimePlaneAxis]:
        """Return the leading plane axis this value declares."""
        return NoPlaneAxis

    _default_image_metadata_factory: ClassVar[Callable[[], PlaneMetadata] | None] = None

    @classmethod
    def register_default_image_metadata(
        cls, factory: Callable[[], PlaneMetadata]
    ) -> None:
        cls._default_image_metadata_factory = factory

    @property
    def image_metadata(self) -> PlaneMetadata:
        """Return the plane metadata this value carries; only images carry any."""
        factory = RuntimeSliceProjectableValue._default_image_metadata_factory
        if factory is None:
            raise RuntimeError(
                "RuntimeSliceProjectableValue default image metadata factory not registered."
            )
        return factory()

    @property
    def array_data(self) -> object:
        """Return the array a writer stores for this value; only images unwrap."""
        return self

    def scalar_source_provenance(self) -> PlaneProvenance:
        """Return the source provenance of this value read as one runtime slice."""
        return self.image_metadata.source_provenance

    def slice_source_provenances(self) -> tuple[PlaneProvenance, ...]:
        """Return the source provenance of each runtime slice, without reading pixels."""

        count = self.runtime_slice_count()
        metadata = self.image_metadata
        provenance = metadata.source_provenance
        if count is None:
            return (provenance,)
        if metadata.axis_position(ColourAxis) == 0:
            raise ValueError(
                "Image metadata cannot declare the same leading axis as both "
                "plane and channel."
            )
        return tuple(provenance.for_source_plane(index) for index in range(count))

    def value_for_slice(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        """Return the value for one selected plane of ``context``'s axis."""
        return context.axis.project_value_for_slice(self, context)

    def identity_projected_value(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        """Return the value stamped with one execution slice's identity."""
        del context
        return self

    def full_stack_value(self) -> object:
        """Return the value a whole-stack callable receives."""
        return self

    def aligned_value(self, resolver: AlignedImageStackKwargResolver) -> object:
        """Return the value bound beside one slice of an aligned image stack."""
        del resolver
        return self

    def alignment_slices(self) -> tuple[object, ...]:
        """Return this value split into the slices of an aligned invocation."""
        return (self,)

    def output_slices(self) -> tuple[object, ...]:
        """Return the scalar values this value publishes as outputs."""
        return self.alignment_slices()

    def map_slices(self, transform: Callable[[Any], Any]) -> Any:
        """Apply ``transform`` to each separately stored member, keeping alignment.

        A value without separately stored members is transformed as a whole.
        """
        return transform(self)

    def stored_slices(self) -> tuple[object, ...]:
        """Return the separately stored members ``map_slices`` transforms."""
        return (self,)

    def wrap_raw_output(self, raw_data: object) -> object:
        """Wrap a raw array result back into this value's type, preserving context.

        Returns ``raw_data`` unchanged when this value has no context worth
        preserving (no mask, no metadata).  Image payloads override this to
        call ``with_pixels``.
        """
        return raw_data

    def unwrap_aligned_runtime_values(self, artifact_type: Any) -> object:
        """Unwrap slice-aligned RuntimeValues; scalar values stay as-is."""
        del artifact_type
        return self

    def normalize_output_plan_payload(
        self, kind: Any, plan: Any, *, axis_id: str
    ) -> object:
        """Normalize slice-aligned payloads for ``plan``; scalar values stay as-is."""
        del kind, plan, axis_id
        return self

    def bind_compiled_object_label_name(self, kind: Any, name: str) -> object:
        """Bind compiled artifact identity for scalar object labels."""
        return kind._bind_compiled_name(name, self)

    def contextualized_output(
        self,
        kind: Any,
        source: object,
        target: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> object:
        """Return this returned value contextualized as an output of ``kind``."""
        return kind.contextualize_value(source, self, target, plane_projection)

    def handle_current_plane_relationship_for(self, owner, plane_index):
        """Dispatch behavior for current_plane_relationship_for."""
        return self.project_runtime_slice(plane_index)

    def relationship_plane_records(
        self,
        owner: Any,
        label_plane_count: int,
        relationship_name: str,
        record_cls: Any,
    ) -> Any:
        """Project this aligned relationship value onto label planes."""
        if self.slice_count != label_plane_count:
            raise ValueError(
                f"Relationship input {relationship_name!r} carries {self.slice_count} "
                f"runtime slices for {label_plane_count} label planes."
            )
        projected_records = []
        for plane_index, relationship in enumerate(self.slices):
            if relationship.payload.slice_count not in (None, 1):
                raise ValueError(
                    "Slice-aligned relationship records must be payload-local, "
                    f"got slice_count={relationship.payload.slice_count!r}."
                )
            if relationship.payload.slice_indices and any(
                slice_index != 0 for slice_index in relationship.payload.slice_indices
            ):
                raise ValueError(
                    "Slice-aligned relationship records must use payload-local slice_index 0."
                )
            projected_records.append(record_cls(relationship, plane_index=plane_index))
        return owner(records=tuple(projected_records))

    def handle_relationship_pairs_by_slice(self) -> tuple[dict[int | None, tuple[tuple[int, int], ...]], int | None]:
        """Dispatch behavior for relationship_pairs_by_slice."""
        payload = self.payload
        sliced_pairs = payload.runtime_slice_pairs()
        if sliced_pairs is None:
            return ({None: tuple(zip(payload.source_ids, payload.target_ids, strict=True))}, None)
        return (dict(sliced_pairs), payload.slice_count)

    def align_for_measurement_image(
        self,
        image_payload: Any,
        *,
        raw_labels: Any,
        label_payload: Any = None,
    ) -> Any:
        """Align these labels into ``image_payload``'s declared source domain."""
        return image_payload.align_measurement_labels(
            raw_labels,
            label_payload=label_payload,
        )

    def validate_for_measurement_image(
        self,
        image_payload: Any,
        *,
        raw_labels: Any,
        label_payload: Any,
        validate_dense_pair: Any,
    ) -> None:
        """Validate shape alignment against ``image_payload``."""
        image_payload.validate_measurement_alignment(
            raw_labels,
            label_payload=label_payload,
            validate_dense_pair=validate_dense_pair,
        )

    def convert_for_invocation(
        self,
        *,
        source_memory_type: str,
        target_memory_type,
        target_device,
    ) -> object:
        """Convert this runtime value onto a compiled invocation's input domain."""
        del source_memory_type, target_memory_type, target_device
        return self

    def as_flat_columnar_rows(self) -> Any:
        """Return this value when it is a single schema-bearing columnar table."""
        raise TypeError(
            "CellProfiler measurement outputs must be schema-bearing "
            f"ColumnarRows, got {type(self).__name__}."
        )

    def as_measurement_table_rows(self, concatenated_cls: Any) -> Any:
        """Return schema-bearing measurement table rows for this runtime value."""
        del concatenated_cls
        return self.as_flat_columnar_rows()

    def canonical_relationships_for(
        self,
        recorder: Any,
        spec: Any,
        declaration: Any,
    ) -> tuple[Any, ...]:
        """Normalize this runtime value into canonical directed relationships."""
        raise TypeError(
            f"Callable {recorder.request.callable_contract.function_name!r} "
            f"relationship output {spec.name!r} "
            "must be ObjectRelationship or DirectedObjectRelationshipPayload, "
            f"got {type(self).__name__}."
        )

    def profile_payload_fields(self, prefix: str) -> dict[str, Any]:
        """Return cheap payload shape/size fields for CellProfiler runtime profiling."""
        data = self.array_data
        data_array = data if isinstance(data, np.ndarray) else None
        return {
            f"{prefix}_type": type(data).__name__,
            f"{prefix}_shape": None if data_array is None else data_array.shape,
            f"{prefix}_nbytes": None if data_array is None else int(data_array.nbytes),
        }

    def aligned_stack_label_slices(
        self,
        slice_count: int,
        *,
        label_payload: Any,
        project_plane: Any,
    ) -> tuple[Any, ...]:
        """Project scalar/plane-scoped labels onto an aligned stack's slices."""
        if label_payload is None or label_payload.runtime_slice_plane_count() != slice_count:
            raise ValueError(
                "AlignedImageStack measurement images require labels with a declared "
                "plane-scoped runtime-slice axis."
            )
        return tuple(
            label_payload.with_projected_plane(
                project_plane(label_payload.labels, index, plane_count=slice_count),
                index,
            )
            for index in range(slice_count)
        )


class RuntimeSliceCountRuntimeSliceProjectableValue(RuntimeSliceProjectableValue):
    """Shared runtime_slice_count override beneath RuntimeSliceProjectableValue."""

    def runtime_slice_count(self) -> int | None:
        return self.slice_count


class RuntimeSliceIndexedValue(RuntimeSliceProjectableValue):
    """A value whose runtime-slice projection selects one slice index."""

    @abstractmethod
    def project_runtime_slice(self, slice_index: int) -> object:
        """Return the value represented by one runtime-slice index."""

    def _value_for_runtime_slice_axis(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        return self.project_runtime_slice(context.require_plane_index())

    def aligned_value(self, resolver: AlignedImageStackKwargResolver) -> object:
        return self.value_for_slice(resolver.projection_axis)

    def handle_distance_rows(self):
        """Dispatch behavior for distance_rows."""
        return self


class RuntimeSliceInvariantValue(RuntimeSliceProjectableValue):
    """A value unchanged by runtime-slice projection."""

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> Self:
        del context
        return self


class RuntimeSliceIdentityProjectableValue(RuntimeSliceInvariantValue):
    """A value that is stamped with the execution slice it was produced in."""

    @abstractmethod
    def with_runtime_slice_identity(
        self, *, slice_index: int, slice_count: int
    ) -> Self:
        """Return the value with execution-slice identity applied."""

    def identity_projected_value(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        return context.axis.identity_projected_value(self, context)


class RuntimePlaneAxis(ABC, metaclass=AutoRegisterMeta):
    """What the leading plane axis of a runtime array stack counts.

    Each kind of axis is a subclass, used as a class; ``name`` is its spelling
    in viewer messages, saved metadata and error text.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[RuntimePlaneAxis]]] = {}

    name: ClassVar[str | None] = None
    leading_plane_dimensions: ClassVar[int] = 1
    """Number of leading plane dimensions this axis adds to array rank."""
    one_plane_per_runtime_slice: ClassVar[bool] = False
    """Each plane is one runtime slice of the invocation."""
    one_plane_per_source_binding: ClassVar[bool] = False
    """Each plane is one bound source image."""
    keeps_image_whole: ClassVar[bool] = True
    """An image with this axis can still be one whole image of its spatial domain."""

    @classmethod
    def as_leading_axis_tuple(cls) -> tuple[type[RuntimePlaneAxis], ...]:
        """Return ``(cls,)`` for leading axes and ``()`` for ``NoPlaneAxis``."""
        return (cls,)

    @classmethod
    def require_leading_data(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        """Raise ``error(message)`` unless this axis puts a leading plane dimension on the data."""
        del message, error

    @classmethod
    def require_unstacked(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        """Raise ``error(message)`` unless the data has no leading plane dimension."""
        raise error(message)

    @classmethod
    def prepare_batch_object_intensity_labels(
        cls,
        *,
        labels: Any,
        image_data: Any,
        slice_index: int | None,
        prepared_labels_cls: Any,
    ) -> Any:
        """Prepare batch object-intensity labels unless this axis binds one plane per source."""
        return prepared_labels_cls.from_measurement(
            image=image_data, labels=labels, slice_index=slice_index
        )

    @classmethod
    def require_matching_if_leading(
        cls,
        expected: type[RuntimePlaneAxis],
        message: str,
        *,
        error: type[Exception] = ValueError,
    ) -> None:
        """When this axis leads data, require it to match ``expected``."""
        if cls is not expected:
            raise error(message)

    @classmethod
    def with_default_plane_axis(
        cls, default_plane_axis: type[RuntimePlaneAxis]
    ) -> type[RuntimePlaneAxis]:
        """Keep a declared leading axis; unstacked payloads adopt ``default_plane_axis``."""
        del default_plane_axis
        return cls

    @classmethod
    def attach_leading_plane_spec(
        cls, resolved: dict[int, Any], axis_spec_cls: Any
    ) -> None:
        """Record this leading plane axis at dimension 0 of ``resolved``."""
        if 0 in resolved:
            raise ValueError("Image metadata declares its leading plane axis twice.")
        resolved[0] = axis_spec_cls(cls.name)

    @classmethod
    def declares_unstacked_colour_plane(cls, has_colour_axis: bool) -> bool:
        del has_colour_axis
        return False

    @classmethod
    def declares_stacked_colour_planes(cls, has_colour_axis: bool) -> bool:
        return has_colour_axis

    @classmethod
    def singleton_plane_projection(
        cls, plane_count: int, source_aliases: tuple[str, ...]
    ) -> RuntimePlaneAxisValueProjection | None:
        return RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=cls,
            axis_size=plane_count,
            plane_index=0,
            source_aliases=source_aliases,
        )

    @classmethod
    def retained_plane_component_values(
        cls, source_provenance: Any, axes: Any
    ) -> dict[str, Any]:
        return source_provenance.varying_plane_component_values(axes)

    @classmethod
    def validate_source_identity_projection(
        cls, payload: Any, planes: Any, plane_projection: RuntimePlaneAxisValueProjection
    ) -> bool:
        if cls is not plane_projection.axis:
            raise ValueError(
                "Image payload plane declaration conflicts with the execution "
                f"projection: {cls!r} != {plane_projection.axis!r}."
            )
        plane_projection.validate_shape(
            payload.geometry.shape,
            value_name="Source-identified image payload",
        )
        return planes.count == plane_projection.axis_size

    @classmethod
    def project_source_planes(
        cls,
        metadata: Any,
        payload: Any,
        source_plane_selection: tuple[int, ...],
        complete_source_axis: tuple[int, ...],
    ) -> Any:
        axis_projection = RuntimePlaneAxisValueProjection.preserve(
            axis=cls,
            axis_size=metadata.source_provenance.source_plane_count,
            source_aliases=metadata.source_image_names,
        )
        axis_projection.validate_shape(
            payload.geometry.shape,
            value_name="Declared source-image payload",
        )
        if source_plane_selection == complete_source_axis:
            return metadata.attach_to(payload)
        projected_planes = tuple(
            payload.value_for_slice(axis_projection.selected_plane(plane_index))
            for plane_index in source_plane_selection
        )
        if len(projected_planes) == 1:
            return projected_planes[0]
        return metadata._stack_projected_planes(projected_planes, cls)

    @classmethod
    def append_leading_debug_facts(
        cls,
        metadata: Any,
        payload_shape: tuple[int, ...],
        plane_projector: RuntimePlaneAxisProjector | None,
        facts: list[str],
    ) -> tuple[RuntimePlaneAxisValueProjection | None, int | None]:
        projection = None
        for active_projector in OptionalPresence.from_optional(plane_projector):
            projection = cls.debug_projection_for_projector(
                active_projector,
                metadata.source_image_names,
            )
        if projection is None:
            facts.append(f"plane_axis={cls.name!r}")
        return projection, payload_shape[0]

    @classmethod
    def align_slice_metadata(cls, metadata: Any) -> Any:
        metadata.plane_axis.require_matching_if_leading(
            cls,
            "Image slice projection axis conflicts with payload metadata: "
            f"{cls.name!r} != {metadata.plane_axis.name!r}.",
        )
        if metadata.plane_axis is not cls:
            return metadata.replace_fields(plane_axis=cls)
        return metadata

    @classmethod
    def declares_whole_image_output(cls, metadata: Any) -> bool:
        return metadata.persists_whole_image()

    @classmethod
    def matches_leading_plane_axis(cls, other: type[RuntimePlaneAxis]) -> bool:
        return cls is other

    @classmethod
    def with_undeclared_plane_axis_on(
        cls,
        payload: Any,
        metadata: Any,
        plane_projection: RuntimePlaneAxisValueProjection,
    ) -> Any:
        del metadata, plane_projection
        return payload

    @classmethod
    def validate_measurement_plane_projection(
        cls,
        plane_projection: RuntimePlaneAxisValueProjection,
        shape: tuple[int, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        if cls is not plane_projection.axis:
            raise ValueError(
                "Aligned measurement image plane axis conflicts with its "
                f"execution projection: {cls.name!r} != "
                f"{plane_projection.axis.name!r}."
            )
        plane_projection.validate_shape(
            shape,
            value_name="Aligned measurement image",
        )
        return plane_projection

    @classmethod
    def payloads_for_slices(cls, projector: Any, slices: Sequence[Any]) -> list[Any]:
        return projector._stacked_payloads_for_slices(slices)

    @classmethod
    def composed_source_plane_metadata(cls, metadata: Any) -> Any:
        return metadata

    @classmethod
    def composed_source_provenance(cls, provenance: Any) -> Any:
        return provenance

    @classmethod
    def is_kept_along_runtime_slice_axis(cls) -> bool:
        return cls.one_plane_per_runtime_slice

    @classmethod
    def requires_multi_plane_source_identity(cls, axis_size: int) -> bool:
        del axis_size
        return False

    @classmethod
    def from_source_declaration(
        cls, source: PlaneProvenance
    ) -> RuntimePlaneAxisValueProjection | None:
        return RuntimePlaneAxisValueProjection.preserve(
            axis=cls,
            axis_size=source.source_plane_count,
            source_aliases=source.source_image_names,
        )

    @classmethod
    def validate_source_declaration(
        cls, projection: RuntimePlaneAxisValueProjection, source: PlaneProvenance
    ) -> None:
        declared_count = source.source_plane_count
        if projection.axis is not cls or (
            declared_count > 0 and projection.axis_size != declared_count
        ):
            raise ValueError(
                "Object-label plane projection conflicts with the source-image "
                "axis declaration."
            )

    @classmethod
    def index_derived_output_metadata(
        cls,
        projection: RuntimePlaneAxisValueProjection,
        data: Any,
        output_metadata: Any,
    ) -> Any:
        projection.validate_shape(
            data.geometry.shape,
            value_name="Derived image payload",
        )
        return output_metadata.with_indexed_source_plane_provenance(
            projection.axis_size
        )

    @classmethod
    def resolve_preserved_image_projection(
        cls,
        value: Any,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
        slice_projection: Any,
    ) -> RuntimePlaneAxisValueProjection | None:
        del projector, slice_projection
        shape = value.geometry.shape
        if len(shape) <= AxisFamily.active().payload_spatial_rank:
            raise ValueError(
                "Source-binding image metadata requires its declared plane axis as "
                f"the leading dimension, got shape {shape!r}."
            )
        axis_size = shape[0]
        return RuntimePlaneAxisValueProjection.for_plane(
            axis=SourceBindingPlaneAxis,
            source_aliases=source_aliases,
            plane_index=value.metadata.source_provenance.source_alias_plane_index(
                source_aliases,
                axis_size,
            ),
            axis_size=axis_size,
        )

    @classmethod
    def preserved_leading_image_projection(
        cls,
        value: Any,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
        slice_projection: Any,
    ) -> RuntimePlaneAxisValueProjection | None:
        return cls.resolve_preserved_image_projection(
            value, projector, source_aliases, slice_projection
        )

    @classmethod
    def resolve_declared_axis(
        cls, value: Any, slice_projection: Any
    ) -> type[RuntimePlaneAxis]:
        del value, slice_projection
        return cls

    @classmethod
    def leading_owner_value(cls, value: Any) -> Any | None:
        return value

    @classmethod
    def stacked_axis_for_loaded_images(
        cls, output_context_count: int
    ) -> type[RuntimePlaneAxis]:
        del output_context_count
        return cls.axis_when_stacked()

    @classmethod
    def tiff_container_axes(cls) -> list[str] | None:
        return list("QYX")

    @classmethod
    def can_contextualize_label_output_plane(cls, labels: Any) -> bool:
        del labels
        return False

    @classmethod
    def project_object_labels_for_runtime_slice(
        cls, labels: Any, **kwargs: Any
    ) -> Any:
        return labels._project_leading_runtime_slice(**kwargs)

    @classmethod
    def project_current_plane_labels(
        cls, binding_request: Any, payload: Any
    ) -> Any:
        return binding_request._project_leading_plane_labels(payload)

    @classmethod
    def admit_scalar_cohort_payload(
        cls, payload: Any, member_count: int, stack_fn: Any
    ) -> Any:
        del member_count, stack_fn
        return payload

    @classmethod
    def require_projected_image_window(
        cls, metadata: Any, shape: tuple[int, ...]
    ) -> None:
        if (
            len(shape) != 3
            or shape[0] != metadata.source_plane_metadata_count
            or not metadata.source_spatial_domain.is_full_source_window(shape[-2:])
        ):
            raise ValueError(
                "Loaded image window conflicts with its explicit source binding."
            )

    @classmethod
    def populate_stream_plane_fields(
        cls,
        metadata: Any,
        item_fields: dict[str, Any],
        *,
        project_singleton: bool,
        plane_components: Any,
        owner: Any,
        wire_field: Any,
    ) -> dict[str, Any]:
        item_fields[wire_field.PLANE_AXIS.value] = cls.name
        plane_component_values = metadata.retained_plane_component_values()
        if (
            not plane_component_values
            and metadata.source_provenance.source_plane_count == 1
            and project_singleton
        ):
            plane_component_values = owner._singleton_plane_component_values(
                metadata, plane_components
            )
        if len(plane_component_values) > 1:
            raise ValueError(
                "Viewer stream image plane axis declares multiple varying OpenHCS "
                "components; one leading plane axis requires exactly one component "
                f"projection, got {tuple(plane_component_values)!r}."
            )
        if plane_component_values:
            item_fields[wire_field.PLANE_COMPONENT_VALUES.value] = (
                plane_component_values
            )
        return item_fields

    @classmethod
    def stream_source_identities(cls, provenance: Any) -> tuple[Any, ...]:
        if provenance.source_plane_count:
            return tuple(
                provenance.for_source_plane(index).scalar_source_identity
                for index in range(provenance.source_plane_count)
            )
        return (provenance.scalar_source_identity,)

    @classmethod
    def viewer_stream_metadata_items(
        cls,
        metadata: Any,
        fallback_metadata: Any,
        *,
        items_cls: Any,
        identity_cls: Any,
    ) -> Sequence[Any]:
        return items_cls.from_image_metadata(
            metadata,
            fallback_source_identity=identity_cls(
                component_metadata=fallback_metadata,
            ),
        ).values

    @classmethod
    def validate_main_flow_input(
        cls,
        projection: RuntimePlaneAxisValueProjection,
        input_shape: tuple[int, ...],
    ) -> None:
        if cls is not projection.axis:
            raise ValueError(
                "CellProfiler main-flow input axis conflicts with the output "
                f"projection: {cls.name!r} != {projection.axis.name!r}."
            )
        projection.validate_shape(
            input_shape, value_name="CellProfiler input image"
        )

    @classmethod
    def project_cellprofiler_main_flow_output(
        cls,
        output_image: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
        input_image: Any,
        *,
        output_shape: tuple[int, ...],
        input_shape: tuple[int, ...],
    ) -> Any:
        for projection in OptionalPresence.from_optional(plane_projection):
            if cls is not projection.axis:
                raise ValueError(
                    f"CellProfiler main-flow output axis conflicts with the invocation projection: {cls.name!r} != {projection.axis.name!r}."
                )
            projection.validate_shape(
                output_shape, value_name="CellProfiler main-flow output"
            )
            input_image.metadata.plane_axis.validate_main_flow_input(
                projection, input_shape
            )
            if output_image.metadata.has_complete_source_identity(
                output_image, projection
            ):
                return output_image
            return input_image.metadata.derive_payload(
                input_image, output_image, plane_projection=projection
            )
        raise ValueError(
            "CellProfiler main-flow output declares a plane axis but the invocation supplied no plane projection."
        )

    @classmethod
    def collapse_leading_axis_on(cls, metadata: Any) -> Any:
        return metadata.collapse_leading_plane_axis()

    @classmethod
    def source_plane_metadata_at(cls, metadata: Any, slice_index: int) -> Any:
        return metadata.for_leading_source_plane(slice_index)

    @classmethod
    def napari_layout_role(cls, role_enum: Any, *, has_channel_axis: bool) -> Any:
        return role_enum.COLOR_STACK if has_channel_axis else role_enum.SCALAR_STACK

    @classmethod
    def colocalization_source_plane_output(
        cls,
        image: Any,
        image_data: Any,
        source_channel_index: int,
        output_data: Any,
    ) -> Any:
        cls.require_source_bindings(
            "MeasureColocalization source channels require the declared "
            f"source-binding plane axis, got {cls.name!r}."
        )
        source_plane = image.slice_payload(
            image_data[source_channel_index],
            source_channel_index,
        )
        return source_plane.with_pixels(output_data)

    @classmethod
    def binary_images_from_payload(
        cls,
        image: Any,
        binary_image_names: tuple[str, ...],
        slice_projection: Any,
    ) -> tuple[np.ndarray, ...]:
        cls.require_source_bindings(
            "MeasureImageAreaOccupied binary-image composition requires a "
            f"source-binding image axis, got {cls.name!r}."
        )
        metadata = image.metadata
        source_aliases = metadata.source_image_names
        if source_aliases != binary_image_names:
            raise ValueError(
                "MeasureImageAreaOccupied binary-image rows must exactly match the "
                f"declared source aliases: {binary_image_names!r} != {source_aliases!r}."
            )
        projection = RuntimePlaneAxisValueProjection.preserve(
            axis=SourceBindingPlaneAxis,
            axis_size=len(source_aliases),
            source_aliases=source_aliases,
        )
        projection.validate_shape(
            image.geometry.shape,
            value_name="MeasureImageAreaOccupied binary image payload",
        )
        return tuple(
            np.asarray(
                slice_projection.value_for_slice(
                    image,
                    RuntimePlaneAxisValueProjection.from_selected_plane(
                        axis=SourceBindingPlaneAxis,
                        plane_index=index,
                        axis_size=projection.axis_size,
                        source_aliases=projection.source_aliases,
                    ),
                ).data
            )
            for index in range(projection.axis_size)
        )

    @classmethod
    def gray_to_color_parent_image(
        cls, image: Any, metadata: Any, slice_projection: Any
    ) -> tuple[Any, Any]:
        cls.require_source_bindings(
            "GrayToColor image metadata requires a source-binding plane "
            f"axis, got {cls!r}."
        )
        source_plane_count = metadata.source_provenance.source_plane_count
        if source_plane_count < 1:
            raise ValueError(
                "GrayToColor source-binding payload has no declared source planes."
            )
        projected = slice_projection.value_for_slice(
            image,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=SourceBindingPlaneAxis,
                plane_index=0,
                axis_size=source_plane_count,
                source_aliases=metadata.source_image_names,
            ),
        )
        return projected, metadata.without_leading_plane_axis()

    @classmethod
    def copy_projected_output_stack(
        cls,
        owner: Any,
        projected_outputs: Sequence[tuple[Any, Any]],
        payloads: tuple[Any, ...],
        memory_type: str,
        device: Device,
        bundle_context_cls: Any,
        stack_image_payloads_fn: Any,
    ) -> RuntimeArrayData | None:
        data = tuple(payload.data for payload in payloads)
        declared_axes = {
            owner.plane_axis_for_output_context(context)
            for _payload, context in projected_outputs
        }
        if len(declared_axes) != 1 or len({tuple(np.shape(item)) for item in data}) != 1:
            return None
        return cls.for_one_plane_per_source_binding_copy_projected_output_stack(
            payloads, memory_type, device, bundle_context_cls, stack_image_payloads_fn
        )

    @classmethod
    def combine_plane_axis(
        cls, fallback: type[RuntimePlaneAxis]
    ) -> type[RuntimePlaneAxis]:
        """Combine this plane axis with a fallback metadata plane axis."""
        fallback.require_matching_if_leading(
            cls,
            "Cannot combine image metadata with conflicting plane axes: "
            f"{cls.name!r} != {fallback.name!r}.",
        )
        return cls

    @classmethod
    def require_runtime_slices(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        """Raise ``error(message)`` unless each plane is one runtime slice."""
        raise error(message)

    @classmethod
    def require_source_bindings(cls, message: str) -> None:
        """Raise ``ValueError(message)`` unless each plane is one bound source image."""
        raise ValueError(message)

    @classmethod
    def leading_axes(cls) -> tuple[type[RuntimePlaneAxis], ...]:
        """Return every axis that puts a leading plane dimension on the data."""
        return tuple(
            leading
            for axis in cls.__registry__.values()
            for leading in axis.as_leading_axis_tuple()
        )

    @classmethod
    def require_member(cls, value: object) -> type[RuntimePlaneAxis]:
        """Return ``value`` when it is one of this family's axes."""
        if isinstance(value, type) and issubclass(value, RuntimePlaneAxis):
            return value
        raise ValueError(f"{value!r} is not a runtime plane axis.")

    @classmethod
    def named(cls, name: object) -> type[RuntimePlaneAxis]:
        """Return the axis a viewer message or saved record spells as ``name``."""
        try:
            return cls.__registry__[name]
        except (KeyError, TypeError):
            raise ValueError(f"Unknown runtime plane axis {name!r}.") from None

    @classmethod
    @abstractmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        """Resolve this axis against an execution-local projector."""

    @classmethod
    @abstractmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        """Resolve this axis cardinality against an execution-local projector."""

    @classmethod
    @abstractmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        """Return the axis retained after an exact runtime projection."""

    @classmethod
    def keeps_planes_of(cls, plane_axis: type[RuntimePlaneAxis]) -> bool:
        """Whether composing along this axis keeps a member's existing plane axis."""
        return plane_axis is cls

    @classmethod
    def axis_when_stacked(cls) -> type[RuntimePlaneAxis]:
        """Return the axis that members declaring this axis are stacked along."""
        return cls

    @classmethod
    @abstractmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:
        """Return the provenance of members composed along this axis.

        ``topology`` forwards ``preserve_single_topology``; each axis has its
        own default for a single member.
        """

    @classmethod
    def debug_projection_for_projector(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_image_names: tuple[str, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        """Project leading debug facts for this plane axis and active projector."""
        return projector.non_slice_debug_projection(cls, source_image_names)

    @classmethod
    def runtime_slice_count_for(
        cls, owner: RuntimeSliceProjectableValue
    ) -> int | None:
        """Return ``owner``'s runtime-slice count along this axis."""
        return owner._non_slice_axis_runtime_slice_count()

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_projection(cls, projection) -> RuntimePlaneAxisValueProjection | None:
        """Answer one_plane_per_runtime_slice branch for ObjectLabelValue.runtime_slice_projection."""
        return None

    @classmethod
    def project_value_for_slice(
        cls,
        owner: RuntimeSliceProjectableValue,
        context: RuntimePlaneAxisValueProjection,
    ) -> Any:
        """Project ``owner`` through ``context`` along this axis."""
        return owner._value_for_non_slice_axis(context)

    @classmethod
    def for_one_plane_per_runtime_slice_without_leading_plane_axis(cls, projected) -> None:
        """Answer one_plane_per_runtime_slice branch for ImagePayloadMetadata.without_leading_plane_axis."""
        pass

    @classmethod
    def for_one_plane_per_source_binding_copy_projected_output_stack(cls, payloads, memory_type: str, device: Device, ImagePayloadBundleContext, stack_image_payloads) -> RuntimeArrayData | None:
        """Answer one_plane_per_source_binding branch for ImagePayloadSliceStack.copy_projected_output_stack."""
        return stack_image_payloads(payloads, metadata_mode=cls, memory_type=memory_type, device=device)

    @classmethod
    def for_one_plane_per_source_binding_get_objects(cls, objects, ObjectLabelSet, RuntimeSliceProjection):
        """Answer one_plane_per_source_binding branch for CellProfilerRuntimeAdapter.get_objects."""
        return objects

    @classmethod
    def for_one_plane_per_source_binding_mask_for_projected_slice(cls, plane_index: int, mask_array, data_slice: RuntimeArrayData, slice_metadata):
        """Answer one_plane_per_source_binding branch for ImagePayloadSliceProjector._mask_for_projected_slice."""
        if mask_array.ndim == 0 or plane_index >= mask_array.shape[0]:
            raise ValueError(f'Image payload mask does not carry the requested declared slice index {plane_index}; got shape {mask_array.shape!r}.')
        return mask_array[plane_index]

    @classmethod
    def identity_projected_value(cls, owner: RuntimeSliceIdentityProjectableValue, context) -> object:
        return owner

    @classmethod
    def shared_spatial_mask_shape(cls, owner) -> tuple[int, ...] | None:
        """Return a mask domain shared by declared source-binding planes."""
        return None

    @classmethod
    def source_alias_plane_index(cls, source_aliases: tuple[str, ...], axis_size: int, owner) -> int | None:
        """Resolve source aliases only when this label set declares that axis."""
        return None


class RuntimeSlicePlaneAxis(RuntimePlaneAxis):
    """One plane per runtime slice; composing along it stacks the slices."""

    name = "runtime_slice"
    one_plane_per_runtime_slice = True

    @classmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del source_aliases
        return projector.runtime_slice_plane_index()

    @classmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del source_aliases
        return projector.runtime_slice_axis_size()

    @classmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        if projected_plane_count != 1:
            raise ValueError(
                "Runtime-slice object-label projection must select exactly one "
                f"plane, got {projected_plane_count}."
            )
        return NoPlaneAxis

    @classmethod
    def keeps_planes_of(cls, plane_axis: type[RuntimePlaneAxis]) -> bool:
        return plane_axis.is_kept_along_runtime_slice_axis()

    @classmethod
    def resolve_preserved_image_projection(
        cls,
        value: Any,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
        slice_projection: Any,
    ) -> RuntimePlaneAxisValueProjection | None:
        invocation_projection = RuntimePlaneAxisValueProjection.from_projector(
            projector,
            cls,
            source_aliases,
        )
        if invocation_projection is not None:
            return invocation_projection.resolve_preserved_invocation_projection(
                value, slice_projection
            )
        return slice_projection.require_preserved_context_for_value(value)

    @classmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:

        return SourceImageProvenance.stack(
            provenances, scalar_sources=scalar_sources, **topology
        )

    @classmethod
    def debug_projection_for_projector(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_image_names: tuple[str, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        return RuntimePlaneAxisValueProjection.from_projector(
            projector,
            cls,
            source_image_names,
        )

    @classmethod
    def runtime_slice_count_for(
        cls, owner: RuntimeSliceProjectableValue
    ) -> int | None:
        return owner._slice_axis_runtime_slice_count()

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_projection(cls, projection) -> RuntimePlaneAxisValueProjection | None:
        return projection

    @classmethod
    def project_value_for_slice(
        cls,
        owner: RuntimeSliceProjectableValue,
        context: RuntimePlaneAxisValueProjection,
    ) -> Any:
        return owner._value_for_runtime_slice_axis(context)

    @classmethod
    def for_one_plane_per_runtime_slice_without_leading_plane_axis(cls, projected) -> None:
        projected.source_spatial_domain = projected.source_spatial_domain.for_intrinsic_plane()

    @classmethod
    def identity_projected_value(cls, owner: RuntimeSliceIdentityProjectableValue, context) -> object:
        return owner.with_runtime_slice_identity(slice_index=context.require_plane_index(), slice_count=context.axis_size)

    @classmethod
    def require_runtime_slices(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        return


class SourceBindingPlaneAxis(RuntimePlaneAxis):
    """One plane per bound source image; composing along it bundles the sources."""

    name = "source_binding"
    one_plane_per_source_binding = True
    keeps_image_whole = False

    @classmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        return projector.source_binding_axis_plane_index(source_aliases)

    @classmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        return projector.source_binding_axis_size(source_aliases)

    @classmethod
    def prepare_batch_object_intensity_labels(
        cls,
        *,
        labels: Any,
        image_data: Any,
        slice_index: int | None,
        prepared_labels_cls: Any,
    ) -> Any:
        del labels, image_data, slice_index, prepared_labels_cls
        return None

    @classmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        if projected_plane_count <= 0:
            raise ValueError(
                "Source-binding object-label projection must select at least one plane."
            )
        if projected_plane_count == 1:
            return NoPlaneAxis
        return cls

    @classmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:

        return SourceImageProvenance.bundle(
            provenances, scalar_sources=scalar_sources, **topology
        )

    @classmethod
    def for_one_plane_per_source_binding_copy_projected_output_stack(cls, payloads, memory_type: str, device: Device, ImagePayloadBundleContext, stack_image_payloads) -> RuntimeArrayData | None:
        return ImagePayloadBundleContext.from_payloads(payloads, metadata_mode=cls).compose()

    @classmethod
    def for_one_plane_per_source_binding_get_objects(cls, objects, ObjectLabelSet, RuntimeSliceProjection):
        declared_projection = objects.declared_plane_projection()
        if declared_projection is None:
            raise ValueError('Current-source object-label selection requires a declared SourceBindingPlaneAxis payload.')
        source_plane_index = objects.source_alias_plane_index(objects.source_image_names, declared_projection.axis_size)
        if source_plane_index is not None:
            objects = cast(ObjectLabelSet, RuntimeSliceProjection.value_for_slice(objects, declared_projection.selected_plane(source_plane_index)))
        return objects

    @classmethod
    def for_one_plane_per_source_binding_mask_for_projected_slice(cls, plane_index: int, mask_array, data_slice: RuntimeArrayData, slice_metadata):
        if slice_metadata.mask_domain(data_slice).accepts(mask_array.shape):
            candidate = mask_array
        else:
            if mask_array.ndim == 0 or plane_index >= mask_array.shape[0]:
                raise ValueError(f'Image payload mask does not carry the requested declared slice index {plane_index}; got shape {mask_array.shape!r}.')
            candidate = mask_array[plane_index]
        return candidate

    @classmethod
    def require_source_bindings(cls, message: str) -> None:
        return

    @classmethod
    def shared_spatial_mask_shape(cls, owner) -> tuple[int, ...] | None:
        return owner.placement_shape()

    @classmethod
    def source_alias_plane_index(cls, source_aliases: tuple[str, ...], axis_size: int, owner) -> int | None:
        return owner.source_provenance.source_alias_plane_index(source_aliases, axis_size)


class NoPlaneAxis(RuntimePlaneAxis):
    """The data has no leading plane dimension: it is one plane or one whole image."""

    name = "none"
    leading_plane_dimensions = 0

    @classmethod
    def as_leading_axis_tuple(cls) -> tuple[type[RuntimePlaneAxis], ...]:
        return ()

    @classmethod
    def require_leading_data(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        raise error(message)

    @classmethod
    def require_unstacked(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        del message, error

    @classmethod
    def require_matching_if_leading(
        cls,
        expected: type[RuntimePlaneAxis],
        message: str,
        *,
        error: type[Exception] = ValueError,
    ) -> None:
        del expected, message, error

    @classmethod
    def with_default_plane_axis(
        cls, default_plane_axis: type[RuntimePlaneAxis]
    ) -> type[RuntimePlaneAxis]:
        return default_plane_axis

    @classmethod
    def attach_leading_plane_spec(
        cls, resolved: dict[int, Any], axis_spec_cls: Any
    ) -> None:
        del resolved, axis_spec_cls

    @classmethod
    def declares_unstacked_colour_plane(cls, has_colour_axis: bool) -> bool:
        return has_colour_axis

    @classmethod
    def declares_stacked_colour_planes(cls, has_colour_axis: bool) -> bool:
        del has_colour_axis
        return False

    @classmethod
    def singleton_plane_projection(
        cls, plane_count: int, source_aliases: tuple[str, ...]
    ) -> RuntimePlaneAxisValueProjection | None:
        del plane_count, source_aliases
        return None

    @classmethod
    def retained_plane_component_values(
        cls, source_provenance: Any, axes: Any
    ) -> dict[str, Any]:
        del source_provenance, axes
        return {}

    @classmethod
    def validate_source_identity_projection(
        cls, payload: Any, planes: Any, plane_projection: RuntimePlaneAxisValueProjection
    ) -> bool:
        del payload, planes, plane_projection
        return True

    @classmethod
    def project_source_planes(
        cls,
        metadata: Any,
        payload: Any,
        source_plane_selection: tuple[int, ...],
        complete_source_axis: tuple[int, ...],
    ) -> Any:
        if source_plane_selection == complete_source_axis:
            return metadata.attach_to(payload)
        channel_axis = metadata.axis_index(ColourAxis, payload)
        if channel_axis is not None:
            if len(source_plane_selection) != 1:
                raise ValueError(
                    "Declared source-image channel projection requires exactly "
                    f"one channel; got source planes {source_plane_selection!r} "
                    "for the requested source selection."
                )
            return metadata.project_channel_payload(
                payload,
                payload.data,
                source_plane_selection[0],
                channel_axis=channel_axis,
            )
        raise ValueError(
            "Declared source-image payload projection requires a declared "
            "plane or channel axis."
        )

    @classmethod
    def append_leading_debug_facts(
        cls,
        metadata: Any,
        payload_shape: tuple[int, ...],
        plane_projector: RuntimePlaneAxisProjector | None,
        facts: list[str],
    ) -> tuple[RuntimePlaneAxisValueProjection | None, int | None]:
        del metadata, payload_shape, plane_projector, facts
        return None, None

    @classmethod
    def align_slice_metadata(cls, metadata: Any) -> Any:
        return metadata

    @classmethod
    def declares_whole_image_output(cls, metadata: Any) -> bool:
        del metadata
        return True

    @classmethod
    def matches_leading_plane_axis(cls, other: type[RuntimePlaneAxis]) -> bool:
        del other
        return False

    @classmethod
    def with_undeclared_plane_axis_on(
        cls,
        payload: Any,
        metadata: Any,
        plane_projection: RuntimePlaneAxisValueProjection,
    ) -> Any:
        if (
            metadata.source_provenance.source_plane_count == plane_projection.axis_size
            and plane_projection.dense_shape_carries_axis(payload.geometry.shape)
        ):
            return metadata.replace_fields(plane_axis=plane_projection.axis).attach_to(
                payload
            )
        return payload

    @classmethod
    def validate_measurement_plane_projection(
        cls,
        plane_projection: RuntimePlaneAxisValueProjection,
        shape: tuple[int, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        del plane_projection, shape
        return None

    @classmethod
    def payloads_for_slices(cls, projector: Any, slices: Sequence[Any]) -> list[Any]:
        if len(slices) != 1:
            raise ValueError(
                "Image payload produced multiple slices without a declared "
                "plane axis."
            )
        return [projector.metadata.payload_with(slices[0], projector.mask)]

    @classmethod
    def composed_source_plane_metadata(cls, metadata: Any) -> Any:
        if metadata.source_provenance.source_plane_count == 1:
            return metadata.for_source_plane(0)
        return metadata

    @classmethod
    def composed_source_provenance(cls, provenance: Any) -> Any:
        if provenance.source_plane_count == 1:
            return provenance.for_source_plane(0)
        return provenance

    @classmethod
    def is_kept_along_runtime_slice_axis(cls) -> bool:
        return True

    @classmethod
    def requires_multi_plane_source_identity(cls, axis_size: int) -> bool:
        return axis_size > 1

    @classmethod
    def from_source_declaration(
        cls, source: PlaneProvenance
    ) -> RuntimePlaneAxisValueProjection | None:
        del source
        return None

    @classmethod
    def validate_source_declaration(
        cls, projection: RuntimePlaneAxisValueProjection, source: PlaneProvenance
    ) -> None:
        del projection, source

    @classmethod
    def index_derived_output_metadata(
        cls,
        projection: RuntimePlaneAxisValueProjection,
        data: Any,
        output_metadata: Any,
    ) -> Any:
        del projection, data
        return output_metadata

    @classmethod
    def resolve_preserved_image_projection(
        cls,
        value: Any,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
        slice_projection: Any,
    ) -> RuntimePlaneAxisValueProjection | None:
        del projector, source_aliases
        return slice_projection.preserved_context_for_value(value)

    @classmethod
    def preserved_leading_image_projection(
        cls,
        value: Any,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
        slice_projection: Any,
    ) -> RuntimePlaneAxisValueProjection | None:
        del value, projector, source_aliases, slice_projection
        return None

    @classmethod
    def resolve_declared_axis(
        cls, value: Any, slice_projection: Any
    ) -> type[RuntimePlaneAxis]:
        projection = slice_projection.preserved_context_for_value(value)
        return NoPlaneAxis if projection is None else projection.axis

    @classmethod
    def leading_owner_value(cls, value: Any) -> Any | None:
        del value
        return None

    @classmethod
    def stacked_axis_for_loaded_images(
        cls, output_context_count: int
    ) -> type[RuntimePlaneAxis]:
        if output_context_count > 1:
            return SourceBindingPlaneAxis
        return cls.axis_when_stacked()

    @classmethod
    def tiff_container_axes(cls) -> list[str] | None:
        return None

    @classmethod
    def can_contextualize_label_output_plane(cls, labels: Any) -> bool:
        return (
            not labels.metadata.persists_whole_image()
            and np.ndim(labels.dense_label_array()) >= 3
        )

    @classmethod
    def project_object_labels_for_runtime_slice(
        cls, labels: Any, **kwargs: Any
    ) -> Any:
        del kwargs
        return labels

    @classmethod
    def project_current_plane_labels(
        cls, binding_request: Any, payload: Any
    ) -> Any:
        del binding_request
        return payload

    @classmethod
    def admit_scalar_cohort_payload(
        cls, payload: Any, member_count: int, stack_fn: Any
    ) -> Any:
        if member_count != 1:
            raise ValueError(
                "A scalar source payload must declare exactly one cohort member."
            )
        return stack_fn((payload,), metadata_mode=RuntimeSlicePlaneAxis)

    @classmethod
    def require_projected_image_window(
        cls, metadata: Any, shape: tuple[int, ...]
    ) -> None:
        del metadata, shape
        raise ValueError(
            "Loaded image window conflicts with its explicit source binding."
        )

    @classmethod
    def populate_stream_plane_fields(
        cls,
        metadata: Any,
        item_fields: dict[str, Any],
        *,
        project_singleton: bool,
        plane_components: Any,
        owner: Any,
        wire_field: Any,
    ) -> dict[str, Any]:
        del metadata, project_singleton, plane_components, owner, wire_field
        return item_fields

    @classmethod
    def stream_source_identities(cls, provenance: Any) -> tuple[Any, ...]:
        return (provenance.scalar_source_identity,)

    @classmethod
    def viewer_stream_metadata_items(
        cls,
        metadata: Any,
        fallback_metadata: Any,
        *,
        items_cls: Any,
        identity_cls: Any,
    ) -> Sequence[Any]:
        del metadata, items_cls, identity_cls
        return (fallback_metadata,)

    @classmethod
    def validate_main_flow_input(
        cls,
        projection: RuntimePlaneAxisValueProjection,
        input_shape: tuple[int, ...],
    ) -> None:
        del projection, input_shape

    @classmethod
    def project_cellprofiler_main_flow_output(
        cls,
        output_image: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
        input_image: Any,
        *,
        output_shape: tuple[int, ...],
        input_shape: tuple[int, ...],
    ) -> Any:
        del plane_projection, input_image, output_shape, input_shape
        return output_image

    @classmethod
    def collapse_leading_axis_on(cls, metadata: Any) -> Any:
        return metadata

    @classmethod
    def source_plane_metadata_at(cls, metadata: Any, slice_index: int) -> Any:
        del slice_index
        return metadata

    @classmethod
    def napari_layout_role(cls, role_enum: Any, *, has_channel_axis: bool) -> Any:
        return role_enum.COLOR_PLANE if has_channel_axis else role_enum.SCALAR_PLANE

    @classmethod
    def colocalization_source_plane_output(
        cls,
        image: Any,
        image_data: Any,
        source_channel_index: int,
        output_data: Any,
    ) -> Any:
        return image.metadata.project_channel_payload(
            image,
            image_data,
            source_channel_index,
            channel_data=output_data,
        )

    @classmethod
    def binary_images_from_payload(
        cls,
        image: Any,
        binary_image_names: tuple[str, ...],
        slice_projection: Any,
    ) -> tuple[np.ndarray, ...]:
        del slice_projection
        if len(binary_image_names) != 1:
            raise ValueError(
                "MeasureImageAreaOccupied requires a declared source-binding "
                "axis for multiple binary-image rows."
            )
        return (np.asarray(image.data),)

    @classmethod
    def gray_to_color_parent_image(
        cls, image: Any, metadata: Any, slice_projection: Any
    ) -> tuple[Any, Any]:
        del slice_projection
        return image, metadata

    @classmethod
    def copy_projected_output_stack(
        cls,
        owner: Any,
        projected_outputs: Sequence[tuple[Any, Any]],
        payloads: tuple[Any, ...],
        memory_type: str,
        device: Device,
        bundle_context_cls: Any,
        stack_image_payloads_fn: Any,
    ) -> RuntimeArrayData | None:
        del owner, projected_outputs, bundle_context_cls, stack_image_payloads_fn
        return payloads[0].copied(memory_type=memory_type, device=device)

    @classmethod
    def combine_plane_axis(
        cls, fallback: type[RuntimePlaneAxis]
    ) -> type[RuntimePlaneAxis]:
        return fallback

    @classmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del projector, source_aliases
        return None

    @classmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del projector, source_aliases
        return None

    @classmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        raise ValueError("Data without a plane axis has no planes to project.")

    @classmethod
    def keeps_planes_of(cls, plane_axis: type[RuntimePlaneAxis]) -> bool:
        del plane_axis
        return False

    @classmethod
    def axis_when_stacked(cls) -> type[RuntimePlaneAxis]:
        return RuntimeSlicePlaneAxis

    @classmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:
        raise ValueError("Members are composed along a declared plane axis.")


class RuntimePlaneAxisProjector(ABC):
    """Nominal provider for execution-local runtime plane selection."""

    @abstractmethod
    def runtime_slice_plane_index(self) -> int | None:
        """Return the execution-local runtime-slice plane index."""

    def runtime_slice_axis_size(self) -> int | None:
        """Return the runtime-slice axis size for the current execution scope."""
        return None

    def source_binding_axis_plane_index(
        self, source_aliases: tuple[str, ...]
    ) -> int | None:
        """Return the execution-local source-binding plane index."""
        raise NotImplementedError(
            f"{type(self).__name__} does not provide source-binding plane projection."
        )

    def source_binding_axis_size(self, source_aliases: tuple[str, ...]) -> int | None:
        """Return the source-binding axis size for this execution scope."""
        return None

    def non_slice_debug_projection(
        self,
        plane_axis: type[RuntimePlaneAxis],
        source_image_names: tuple[str, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return debug projection for a non-runtime-slice plane axis."""
        return RuntimePlaneAxisValueProjection.from_projector(
            self,
            plane_axis,
            source_image_names,
        )


@dataclass(frozen=True, slots=True)
class RuntimePlaneProjection(RuntimePlaneAxisProjector):
    """Which planes of a runtime stack an execution scope works on.

    ``WholeStackProjection`` keeps the stack; ``StackPlaneSelection`` selects
    one explicitly proven plane.
    """

    plane_count: int | None = None

    def __post_init__(self) -> None:
        if self.plane_count is None:
            return
        plane_count = int(self.plane_count)
        if plane_count <= 0:
            raise ValueError("Runtime-plane projection plane_count must be positive.")
        object.__setattr__(self, "plane_count", plane_count)

    @staticmethod
    def stack(plane_count: int | None = None) -> WholeStackProjection:
        """Preserve runtime-slice stacks for stack-scoped execution."""
        return WholeStackProjection(plane_count=plane_count)

    @staticmethod
    def selected(
        plane_index: int, plane_count: int | None = None
    ) -> StackPlaneSelection:
        """Select one runtime-slice plane from an explicit projection proof."""
        return StackPlaneSelection(plane_count=plane_count, plane_index=plane_index)

    def runtime_slice_axis_size(self) -> int | None:
        """Return the grouped runtime-slice axis size when known."""
        return self.plane_count

    def non_slice_debug_projection(
        self,
        plane_axis: type[RuntimePlaneAxis],
        source_image_names: tuple[str, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        del plane_axis, source_image_names
        return None

    def answer_selects_one_plane(self, rows, MeasurementRowsAxisProjection):
        """Answer selects_one_plane branch on openhcs.core.payload.runtime_plane_projection.RuntimePlaneProjection."""
        return MeasurementRowsAxisProjection.from_rows(rows).project_runtime_slice_index(self.plane_index)


@dataclass(frozen=True, slots=True)
class WholeStackProjection(RuntimePlaneProjection):
    """Keep every plane of the runtime stack."""

    def runtime_slice_plane_index(self) -> None:
        return None

    def answer_selects_one_plane(self, rows, MeasurementRowsAxisProjection):
        return rows


@dataclass(frozen=True, slots=True, kw_only=True)
class StackPlaneSelection(RuntimePlaneProjection):
    """Select one plane of the runtime stack."""

    plane_index: int

    def __post_init__(self) -> None:
        RuntimePlaneProjection.__post_init__(self)
        plane_index = int(self.plane_index)
        if plane_index < 0:
            raise ValueError("Runtime-plane projection plane_index cannot be negative.")
        if self.plane_count is not None and plane_index >= self.plane_count:
            raise ValueError(
                "Runtime-plane projection plane_index must be within plane_count: "
                f"index {plane_index}, count {self.plane_count}."
            )
        object.__setattr__(self, "plane_index", plane_index)

    def runtime_slice_plane_index(self) -> int:
        return self.plane_index


class DebugValueFactProvider(ABC):
    """Nominal contract for runtime values that project debug inspection facts."""

    @abstractmethod
    def debug_value_facts(
        self,
        plane_projector: RuntimePlaneAxisProjector | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        """Return summary facts and optional plane projection for debug inspection."""


class RuntimePlaneOutputProjection(ABC):
    """Nominal output plane projection: either a declared axis projection or unprojected."""

    def apply_undeclared_plane_axis(self, output_value: Any) -> Any:
        """Attach a declared axis to an undeclared output when preserving the axis."""
        return output_value

    @abstractmethod
    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        """Validate and contextualize derived image metadata for this projection."""

    def requires_multi_plane_source_identity(
        self, plane_axis: type[RuntimePlaneAxis]
    ) -> bool:
        """Return whether an unstacked payload lacks required multi-plane source identity."""
        del plane_axis
        return False

    @abstractmethod
    def validates_source_identity_on(
        self,
        plane_axis: type[RuntimePlaneAxis],
        payload: Any,
        planes: Any,
    ) -> bool:
        """Return whether ``plane_axis`` admits ``payload``'s source identity under this projection."""

    @abstractmethod
    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        """Contextualize an image rendered from object labels under this projection."""

    def requires_label_output_plane_contextualization(self, labels: Any) -> bool:
        """Return whether label-rendered image output needs undeclared plane contextualization."""
        del labels
        return False

    @abstractmethod
    def contextualize_aligned_image_output(
        self, aligned_values: Any, output: Any
    ) -> Any:
        """Contextualize an image output derived from aligned runtime-slice values."""

    @abstractmethod
    def as_optional_axis_projection(
        self,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return the concrete axis projection when declared, else ``None``."""


class NoPlaneOutputProjection(RuntimePlaneOutputProjection):
    """Unprojected output: no leading runtime plane axis is declared."""

    __slots__ = ()

    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        del data
        for axis in (declared_output_axis, source_metadata.plane_axis):
            axis.require_unstacked(
                "Derived image payload carries a declared plane axis but the "
                f"invocation supplied no plane projection: {axis.name!r}."
            )
        return source_metadata, output_metadata

    def validates_source_identity_on(
        self,
        plane_axis: type[RuntimePlaneAxis],
        payload: Any,
        planes: Any,
    ) -> bool:
        del plane_axis, payload, planes
        return True

    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        return labels.metadata.derive_payload(labels, output)

    def contextualize_aligned_image_output(
        self, aligned_values: Any, output: Any
    ) -> Any:
        return aligned_values.contextualize_unprojected_image_output(output)

    def as_optional_axis_projection(self) -> None:
        return None


NO_PLANE_OUTPUT_PROJECTION = NoPlaneOutputProjection()


@dataclass(frozen=True, slots=True)
class RuntimePlaneAxisValueProjection(
    RuntimePlaneOutputProjection, RuntimeSliceIndexedValue, DebugValueFactProvider
):
    """Projection of values that explicitly carry a declared runtime plane axis.

    ``WholeAxisProjection`` keeps every plane of the axis;
    ``SelectedPlaneProjection`` selects one.
    """

    axis: type[RuntimePlaneAxis]
    source_aliases: tuple[str, ...]
    axis_size: int

    def __post_init__(self) -> None:
        axis = RuntimePlaneAxis.require_member(self.axis)
        axis.require_leading_data(
            "RuntimePlaneAxisValueProjection requires an axis that leads the data."
        )
        source_aliases = tuple(self.source_aliases)
        if any(not isinstance(alias, str) or not alias for alias in source_aliases):
            raise ValueError(
                "RuntimePlaneAxisValueProjection.source_aliases must contain "
                "non-empty strings."
            )
        axis_size = int(self.axis_size)
        if axis_size <= 0:
            raise ValueError(
                "RuntimePlaneAxisValueProjection.axis_size must be positive."
            )
        object.__setattr__(self, "axis", axis)
        object.__setattr__(self, "source_aliases", source_aliases)
        object.__setattr__(self, "axis_size", axis_size)

    def debug_value_facts(
        self,
        plane_projector: RuntimePlaneAxisProjector | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        return [f"declared_cardinality={self.axis_size}"], self

    @abstractmethod
    def plane_coordinate_label(self) -> str:
        """Return the debug label for this projection's plane coordinate."""

    @abstractmethod
    def selected_planes(self) -> tuple[int, ...]:
        """Return the plane indices of the axis this projection keeps."""

    @abstractmethod
    def _matches_whole_axis(self, axis_size: int) -> bool:
        """Return whether this projection keeps a whole axis of ``axis_size``."""

    @abstractmethod
    def _matches_selected_plane(self, plane_index: int) -> bool:
        """Return whether this projection selects ``plane_index``."""

    @abstractmethod
    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        """Whether ``other`` keeps or selects the same planes the same way."""

    def matches_aligned_projection(
        self, other: RuntimePlaneAxisValueProjection
    ) -> bool:
        """Whether ``other`` preserves this exact plane axis, selection, and cardinality."""
        return (
            other.axis is self.axis
            and other.selects_same_planes(self)
            and other.axis_size == self.axis_size
        )

    @abstractmethod
    def allows_natural_pure2d_batch(self) -> bool:
        """Return whether a pure-2D callable can execute naturally under this projection."""

    @abstractmethod
    def project_value(
        self,
        value: Any,
        slice_projector: Any,
        *,
        source_aliases: tuple[str, ...] | None = None,
    ) -> Any:
        """Project ``value`` through ``slice_projector`` when selecting one plane."""

    @abstractmethod
    def project_kwargs(self, kwargs: Any, slice_projector: Any) -> Any:
        """Project keyword arguments through ``slice_projector`` when selecting one plane."""

    @abstractmethod
    def project_slice_if_selected(self, value: Any, slice_projector: Any) -> Any | None:
        """Return the projected slice when selecting one plane, else ``None``."""

    @abstractmethod
    def source_project_measurement_request(self, request: Any) -> Any:
        """Project a measurement alignment request when selecting one source plane."""

    @abstractmethod
    def runtime_input_binding_if_selected(
        self,
        *,
        adapter: Any,
        current_image: Any,
        slice_projector: Any,
        binding_request_cls: Any,
    ) -> Any | None:
        """Build a projected runtime input binding when selecting one plane, else ``None``."""

    @abstractmethod
    def require_single_plane_for_payload_measurement(self) -> Self:
        """Require that payload-scoped measurement lookup resolves to one plane."""

    @abstractmethod
    def measurement_axis_values_for_payload(self) -> tuple[int, ...]:
        """Return the measurement row axis values for a payload-scoped label domain."""

    @abstractmethod
    def allowed_measurement_row_axis_values(
        self, row_axis_values: tuple[int, ...]
    ) -> tuple[int, ...]:
        """Return allowed observed row axis values for this projection."""

    @abstractmethod
    def measurement_planes_for_labels(self, labels: Any, project_plane: Any) -> tuple[Any, ...]:
        """Project or validate plane-scoped object labels for measurement."""

    @abstractmethod
    def resolve_label_alignment_projection(
        self, declared_projection: RuntimePlaneAxisValueProjection
    ) -> RuntimePlaneAxisValueProjection | None:
        """Resolve label alignment plane selection against ``declared_projection``."""

    @abstractmethod
    def resolve_adapter_image(
        self, projected: Any, slice_projector: Any
    ) -> Any:
        """Return the adapter's projected image for either whole-axis or single-plane execution."""

    @abstractmethod
    def resolve_preserved_invocation_projection(
        self, value: Any, slice_projector: Any
    ) -> Any:
        """Return the preserved payload projection when keeping the axis, else ``None``."""

    @abstractmethod
    def resolve_measurement_vector_value(self, vector: Any) -> Any:
        """Return the runtime argument representation of a measurement vector."""

    def validates_source_identity_on(
        self,
        plane_axis: type[RuntimePlaneAxis],
        payload: Any,
        planes: Any,
    ) -> bool:
        return plane_axis.validate_source_identity_projection(payload, planes, self)

    def contextualize_aligned_image_output(
        self, aligned_values: Any, output: Any
    ) -> Any:
        return aligned_values.contextualize_projected_image_output(output, self)

    def as_optional_axis_projection(self) -> RuntimePlaneAxisValueProjection:
        return self

    @staticmethod
    def for_plane(
        *,
        axis: type[RuntimePlaneAxis],
        plane_index: int | None,
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Build from a resolver's answer: an index selects, ``None`` keeps the axis."""
        if plane_index is None:
            return WholeAxisProjection(axis, tuple(source_aliases), axis_size)
        return SelectedPlaneProjection(
            axis, tuple(source_aliases), axis_size, plane_index
        )

    @classmethod
    def from_source_declaration(
        cls,
        axis: type[RuntimePlaneAxis],
        source: PlaneProvenance,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Construct the retained axis declared by an exact source-image value.

        A missing axis declares no plane projection, even when provenance has
        multiple contributors. Cardinality and aliases come from that source
        source declaration; array rank never supplies spatial meaning.
        """
        return axis.from_source_declaration(source)

    @classmethod
    def from_projector(
        cls,
        projector: RuntimePlaneAxisProjector | None,
        axis: type[RuntimePlaneAxis],
        source_aliases: tuple[str, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return the runtime-axis projection declared by a runtime projector."""
        for active_projector in OptionalPresence.from_optional(projector):
            normalized_aliases = tuple(source_aliases)
            axis_size = axis.axis_size(active_projector, normalized_aliases)
            if axis_size is None:
                return None
            return cls.for_plane(
                axis=axis,
                source_aliases=normalized_aliases,
                plane_index=axis.plane_index(active_projector, normalized_aliases),
                axis_size=axis_size,
            )
        return None

    def validate_source_declaration(
        self, axis: type[RuntimePlaneAxis], source: PlaneProvenance,
    ) -> None:
        """Check an explicit projection against retained acquisition declarations."""
        axis.validate_source_declaration(self, source)

    @classmethod
    def require_from_projector(
        cls,
        projector: RuntimePlaneAxisProjector,
        axis: type[RuntimePlaneAxis],
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Return the complete projection declared for one runtime image axis."""

        projection = cls.from_projector(projector, axis, source_aliases)
        if projection is None:
            raise ValueError(
                f"Declared {axis.name!r} image axis has no runtime cardinality."
            )
        return projection

    @classmethod
    def from_selected_plane(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        plane_index: int,
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Return a projection whose explicit plane proof is already resolved."""
        return SelectedPlaneProjection(
            axis, tuple(source_aliases), axis_size, plane_index
        )

    @classmethod
    def preserve(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Declare a complete runtime axis without selecting one plane."""

        return WholeAxisProjection(axis, tuple(source_aliases), axis_size)

    def selected_plane(self, plane_index: int) -> RuntimePlaneAxisValueProjection:
        """Select one plane while preserving this declaration's exact axis."""

        return self.from_selected_plane(
            axis=self.axis,
            source_aliases=self.source_aliases,
            plane_index=plane_index,
            axis_size=self.axis_size,
        )

    def project_runtime_slice(
        self, slice_index: int
    ) -> RuntimePlaneAxisValueProjection:
        """Select the projection carried into one runtime-slice invocation."""
        return self.selected_plane(slice_index)

    @staticmethod
    def _require_present(
        projection: RuntimePlaneAxisValueProjection | None,
        message: str,
    ) -> RuntimePlaneAxisValueProjection:
        for resolved in OptionalPresence.from_optional(projection):
            return resolved
        raise ValueError(message)

    @staticmethod
    def require_axis_size(
        projection: RuntimePlaneAxisValueProjection | None,
        slice_count: int,
        *,
        value_name: str,
    ) -> RuntimePlaneAxisValueProjection:
        """Require a declared projection whose axis carries ``slice_count`` planes."""
        message = (
            f"{value_name} require an exact source plane projection of "
            f"{slice_count} plane(s)."
        )
        resolved = RuntimePlaneAxisValueProjection._require_present(projection, message)
        if resolved.axis_size != slice_count:
            raise ValueError(message)
        return resolved

    @staticmethod
    def require_runtime_slice_projection(
        projection: RuntimePlaneAxisValueProjection | None, message: str
    ) -> RuntimePlaneAxisValueProjection:
        """Return ``projection`` when it is declared on the runtime-slice axis."""
        resolved = RuntimePlaneAxisValueProjection._require_present(projection, message)
        resolved.axis.require_runtime_slices(message)
        return resolved

    @staticmethod
    def require_runtime_slice_axis(
        projection: RuntimePlaneAxisValueProjection | None,
        slice_count: int,
        *,
        value_name: str,
    ) -> RuntimePlaneAxisValueProjection:
        """Require the runtime-slice axis, declared with ``slice_count`` planes."""
        projection = RuntimePlaneAxisValueProjection.require_runtime_slice_projection(
            projection, f"{value_name} requires an exact runtime slice projection."
        )
        if projection.axis_size != slice_count:
            raise ValueError(
                f"{value_name} count must exactly match the declared runtime plane "
                f"axis: {slice_count} != {projection.axis_size}."
            )
        return projection

    @abstractmethod
    def require_plane_index(self) -> int:
        """Return the selected plane index required by a projected invocation."""

    def require_declared_axis_size(self) -> int:
        """Return the declared outer slice count required by an aligned value."""
        if self.axis_size is None:
            raise ValueError(
                "Runtime-slice-aligned value requires a declared outer slice count."
            )
        return self.axis_size

    @abstractmethod
    def require_complete_axis(
        self,
        *,
        value_name: str = "",
        message: str | None = None,
        error: type[Exception] = ValueError,
    ) -> Self:
        """Require that this declaration preserves every input plane."""

    @classmethod
    def require_complete_projection(
        cls,
        projection: RuntimePlaneAxisValueProjection | None,
        *,
        value_name: str,
    ) -> RuntimePlaneAxisValueProjection:
        """Require an optional invocation projection to be a complete input axis."""
        resolved = cls._require_present(
            projection,
            f"{value_name} requires a complete input stack projection.",
        )
        return resolved.require_complete_axis(value_name=value_name)

    def dense_shape_carries_axis(self, shape: Sequence[int]) -> bool:
        """Return whether a dense shape carries this declared leading axis."""

        shape = tuple(int(size) for size in shape)
        spatial_rank = AxisFamily.active().payload_spatial_rank
        return len(shape) > spatial_rank and shape[0] == self.axis_size

    def validate_shape(self, shape: Sequence[int], *, value_name: str) -> None:
        """Validate a dense shape against this declared runtime axis."""
        shape = tuple(int(size) for size in shape)
        if not self.dense_shape_carries_axis(shape):
            raise ValueError(
                f"{value_name} does not match its declared {self.axis.name!r} "
                f"axis of size {self.axis_size}: shape {shape!r}."
            )

    @staticmethod
    def validate_plane_index(plane_index: int, shape: tuple[int, ...]) -> None:
        """Validate a selected source-binding plane against dense data shape."""
        if plane_index < 0 or plane_index >= shape[0]:
            raise RuntimeError(
                f"Runtime plane-axis projection produced an out-of-range plane index {plane_index} for shape {shape!r}."
            )


@dataclass(frozen=True, slots=True)
class WholeAxisProjection(RuntimePlaneAxisValueProjection):
    """Keep every plane of the declared axis."""

    @classmethod
    def preserve(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> Self:
        return cls(axis, tuple(source_aliases), axis_size)

    def plane_coordinate_label(self) -> str:
        return "preserved"

    def selected_planes(self) -> tuple[int, ...]:
        return tuple(range(self.axis_size))

    def _matches_whole_axis(self, axis_size: int) -> bool:
        return self.axis_size == axis_size

    def _matches_selected_plane(self, plane_index: int) -> bool:
        del plane_index
        return False

    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        return other._matches_whole_axis(self.axis_size)

    def allows_natural_pure2d_batch(self) -> bool:
        return False

    def project_value(
        self,
        value: Any,
        slice_projector: Any,
        *,
        source_aliases: tuple[str, ...] | None = None,
    ) -> Any:
        del slice_projector, source_aliases
        return value

    def project_kwargs(self, kwargs: Any, slice_projector: Any) -> Any:
        del slice_projector
        return kwargs

    def project_slice_if_selected(self, value: Any, slice_projector: Any) -> Any | None:
        del value, slice_projector
        return None

    def source_project_measurement_request(self, request: Any) -> Any:
        return request

    def runtime_input_binding_if_selected(
        self,
        *,
        adapter: Any,
        current_image: Any,
        slice_projector: Any,
        binding_request_cls: Any,
    ) -> Any | None:
        del adapter, current_image, slice_projector, binding_request_cls
        return None

    def apply_undeclared_plane_axis(self, output_value: Any) -> Any:
        return output_value.with_undeclared_plane_axis(self)

    def require_single_plane_for_payload_measurement(self) -> Self:
        if self.axis_size != 1:
            raise ValueError(
                "Payload-scoped object-label measurement lookup requires one "
                "selected runtime slice, but the invocation preserves "
                f"{self.axis_size} {self.axis.name!r} plane(s)."
            )
        return self

    def measurement_axis_values_for_payload(self) -> tuple[int, ...]:
        return (0,)

    def allowed_measurement_row_axis_values(
        self, row_axis_values: tuple[int, ...]
    ) -> tuple[int, ...]:
        return row_axis_values

    def measurement_planes_for_labels(self, labels: Any, project_plane: Any) -> tuple[Any, ...]:
        plane_count = labels.declared_plane_count()
        if plane_count is None:
            raise ValueError(
                "Stack-scoped plane object labels require an explicit label-plane stack."
            )
        if plane_count != self.axis_size:
            raise ValueError(
                "Plane-scoped object-label count must equal the declared runtime axis size: "
                f"{plane_count} != {self.axis_size}."
            )
        return tuple(
            labels.with_projected_plane(
                project_plane(labels.labels, index, plane_count=plane_count), index
            )
            for index in range(self.axis_size)
        )

    def resolve_label_alignment_projection(
        self, declared_projection: RuntimePlaneAxisValueProjection
    ) -> RuntimePlaneAxisValueProjection | None:
        if declared_projection.axis_size != 1:
            return None
        return declared_projection.selected_plane(0)

    def resolve_adapter_image(
        self, projected: Any, slice_projector: Any
    ) -> Any:
        return slice_projector.full_stack_value(projected)

    def resolve_preserved_invocation_projection(
        self, value: Any, slice_projector: Any
    ) -> Any:
        return slice_projector.require_preserved_context_for_value(value)

    def resolve_measurement_vector_value(self, vector: Any) -> Any:
        return vector.slice_aligned_value

    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        for owner_name, metadata in (
            ("source", source_metadata),
            ("output", output_metadata),
        ):
            metadata.plane_axis.require_matching_if_leading(
                self.axis,
                f"Derived image {owner_name} metadata axis conflicts with "
                "the invocation projection: "
                f"{metadata.plane_axis.name!r} != {self.axis.name!r}.",
            )
        source_metadata = source_metadata.with_indexed_source_plane_provenance(
            self.axis_size
        )

        output_metadata = declared_output_axis.index_derived_output_metadata(
            self, data, output_metadata
        )
        return source_metadata, output_metadata

    def requires_multi_plane_source_identity(
        self, plane_axis: type[RuntimePlaneAxis]
    ) -> bool:
        return plane_axis.requires_multi_plane_source_identity(self.axis_size)

    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        source_metadata = labels.metadata
        plane_count = source_metadata.source_provenance.source_plane_count
        if plane_count != self.axis_size:
            raise ValueError(
                "Object-label image output source-plane provenance must match the "
                "declared runtime plane axis: "
                f"{plane_count} != {self.axis_size}."
            )
        self.validate_shape(
            output.geometry.shape,
            value_name="Object-label image output payload",
        )
        contextualized_output = output.metadata.replace_fields(
            plane_axis=self.axis,
        ).attach_to(output)
        return source_metadata.derive_payload(
            labels, contextualized_output, plane_projection=self,
        )

    def requires_label_output_plane_contextualization(self, labels: Any) -> bool:
        return labels.can_contextualize_output_plane()

    def require_plane_index(self) -> int:
        raise ValueError(
            "Runtime plane projection requires an explicitly selected plane."
        )

    def require_complete_axis(
        self,
        *,
        value_name: str = "",
        message: str | None = None,
        error: type[Exception] = ValueError,
    ) -> Self:
        del value_name, message, error
        return self


@dataclass(frozen=True, slots=True)
class SelectedPlaneProjection(RuntimePlaneAxisValueProjection):
    """Select one plane of the declared axis."""

    plane_index: int

    def __post_init__(self) -> None:
        RuntimePlaneAxisValueProjection.__post_init__(self)
        plane_index = int(self.plane_index)
        if plane_index < 0 or plane_index >= self.axis_size:
            raise ValueError(
                "RuntimePlaneAxisValueProjection.plane_index must be within "
                f"axis_size: index {plane_index}, size {self.axis_size}."
            )
        object.__setattr__(self, "plane_index", plane_index)

    def plane_coordinate_label(self) -> str:
        return str(self.plane_index)

    def selected_planes(self) -> tuple[int, ...]:
        return (self.plane_index,)

    def _matches_whole_axis(self, axis_size: int) -> bool:
        del axis_size
        return False

    def _matches_selected_plane(self, plane_index: int) -> bool:
        return self.plane_index == plane_index

    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        return other._matches_selected_plane(self.plane_index)

    def allows_natural_pure2d_batch(self) -> bool:
        return True

    def project_value(
        self,
        value: Any,
        slice_projector: Any,
        *,
        source_aliases: tuple[str, ...] | None = None,
    ) -> Any:
        projection = (
            self
            if source_aliases is None
            else replace(self, source_aliases=source_aliases)
        )
        return slice_projector.value_for_slice(value, projection)

    def project_kwargs(self, kwargs: Any, slice_projector: Any) -> Any:
        return slice_projector.kwargs_for_slice(kwargs, self)

    def project_slice_if_selected(self, value: Any, slice_projector: Any) -> Any | None:
        return slice_projector.value_for_slice(value, self)

    def source_project_measurement_request(self, request: Any) -> Any:
        return replace(
            request,
            source=request.source.with_alignment_image(
                request.image.source_projected_for_measurement(self)
            ),
        )

    def runtime_input_binding_if_selected(
        self,
        *,
        adapter: Any,
        current_image: Any,
        slice_projector: Any,
        binding_request_cls: Any,
    ) -> Any | None:
        return binding_request_cls(
            adapter=adapter,
            kwargs={},
            current_image=slice_projector.value_for_slice(current_image, self),
        )

    def require_single_plane_for_payload_measurement(self) -> Self:
        return self

    def measurement_axis_values_for_payload(self) -> tuple[int, ...]:
        return self.selected_planes()

    def allowed_measurement_row_axis_values(
        self, row_axis_values: tuple[int, ...]
    ) -> tuple[int, ...]:
        del row_axis_values
        return tuple(range(self.axis_size))

    def measurement_planes_for_labels(self, labels: Any, project_plane: Any) -> tuple[Any, ...]:
        del project_plane
        plane_count = labels.declared_plane_count()
        if plane_count is not None:
            raise ValueError(
                "Grouped plane-scoped object labels must already be projected to one "
                f"label value, but {type(labels).__name__} carries {plane_count} planes."
            )
        return (labels,)

    def resolve_label_alignment_projection(
        self, declared_projection: RuntimePlaneAxisValueProjection
    ) -> RuntimePlaneAxisValueProjection | None:
        if declared_projection.axis_size == 1:
            return declared_projection.selected_plane(0)
        if self.axis_size != declared_projection.axis_size:
            raise ValueError(
                "Object-label runtime plane-axis cardinality conflicts with its "
                "declared local payload: "
                f"{self.axis_size} != {declared_projection.axis_size}."
            )
        return declared_projection.selected_plane(self.plane_index)

    def resolve_adapter_image(
        self, projected: Any, slice_projector: Any
    ) -> Any:
        return slice_projector.value_for_slice(projected, self)

    def resolve_preserved_invocation_projection(
        self, value: Any, slice_projector: Any
    ) -> Any:
        del value, slice_projector
        return None

    def resolve_measurement_vector_value(self, vector: Any) -> Any:
        return vector.single_slice_array()

    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        del declared_output_axis, data
        for owner_name, metadata in (
            ("source", source_metadata),
            ("output", output_metadata),
        ):
            metadata.plane_axis.require_unstacked(
                f"Derived image {owner_name} metadata retains an unconsumed "
                f"{metadata.plane_axis.name!r} axis after the invocation "
                "selected one plane."
            )
        return source_metadata, output_metadata

    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        return labels.metadata.derive_payload(labels, output, plane_projection=self)

    def require_plane_index(self) -> int:
        return self.plane_index

    def require_complete_axis(
        self,
        *,
        value_name: str = "",
        message: str | None = None,
        error: type[Exception] = ValueError,
    ) -> Self:
        if message is not None:
            raise error(message.format(plane_index=self.plane_index))
        raise error(f"{value_name} requires a complete input stack projection.")

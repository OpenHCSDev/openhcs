from __future__ import annotations

import time

from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import ArtifactSpecRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.measurement_lookup import count_feature_object_name
from openhcs.interop.cellprofiler.module_callable_abi import CellProfilerModuleCallableABI
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.runtime.measurement_image_operand_vectors import MeasurementImageOperandVectorResolution
from openhcs.interop.cellprofiler.runtime.object_input_policies import CellProfilerObjectInputPolicyMixin
from openhcs.interop.cellprofiler.runtime.object_measurement_vectors import (
    CellProfilerMeasurementVector,
    CellProfilerObjectMeasurementVectorBatchBinding,
    CellProfilerObjectMeasurementVectorBinding,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import CellProfilerRuntimeProfileLogger
from openhcs.processing.backends.cellprofiler.measurements.measurement_math_execution import MathOperandValue


class _CalculateMathNumeratorObjectRelation(ArtifactSpecRelation):
    """Bind the numerator operand to one exact object-label input."""

    relation_key = "calculate_math_numerator_object"


class _CalculateMathDenominatorObjectRelation(ArtifactSpecRelation):
    """Bind the denominator operand to one exact object-label input."""

    relation_key = "calculate_math_denominator_object"


class _CalculateMathObjectNamesRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound object identities represented by CalculateMath rows."""

    parameter_name = "object_names"
    annotation_type = tuple[str, ...]
    parameter_default = ()


class _CalculateMathOperandValueRuntimeParameter(KeywordRuntimeParameter):
    """Shared math operand annotation and default for CalculateMath runtime inputs."""

    annotation_type = MathOperandValue
    parameter_default = 0.0


class _CalculateMathOperand1ValueRuntimeParameter(
    _CalculateMathOperandValueRuntimeParameter
):
    """Runtime-bound numerator resolved from compiled measurement inputs."""

    parameter_name = "operand1_value"


class _CalculateMathOperand2ValueRuntimeParameter(
    _CalculateMathOperandValueRuntimeParameter
):
    """Runtime-bound denominator resolved from compiled measurement inputs."""

    parameter_name = "operand2_value"


class CalculateMathInputPolicy(
    CellProfilerObjectInputPolicyMixin,
    CellProfilerModuleCallableABI,
):
    """Bind CalculateMath operands from runtime measurement/object state."""

    binds_without_declared_inputs = True

    @classmethod
    def invocation_domain_inputs(
        cls,
        contract: CallableContract,
        declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Use the first required object operand as the correlated row domain.

        Artifact bindings retain numerator/denominator order. Other operands
        remain independently bound to their exact output-contract relations;
        they do not add runtime image planes to the first operand's domain.
        """
        object_inputs = tuple(
            spec
            for spec in ArtifactSpecCollection(declared_inputs).of_artifact_type(
                ObjectLabelsArtifactType
            )
            if spec.required
        )
        if object_inputs:
            return object_inputs[:1]
        return super().invocation_domain_inputs(contract, declared_inputs)

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        started_at = time.perf_counter()
        bound = super().bind_runtime_inputs(request)
        operand_object_specs = cls.operand_object_specs(request)
        operand_bindings = cls.object_operand_bindings(
            request,
            operand_object_specs=operand_object_specs,
        )
        if operand_bindings is not None:
            vectors = CellProfilerObjectMeasurementVectorBatchBinding(
                operand_bindings
            ).vectors()
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "calculate_math_bind_total", time.perf_counter() - started_at
            )
            return {
                **bound,
                **cls.bound_operand_kwargs(
                    operand_object_specs,
                    operand1_value=vectors[0].runtime_value,
                    operand2_value=vectors[1].runtime_value,
                ),
            }
        bound_operands: list[RuntimeCallableArgument] = []
        for operand_label, feature_kwarg, object_spec in (
            ("1", "operand1_feature", operand_object_specs[0]),
            ("2", "operand2_feature", operand_object_specs[1]),
        ):
            operand_started_at = time.perf_counter()
            feature_name = request.require_string_kwarg(feature_kwarg)
            count_object_name = count_feature_object_name(feature_name)
            if count_object_name is not None:
                operand_value = cls._count_operand_value(request, count_object_name)
            elif object_spec is not None:
                operand_value = CellProfilerObjectMeasurementVectorBinding.for_object(
                    request, object_ref=object_spec, feature_name=feature_name
                ).vector().runtime_value
            else:
                operand_value = cls.image_operand_value(request, feature_name)
            bound_operands.append(operand_value)
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "calculate_math_operand_bind",
                time.perf_counter() - operand_started_at,
                operand=operand_label,
            )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "calculate_math_bind_total", time.perf_counter() - started_at
        )
        return {
            **bound,
            **cls.bound_operand_kwargs(
                operand_object_specs,
                operand1_value=bound_operands[0],
                operand2_value=bound_operands[1],
            ),
        }

    @classmethod
    def bound_operand_kwargs(
        cls,
        operand_object_specs: tuple[ArtifactSpec | None, ArtifactSpec | None],
        *,
        operand1_value: RuntimeCallableArgument,
        operand2_value: RuntimeCallableArgument,
    ) -> dict[str, RuntimeCallableArgument]:
        """Return values and exact object identities supplied by the executor."""
        return {
            _CalculateMathOperand1ValueRuntimeParameter.require_parameter_name(): operand1_value,
            _CalculateMathOperand2ValueRuntimeParameter.require_parameter_name(): operand2_value,
            _CalculateMathObjectNamesRuntimeParameter.require_parameter_name(): tuple(
                dict.fromkeys(
                    spec.name for spec in operand_object_specs if spec is not None
                )
            ),
        }

    @classmethod
    def operand_object_specs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> tuple[ArtifactSpec | None, ArtifactSpec | None]:
        """Resolve operand object identities from exact output-contract relations."""

        return (
            cls._operand_object_spec(request, _CalculateMathNumeratorObjectRelation),
            cls._operand_object_spec(request, _CalculateMathDenominatorObjectRelation),
        )

    @staticmethod
    def _operand_object_spec(
        request: RuntimeInputBindingRequest,
        relation_type: type[ArtifactSpecRelation],
    ) -> ArtifactSpec | None:
        relations = tuple(
            relation
            for output in request.adapter.request.require_callable_contract().artifact_outputs
            if output.artifact_type is MeasurementsArtifactType
            for relation in output.relations
            if isinstance(relation, relation_type)
        )
        if not relations:
            return None
        if len(relations) != 1:
            raise ValueError(
                f"CalculateMath requires at most one {relation_type.__name__}; "
                f"got {len(relations)}."
            )
        object_spec = ArtifactSpecCollection(
            ArtifactSpecCollection(request.object_inputs).unique(
                conflict_context="CalculateMath object input"
            )
        ).by_ref(relations[0].source)
        if object_spec is None:
            raise ValueError(
                "CalculateMath operand relation references an object input absent "
                f"from the active runtime contract: {relations[0].source!r}."
            )
        return object_spec

    @classmethod
    def object_operand_bindings(
        cls,
        request: RuntimeInputBindingRequest,
        *,
        operand_object_specs: tuple[ArtifactSpec | None, ArtifactSpec | None],
    ) -> tuple[CellProfilerObjectMeasurementVectorBinding, ...] | None:
        del cls
        bindings: list[CellProfilerObjectMeasurementVectorBinding] = []
        for feature_kwarg, object_spec in zip(
            ("operand1_feature", "operand2_feature"),
            operand_object_specs,
            strict=True,
        ):
            feature_name = request.require_string_kwarg(feature_kwarg)
            if (
                object_spec is None
                or count_feature_object_name(feature_name) is not None
            ):
                return None
            bindings.append(
                CellProfilerObjectMeasurementVectorBinding.for_object(
                    request, object_ref=object_spec, feature_name=feature_name
                )
            )
        return tuple(bindings)

    @staticmethod
    def _count_operand_value(
        request: RuntimeInputBindingRequest,
        count_object_name: str,
    ) -> RuntimeCallableArgument:
        labels = request.adapter.get_objects(count_object_name)
        domain = labels.object_label_domain()
        object_id_domains = domain.scope.plane_domains(
            labels,
            domain=domain,
        )
        counts = tuple(float(len(object_ids)) for object_ids in object_id_domains)
        if labels.declared_plane_projection() is None:
            return counts[0]
        return RuntimeSliceAlignedValues(counts)

    @classmethod
    def image_operand_value(
        cls,
        request: RuntimeInputBindingRequest,
        feature_name: str,
    ) -> RuntimeCallableArgument:
        del cls
        declared_measurement_tables = request.declared_measurement_tables()
        if declared_measurement_tables:
            declared_slice_values = MeasurementImageOperandVectorResolution(
                measurement_tables=declared_measurement_tables,
                feature_name=feature_name,
            ).resolve()
            if declared_slice_values is not None:
                return CellProfilerMeasurementVector(
                    declared_slice_values
                ).slice_aligned_value
            return MeasurementFeatureQuery(
                feature_name, dialect=CELLPROFILER_MEASUREMENT_DIALECT
            ).scalar_value(declared_measurement_tables)
        tables_started_at = time.perf_counter()
        measurement_resolution = (
            MeasurementImageOperandVectorResolution.from_runtime_feature(
                request.adapter, feature_name
            )
        )
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "calculate_math_measurement_tables",
            time.perf_counter() - tables_started_at,
            feature=feature_name,
            count=len(measurement_resolution.measurement_tables),
        )
        slice_started_at = time.perf_counter()
        slice_values = measurement_resolution.resolve()
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "calculate_math_image_operand_slices",
            time.perf_counter() - slice_started_at,
            feature=feature_name,
            sliced=slice_values is not None,
        )
        if slice_values is None:
            scalar_started_at = time.perf_counter()
            scalar_value = MeasurementFeatureQuery(
                feature_name, dialect=CELLPROFILER_MEASUREMENT_DIALECT
            ).scalar_value(measurement_resolution.measurement_tables)
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "calculate_math_image_operand_scalar",
                time.perf_counter() - scalar_started_at,
                feature=feature_name,
            )
            return scalar_value
        return CellProfilerMeasurementVector(slice_values).slice_aligned_value

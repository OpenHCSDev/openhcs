"""CellProfiler output recording."""

from __future__ import annotations

import time
from abc import abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache
from graphlib import TopologicalSorter
from types import MappingProxyType
from typing import ClassVar

from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.payload.runtime_output_matching import RuntimeMatchedOutput
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection

from arraypipe.artifacts.kinds import (
    ArtifactType,
    ArtifactTypeStrategyMatchMixin,
    ArtifactTypeValue,
)
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument
from metaclass_registry.strategies import MostDerivedContextStrategyMixin
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerImageRequest
from openhcs.interop.cellprofiler.runtime.profile_fields import (
    cellprofiler_profile_payload_fields,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    log_module_profile_deferred,
    runtime_profile_enabled,
)


from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)


@dataclass(frozen=True, slots=True)
class CellProfilerArtifactInputBinding:
    """Artifact input coercion and source-name lookup bound to one (spec, value)."""

    spec: ArtifactSpec
    value: RuntimeCallableArgument

    def runtime_input_value(self) -> RuntimeCallableArgument:
        """Return the runtime payload bound into absorbed function kwargs."""
        return self.value

    def raw_runtime_input_value(self) -> RuntimeCallableArgument:
        """Return the runtime payload before CellProfiler intensity coercion."""
        return self.runtime_input_value()

    def source_image_name(self) -> str | None:
        """Return the transitive source image name for one artifact input."""
        return None


class CellProfilerOutputRecorder(
    ArtifactTypeStrategyMatchMixin,
    MostDerivedContextStrategyMixin[type[ArtifactType]],
):
    """Own CellProfiler input binding, output recording and publication by artifact kind."""

    artifact_type: ClassVar[type[ArtifactType] | None] = None
    input_binding_cls: ClassVar[type[CellProfilerArtifactInputBinding]] = (
        CellProfilerArtifactInputBinding
    )

    @classmethod
    @lru_cache(maxsize=None)
    def for_artifact_type(
        cls,
        artifact_type: ArtifactTypeValue,
    ) -> CellProfilerOutputRecorder:
        return cls.for_context(
            ArtifactType.coerce(artifact_type),
            error_subject="CellProfiler output recorder",
        )

    @classmethod
    def for_input(
        cls, spec: ArtifactSpec, value: RuntimeCallableArgument
    ) -> CellProfilerArtifactInputBinding:
        """Return the artifact-input binding authority for ``(spec, value)``."""
        return cls.for_artifact_type(spec.artifact_type).input_binding_cls(spec, value)

    @classmethod
    def for_main_flow_outputs(
        cls,
        outputs: tuple[RuntimeMatchedOutput, ...],
    ) -> CellProfilerOutputRecorder:
        """Select one nominal strategy from the complete exact output set."""

        artifact_types = frozenset(
            spec.artifact_type for _plan, spec, _value in outputs
        )
        if not artifact_types:
            raise ValueError("CellProfiler main-flow publication requires an output.")
        if len(artifact_types) != 1:
            raise TypeError(
                "CellProfiler main-flow outputs require one exact artifact type; "
                f"got {tuple(sorted(kind.value for kind in artifact_types))!r}."
            )
        (artifact_type,) = artifact_types
        return cls.for_artifact_type(artifact_type)

    def source_image_name_from_value(
        self,
        value: RuntimeCallableArgument,
    ) -> str | None:
        """Project a source name from an already resolved artifact value."""
        del value
        return None

    def published_main_flow_output(
        self,
        input_value: RuntimeCallableArgument,
        outputs: tuple[RuntimeMatchedOutput, ...],
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> RuntimeCallableArgument:
        """Publish one recorded artifact through the canonical OpenHCS flow."""

        del input_value, plane_projection
        self.validate_main_flow_outputs(outputs)
        if len(outputs) != 1:
            raise ValueError(
                f"{type(self).__name__} requires exactly one main-flow output, "
                f"got {len(outputs)}."
            )
        return outputs[0][2]

    def validate_main_flow_outputs(
        self,
        outputs: tuple[RuntimeMatchedOutput, ...],
    ) -> None:
        """Require every published output to belong to this nominal strategy."""

        artifact_type = type(self).artifact_type
        mismatched = tuple(
            spec.ref()
            for _plan, spec, _value in outputs
            if spec.artifact_type is not artifact_type
        )
        if mismatched:
            raise TypeError(
                f"{type(self).__name__} cannot publish outputs {mismatched!r}."
            )

    @classmethod
    def transient_output_values(
        cls,
        *,
        callable_contract: CallableContract,
        active_output_plans: tuple[ArtifactOutputPlan, ...],
        returned_values: Mapping[ArtifactSpecRef, RuntimeCallableArgument],
    ) -> Mapping[ArtifactSpecRef, RuntimeCallableArgument]:
        """Return callable outputs not recorded by this active invocation."""

        recorded_refs = (
            frozenset(plan.ref() for plan in active_output_plans)
            if callable_contract.artifact_output_policy.records_outputs
            else frozenset()
        )
        return MappingProxyType(
            {
                spec.ref(): returned_values[spec.ref()]
                for spec in callable_contract.artifact_outputs
                if spec.ref() not in recorded_refs
            }
        )

    @classmethod
    def record_module_outputs(
        cls,
        *,
        callable_contract: CallableContract,
        adapter: CellProfilerRuntimeAdapter,
        returned_values: Mapping[ArtifactSpecRef, RuntimeCallableArgument],
        matched_outputs: tuple[RuntimeMatchedOutput, ...],
        invocation: CellProfilerImageRequest,
        current_image: RuntimeCallableArgument,
    ) -> Mapping[ArtifactSpecRef, RuntimeCallableArgument]:
        """Record one module invocation's returned artifacts."""
        function_name = callable_contract.function_name
        active_output_plans = tuple(plan for plan, _spec, _value in matched_outputs)
        active_output_refs = frozenset(plan.ref() for plan in active_output_plans)
        output_pairs = {
            output_plan.ref(): (output_plan, spec, output_value)
            for output_plan, spec, output_value in matched_outputs
        }
        output_dependencies = {
            output_plan.ref(): tuple(
                dependency_ref
                for relation in output_plan.relations
                for dependency_ref in relation.dependency_refs()
                if dependency_ref in active_output_refs
            )
            for output_plan, _spec, _output_value in matched_outputs
        }
        recording_order = tuple(
            output_pairs[ref]
            for ref in TopologicalSorter(output_dependencies).static_order()
        )

        profile_enabled = runtime_profile_enabled()
        declared_only_outputs = cls.transient_output_values(
            callable_contract=callable_contract,
            active_output_plans=active_output_plans,
            returned_values=returned_values,
        )
        if (
            not callable_contract.artifact_output_policy.records_outputs
            or not active_output_plans
        ):
            return declared_only_outputs

        for output_plan, spec, output_value in recording_order:
            if profile_enabled:
                record_started_at = time.perf_counter()
            CellProfilerOutputRecorder.for_artifact_type(spec.artifact_type).record(
                CellProfilerOutputRecordRequest(
                    callable_contract=callable_contract,
                    active_input_edges=invocation.input_edges,
                    adapter=adapter,
                    spec=spec,
                    output_plan=output_plan,
                    output_value=output_value,
                    source=invocation,
                    kwargs=invocation.kwargs,
                    current_image=ImagePayload.of(current_image),
                    declared_only_outputs=declared_only_outputs,
                )
            )
            if profile_enabled:
                log_module_profile_deferred(
                    "cp_output_record_one",
                    time.perf_counter() - record_started_at,
                    lambda: {
                        "function": function_name,
                        "artifact": spec.name,
                        "artifact_type": spec.artifact_type.value,
                        **cellprofiler_profile_payload_fields("value", output_value),
                    },
                )
        return declared_only_outputs

    @abstractmethod
    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        """Record one output artifact through the runtime adapter."""

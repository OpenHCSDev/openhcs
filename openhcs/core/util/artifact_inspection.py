"""Typed compiled-artifact inspection transport for UI consumers."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any, ClassVar

from zmqruntime.messages import TypedWireMessage
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.callable.function_patterns import (
    InvocationArtifactInputEdgePlan,
    StepIndexStepNameMixin,
)


_MISSING_KEY = object()

@dataclass(frozen=True)
class CompiledArtifactInvocationInspection:
    """Exact artifact contracts and plans for one compiled invocation."""

    key: FunctionInvocationKey
    function_name: str
    input_edges: tuple[InvocationArtifactInputEdgePlan, ...]
    output_specs: tuple[ArtifactSpec, ...]
    output_plans: tuple[ArtifactOutputPlan, ...]

    @classmethod
    def from_invocation(
        cls,
        invocation: CompiledFunctionInvocation,
    ) -> CompiledArtifactInvocationInspection:
        output_specs = tuple(invocation.contract.artifact_outputs)
        output_plans = tuple(invocation.artifact_output_plans)
        if tuple(spec.ref() for spec in output_specs) != tuple(
            plan.ref() for plan in output_plans
        ):
            raise ValueError(
                f"Compiled invocation {invocation.key!r} output contracts do not "
                "match their compiled output plans."
            )
        return cls(
            key=invocation.key,
            function_name=invocation.contract.function_name,
            input_edges=tuple(invocation.artifact_input_edges),
            output_specs=output_specs,
            output_plans=output_plans,
        )


@dataclass(frozen=True, kw_only=True)
class CompiledArtifactStepInspection(StepIndexStepNameMixin):
    """Compiler-owned artifact state for one context and pipeline step."""

    context_id: str
    artifact_inputs: tuple[ArtifactInputPlan, ...]
    artifact_outputs: tuple[ArtifactOutputPlan, ...]
    invocations: tuple[CompiledArtifactInvocationInspection, ...]

    @classmethod
    def from_step_plan(
        cls,
        *,
        context_id: str,
        plan: CompiledStepPlan,
    ) -> CompiledArtifactStepInspection:
        pattern = plan.compiled_function_pattern
        return cls(
            context_id=context_id,
            axis_id=plan.axis_id,
            step_index=plan.step_index,
            step_name=plan.step_name,
            artifact_inputs=tuple(plan.artifact_inputs.values()),
            artifact_outputs=tuple(plan.artifact_outputs.values()),
            invocations=(
                ()
                if pattern is None
                else tuple(
                    CompiledArtifactInvocationInspection.from_invocation(invocation)
                    for invocation in pattern.iter_invocations()
                )
            ),
        )


@dataclass(frozen=True)
class CompiledArtifactInspection:
    """Pickle-safe projection of one retained compiled execution bundle."""

    compile_artifact_id: str
    subject_id: str
    steps: tuple[CompiledArtifactStepInspection, ...]

    @classmethod
    def from_execution_bundle(
        cls,
        *,
        compile_artifact_id: str,
        subject_id: str,
        bundle: CompiledExecutionBundle,
    ) -> CompiledArtifactInspection:
        if not compile_artifact_id:
            raise ValueError("compile_artifact_id cannot be empty.")
        if not subject_id:
            raise ValueError("subject_id cannot be empty.")
        return cls(
            compile_artifact_id=compile_artifact_id,
            subject_id=subject_id,
            steps=tuple(
                CompiledArtifactStepInspection.from_step_plan(
                    context_id=context_id,
                    plan=plan,
                )
                for context_id, context in sorted(bundle.runtime_contexts.items())
                for _step_index, plan in sorted(context.step_plans.items())
            ),
        )

    def steps_for_index(
        self,
        step_index: int,
    ) -> tuple[CompiledArtifactStepInspection, ...]:
        """Return every compiled context projection for one pipeline position."""

        return tuple(step for step in self.steps if step.step_index == step_index)


@dataclass(frozen=True)
class CompiledArtifactInspectionRequest(TypedWireMessage):
    """Control request for one retained compile artifact projection."""

    wire_type: ClassVar[str] = "openhcs_artifact_read_compiled"

    compile_artifact_id: str

    def __post_init__(self) -> None:
        if not self.compile_artifact_id:
            raise ValueError("compile_artifact_id cannot be empty.")


@dataclass(frozen=True)
class _ArtifactInspectionControlPayload:
    status: str | None = None
    error: str | None = None
    inspection: CompiledArtifactInspection | None = None

    @classmethod
    def from_mapping(cls, payload: Mapping[str, Any]) -> _ArtifactInspectionControlPayload:
        return cls(
            status=payload.get("status"),
            error=payload.get("error"),
            inspection=payload.get("inspection"),
        )

    def require_ok(self, raw_payload: Mapping[str, Any]) -> CompiledArtifactInspection:
        if self.status != "ok":
            raise RuntimeError(str(self.error or raw_payload))
        if not isinstance(self.inspection, CompiledArtifactInspection):
            raise TypeError(
                "Compiled artifact inspection response requires "
                f"CompiledArtifactInspection, got {type(self.inspection).__name__}."
            )
        return self.inspection


@dataclass(frozen=True)
class CompiledArtifactInspectionResponse:
    """Control response carrying the compiler-owned inspection projection."""

    inspection: CompiledArtifactInspection

    def to_control_response(self) -> dict[str, Any]:
        return {"status": "ok", "inspection": self.inspection}

    @classmethod
    def from_control_response(
        cls,
        payload: Mapping[str, Any],
    ) -> CompiledArtifactInspectionResponse:
        decoded = _ArtifactInspectionControlPayload.from_mapping(payload)
        return cls(inspection=decoded.require_ok(payload))

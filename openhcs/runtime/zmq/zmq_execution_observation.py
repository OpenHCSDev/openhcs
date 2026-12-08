"""Runtime-observation export for ZMQ executions."""

from __future__ import annotations

import gzip
import pickle
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path

from openhcs.core.artifact_store.runtime_artifact_records import StoredRuntimeValue
from openhcs.core.artifact_store.runtime_export_models import RuntimeExportObservation
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.orchestrator.execution_result import (
    ExecutionResult,
    RuntimeExecutionObservation,
)
from openhcs.core.artifact_store.runtime_execution_validation import (
    RuntimeArtifactExecutionExpectation,
    RuntimeArtifactExecutionObservation,
    runtime_artifact_execution_failures,
)
from openhcs.core.source.source_matching import SourceImageSetIdentityPolicy
from openhcs.runtime.runtime_util.environment_provenance import RuntimeEnvironmentSnapshot

ZMQ_RUNTIME_OBSERVATION_EXPORT_SCHEMA_VERSION = 8
ZMQ_RUNTIME_OUTCOME_EXPORT_SCHEMA_VERSION = 5


def _axis_membership_failures(
    expected_axis_ids: tuple[str, ...],
    observed_axis_ids: Mapping[str, object],
) -> tuple[str, ...]:
    """Compare execution coverage with compiler-owned axis membership."""

    expected = frozenset(expected_axis_ids)
    observed = frozenset(observed_axis_ids)
    failures = []
    if len(expected) != len(expected_axis_ids):
        failures.append("compiled execution contains duplicate axis identities")
    missing = sorted(expected - observed)
    unexpected = sorted(observed - expected)
    if missing:
        failures.append(f"compiled axes have no execution outcome: {missing!r}")
    if unexpected:
        failures.append(f"execution outcomes have no compiled axis: {unexpected!r}")
    return tuple(failures)


@dataclass(frozen=True, kw_only=True)
class SchemaVersionOutputRootsMixin:
    """Shared schema_version, output_roots, server_environment declarations."""

    __slots__ = ()

    schema_version: int
    output_roots: tuple[Path, ...]
    server_environment: RuntimeEnvironmentSnapshot | None = None
    execution_id: str | None = None

    def write(self, path: Path) -> None:
        target = Path(path)
        target.parent.mkdir(parents=True, exist_ok=True)
        with gzip.open(target, "xb", compresslevel=1) as handle:
            pickle.dump(self, handle, protocol=pickle.HIGHEST_PROTOCOL)


@dataclass(frozen=True, slots=True, kw_only=True)
class ZMQRuntimeExecutionOutcomeExport(SchemaVersionOutputRootsMixin):
    """Ordinary execution outcome without parent-side runtime-value retention."""

    outcomes_by_axis: Mapping[str, ExecutionResult]
    compiled_axis_ids: tuple[str, ...]
    exports: RuntimeExportObservation | None = None

    @classmethod
    def from_execution(
        cls,
        *,
        compiled_axis_ids: Iterable[str],
        execution_results: Mapping[str, ExecutionResult],
        output_roots: tuple[Path, ...],
        server_environment: RuntimeEnvironmentSnapshot | None = None,
        execution_id: str | None = None,
        exports: RuntimeExportObservation | None = None,
    ) -> ZMQRuntimeExecutionOutcomeExport:
        return cls(
            schema_version=ZMQ_RUNTIME_OUTCOME_EXPORT_SCHEMA_VERSION,
            outcomes_by_axis={
                str(axis_id): result.without_runtime_observation()
                for axis_id, result in execution_results.items()
            },
            output_roots=tuple(Path(root) for root in output_roots),
            server_environment=server_environment,
            execution_id=execution_id,
            compiled_axis_ids=tuple(str(axis_id) for axis_id in compiled_axis_ids),
            exports=exports,
        )

    @classmethod
    def read(cls, path: Path) -> ZMQRuntimeExecutionOutcomeExport:
        with gzip.open(Path(path), "rb") as handle:
            payload = pickle.load(handle)
        if not isinstance(payload, cls):
            raise TypeError(
                "ZMQ runtime outcome export must contain "
                f"{cls.__name__}, got {type(payload).__name__}."
            )
        if payload.schema_version != ZMQ_RUNTIME_OUTCOME_EXPORT_SCHEMA_VERSION:
            raise ValueError(
                "Unsupported ZMQ runtime outcome export schema version "
                f"{payload.schema_version!r}."
            )
        return payload

    @property
    def axis_count(self) -> int:
        return len(self.outcomes_by_axis)

    def _unsuccessful_axes(self) -> dict[str, str]:
        unsuccessful: dict[str, str] = {}
        for axis_id, outcome in self.outcomes_by_axis.items():
            outcome.collect_unsuccessful_axis(axis_id, unsuccessful)
        return unsuccessful

    @property
    def successful_axis_count(self) -> int:
        return len(self.outcomes_by_axis) - len(self._unsuccessful_axes())

    def require_successful_axes(self) -> None:
        membership_failures = _axis_membership_failures(
            self.compiled_axis_ids,
            self.outcomes_by_axis,
        )
        unsuccessful = self._unsuccessful_axes()
        failures = list(membership_failures)
        if unsuccessful:
            failures.append(f"Unsuccessful execution axes: {unsuccessful!r}.")
        if failures:
            raise RuntimeError("\n".join(failures))


@dataclass(frozen=True, slots=True, kw_only=True)
class ZMQRuntimeExecutionObservationExport(SchemaVersionOutputRootsMixin):
    """Pickle-safe runtime observation emitted by a ZMQ server execution."""

    expectation: RuntimeArtifactExecutionExpectation
    records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]]
    exports: RuntimeExportObservation
    execution_success_by_axis: Mapping[str, bool]
    source_image_set_identity_policy: SourceImageSetIdentityPolicy = field(
        default_factory=SourceImageSetIdentityPolicy
    )

    @classmethod
    def from_execution(
        cls,
        *,
        executed_contexts: Mapping[str, ExecutingContext],
        execution_results: Mapping[str, ExecutionResult],
        output_roots: tuple[Path, ...],
        runtime_observations: tuple[RuntimeExecutionObservation, ...],
        server_environment: RuntimeEnvironmentSnapshot | None = None,
        execution_id: str | None = None,
    ) -> ZMQRuntimeExecutionObservationExport:
        observation = RuntimeArtifactExecutionObservation.from_contexts(
            executed_contexts, runtime_observations=runtime_observations
        )
        execution_success_by_axis: dict[str, bool] = {}
        for axis_id, result in execution_results.items():
            result.record_execution_success(str(axis_id), execution_success_by_axis)
        return cls(
            schema_version=ZMQ_RUNTIME_OBSERVATION_EXPORT_SCHEMA_VERSION,
            expectation=RuntimeArtifactExecutionExpectation.from_executed_contexts(
                executed_contexts
            ),
            records_by_axis=dict(observation.records_by_axis),
            exports=observation.exports,
            output_roots=tuple(Path(root) for root in output_roots),
            execution_success_by_axis=execution_success_by_axis,
            source_image_set_identity_policy=(
                observation.source_image_set_identity_policy
            ),
            server_environment=server_environment,
            execution_id=execution_id,
        )

    @classmethod
    def read(cls, path: Path) -> ZMQRuntimeExecutionObservationExport:
        with gzip.open(Path(path), "rb") as handle:
            payload = pickle.load(handle)
        if not isinstance(payload, cls):
            raise TypeError(
                "ZMQ runtime observation export must contain "
                f"{cls.__name__}, got {type(payload).__name__}."
            )
        if payload.schema_version != ZMQ_RUNTIME_OBSERVATION_EXPORT_SCHEMA_VERSION:
            raise ValueError(
                "Unsupported ZMQ runtime observation export schema version "
                f"{payload.schema_version!r}."
            )
        return payload

    def observation(self) -> RuntimeArtifactExecutionObservation:
        return RuntimeArtifactExecutionObservation(
            records_by_axis={
                str(axis_id): tuple(records)
                for axis_id, records in self.records_by_axis.items()
            },
            exports=self.exports,
            source_image_set_identity_policy=(self.source_image_set_identity_policy),
        )

    @property
    def axis_count(self) -> int:
        return len(self.execution_success_by_axis)

    def execution_failures(self) -> tuple[str, ...]:
        membership_failures = _axis_membership_failures(
            tuple(item.axis_id for item in self.expectation.axis_expectations),
            self.execution_success_by_axis,
        )
        failed = tuple(
            axis_id
            for axis_id, success in self.execution_success_by_axis.items()
            if not success
        )
        if failed:
            return (*membership_failures, f"unsuccessful execution axes: {failed!r}")
        return membership_failures

    def require_valid_observation(self) -> RuntimeArtifactExecutionObservation:
        """Return the observation after validating execution and artifact outputs."""

        observation = self.observation()
        failures = (
            *self.execution_failures(),
            *runtime_artifact_execution_failures(self.expectation, observation),
        )
        if failures:
            raise RuntimeError(
                "ZMQ runtime execution violated compiled expectations:\n"
                + "\n".join(f"- {failure}" for failure in failures)
            )
        return observation

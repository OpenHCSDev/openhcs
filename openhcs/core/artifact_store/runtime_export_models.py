"""Runtime export expectation and observation models."""

from __future__ import annotations

import csv
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType

from openhcs.core.artifact_store.runtime_artifact_batch import RuntimeArtifactAddress
from openhcs.core.artifact_store.runtime_artifact_records import StoredRuntimeValue
from openhcs.core.artifacts.payloads import TablePayloadShape
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.materialization.options import (
    CsvOptions,
    FileBundleOptions,
    FileOutputOptions,
    ImageFileOptions,
)
from openhcs.core.payload.image_file_serialization import ImageFileFormat


def observation_paths_for(
    observation: StepExecutionObservation, record: StoredRuntimeValue
) -> tuple[Path, ...]:
    """Return saved paths for this exact producer value, never its filename."""
    address = RuntimeArtifactAddress.from_record(record)
    return tuple(
        Path(location.path)
        for location in observation.materialized_locations_by_address.get(address, ())
    )


@dataclass(frozen=True, slots=True)
class RuntimeExportExpectation:
    """Explicitly materialized artifact outputs expected from one execution."""

    output_specs: tuple[ArtifactSpec, ...] = ()

    @classmethod
    def from_output_specs(
        cls,
        output_specs: Sequence[ArtifactSpec],
    ) -> RuntimeExportExpectation:
        specs = tuple(output_specs)
        for spec in specs:
            if not isinstance(spec, ArtifactSpec):
                raise TypeError(
                    "RuntimeExportExpectation output specs must be ArtifactSpec "
                    f"values, got {type(spec).__name__}."
                )
        return cls(
            tuple(
                dict.fromkeys(_item for spec in specs if isinstance(spec.materialization, MaterializationSpec) for _item in spec.materialization.for_participates_in_runtime_export_observation_from_output_specs(spec))
            )
        )

    def __post_init__(self) -> None:
        specs = tuple(self.output_specs)
        for spec in specs:
            if not isinstance(spec, ArtifactSpec):
                raise TypeError(
                    "RuntimeExportExpectation.output_specs must contain "
                    f"ArtifactSpec values, got {type(spec).__name__}."
                )
            if not isinstance(spec.materialization, MaterializationSpec):
                raise TypeError(
                    "RuntimeExportExpectation.output_specs must be explicitly "
                    f"materialized; {spec.name!r} has "
                    f"{type(spec.materialization).__name__}."
                )
            spec.materialization.for_participates_in_runtime_export_observation_post_init(spec)
        object.__setattr__(self, "output_specs", specs)

    @property
    def table_output_specs(self) -> tuple[ArtifactSpec, ...]:
        return _output_specs_with_options(self.output_specs, CsvOptions)

    @property
    def image_output_specs(self) -> tuple[ArtifactSpec, ...]:
        return _output_specs_with_options(self.output_specs, ImageFileOptions)

    @property
    def file_bundle_output_specs(self) -> tuple[ArtifactSpec, ...]:
        return _output_specs_with_options(self.output_specs, FileBundleOptions)

    @property
    def expects_table_files(self) -> bool:
        return bool(self.table_output_specs)

    @property
    def expects_image_files(self) -> bool:
        return bool(self.image_output_specs)


@dataclass(frozen=True, slots=True)
class RuntimeExportObservation:
    """Observed file exports from one runtime execution."""

    table_outputs: tuple[Path, ...]
    image_outputs: tuple[Path, ...]
    table_headers_by_path: Mapping[Path, tuple[str, ...]]
    table_row_counts_by_path: Mapping[Path, int]
    output_files: tuple[Path, ...] = ()
    outputs: StepExecutionObservation = field(default_factory=StepExecutionObservation.empty)

    @classmethod
    def from_runtime_observations(
        cls,
        observations,
    ) -> RuntimeExportObservation:
        """Build exports from worker-projected paths without retaining values."""

        outputs = StepExecutionObservation.combine(
            context.outputs
            for observation in observations
            for context in observation.contexts
        )
        return cls.from_output_paths(
            outputs.runtime_export_paths,
            outputs=outputs,
        )

    @classmethod
    def from_output_root(
        cls,
        output_root: Path,
        *,
        outputs: StepExecutionObservation = StepExecutionObservation.empty(),
    ) -> RuntimeExportObservation:
        """Build an export observation from one runtime output root."""
        return cls.from_output_roots((Path(output_root),), outputs=outputs)

    @classmethod
    def from_output_roots(
        cls,
        output_roots: tuple[Path, ...],
        *,
        outputs: StepExecutionObservation = StepExecutionObservation.empty(),
    ) -> RuntimeExportObservation:
        """Build an export observation from compiled runtime output roots."""
        roots = tuple(dict.fromkeys(Path(root) for root in output_roots))
        return cls.from_output_paths(_output_files_from_roots(roots), outputs=outputs)

    @classmethod
    def from_output_paths(
        cls,
        output_paths: Sequence[str | Path],
        *,
        outputs: StepExecutionObservation = StepExecutionObservation.empty(),
    ) -> RuntimeExportObservation:
        """Build an export observation from exact contract-owned output paths."""

        output_files = tuple(dict.fromkeys(Path(value) for value in output_paths))
        for path in output_files:
            if not path.is_file():
                raise FileNotFoundError(
                    f"Expected runtime export file does not exist: {path}"
                )
        table_outputs = tuple(
            path
            for path in output_files
            if path.suffix.lower() == ".csv" and path.stat().st_size > 0
        )
        image_outputs = tuple(
            path for path in output_files if _is_image_output_path(path)
        )
        saved_tables = {
            Path(location.path): shape
            for locations in outputs.materialized_locations_by_address.values()
            for location in locations
            if (shape := location.saved_table_shape()) is not None
        }
        table_shapes = {
            path: saved_tables[path] if path in saved_tables else _table_shape(path)
            for path in table_outputs
        }
        return cls(
            table_outputs=table_outputs,
            image_outputs=image_outputs,
            table_headers_by_path={
                path: shape[0] for path, shape in table_shapes.items()
            },
            table_row_counts_by_path={
                path: shape[1] for path, shape in table_shapes.items()
            },
            output_files=output_files,
            outputs=outputs,
        )

    def for_execution_axis(self, axis_id: str) -> RuntimeExportObservation:
        """Select files from actual artifact scope or exporter-owned numbering."""
        scoped_paths = {
            Path(location.path)
            for address, locations in self.outputs.materialized_locations_by_address.items()
            if address.key.scope.axis_id == axis_id
            for location in locations
        }
        numbered = self.outputs.sample_numbers_by_export_path
        paths = tuple(
            path
            for path in self.output_files
            if (axis_id in numbered[path] if path in numbered else path in scoped_paths)
        )
        return type(self).from_output_paths(paths, outputs=self.outputs)

    def __post_init__(self) -> None:
        object.__setattr__(self, "table_outputs", tuple(self.table_outputs))
        object.__setattr__(self, "image_outputs", tuple(self.image_outputs))
        object.__setattr__(self, "output_files", tuple(self.output_files))
        object.__setattr__(
            self,
            "table_headers_by_path",
            MappingProxyType(dict(self.table_headers_by_path)),
        )
        object.__setattr__(
            self,
            "table_row_counts_by_path",
            MappingProxyType(dict(self.table_row_counts_by_path)),
        )

    def with_runtime_artifact_tables(
        self,
        runtime_records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
    ) -> RuntimeExportObservation:
        """Return this observation scoped to table files owned by runtime artifacts."""
        table_outputs = tuple(
            dict.fromkeys(
                path
                for records in runtime_records_by_axis.values()
                for record in _table_runtime_records(records)
                for path in self.matching_table_outputs(record)
            )
        )
        return RuntimeExportObservation(
            table_outputs=table_outputs,
            image_outputs=self.image_outputs,
            table_headers_by_path={
                path: self.table_headers_by_path[path] for path in table_outputs
            },
            table_row_counts_by_path={
                path: self.table_row_counts_by_path[path] for path in table_outputs
            },
            output_files=self.output_files,
            outputs=self.outputs,
        )

    def matching_table_outputs(self, record: StoredRuntimeValue) -> tuple[Path, ...]:
        """Match tables through the original saved-output address relation."""
        owned_paths = frozenset(observation_paths_for(self.outputs, record))
        return tuple(path for path in self.table_outputs if path in owned_paths)


def _output_specs_with_options(
    output_specs: tuple[ArtifactSpec, ...],
    options_type: type[FileOutputOptions],
) -> tuple[ArtifactSpec, ...]:
    return tuple(
        spec
        for spec in output_specs
        if isinstance(spec.materialization, MaterializationSpec)
        and any(
            isinstance(options, options_type)
            for options in spec.materialization.outputs
        )
    )


def _table_runtime_records(
    records: tuple[StoredRuntimeValue, ...],
) -> tuple[StoredRuntimeValue, ...]:
    return tuple(
        record
        for record in records
        if record.key.artifact_type.payload_shape is TablePayloadShape
    )


def _output_files(output_root: Path) -> tuple[Path, ...]:
    return tuple(
        path for path in sorted(Path(output_root).rglob("*")) if path.is_file()
    )


def _output_files_from_roots(output_roots: tuple[Path, ...]) -> tuple[Path, ...]:
    return tuple(
        dict.fromkeys(path for root in output_roots for path in _output_files(root))
    )


def _is_image_output_path(path: Path) -> bool:
    return ImageFileFormat.is_image_path(path)


def _table_shape(path: Path) -> tuple[tuple[str, ...], int]:
    """Read externally discovered tables whose writer facts are unavailable."""
    with path.open(newline="") as handle:
        reader = csv.reader(handle)
        header = tuple(next(reader, ()))
        return header, sum(1 for _row in reader)

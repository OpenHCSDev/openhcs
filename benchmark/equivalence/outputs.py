"""Runtime output snapshot construction for equivalence checks."""

from __future__ import annotations

from arraypipe.materialization.runtime_execution_validation import RuntimeArtifactExecutionObservation
from arraypipe.materialization.runtime_export_models import RuntimeExportObservation
from arraypipe.io.virtual_workspace_metadata import (
    workspace_metadata_config,
    WorkspaceMetadataSubdirectories,
)
from arraypipe.measurements.measurement_dialect import MeasurementDialect
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.payload.image_file_serialization import ImageFileFormat
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.dataset_sources.source_binding_roles import SourceArtifactRole
from arraypipe.dataset_sources.source_matching import SourceImageSetIdentityPolicy
from arraypipe.axes.axis_declarations import AxisFamily, StackAxis
from arraypipe.source.source_projection_set import SourceProjectionSet


from abc import ABC, abstractmethod
from dataclasses import dataclass, replace
from os.path import commonprefix
from pathlib import Path
from typing import ClassVar

from arraypipe.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from metaclass_registry import AutoRegisterMeta

from benchmark.equivalence.images import RuntimeImageSnapshot
from benchmark.equivalence.table_snapshots import (
    RuntimeTableSnapshot,
)
from openhcs.domains.microscopy.axes import Microscopy


@dataclass(frozen=True, slots=True)
class ExportedTableAxis:
    """One execution axis of exported tables, numbered in a measurement dialect."""

    axis_id: str
    dialect: MeasurementDialect


@dataclass(frozen=True, slots=True)
class RuntimeOutputSnapshot:
    """Semantic snapshot of runtime file outputs."""

    tables: tuple[RuntimeTableSnapshot, ...] = ()
    images: tuple[RuntimeImageSnapshot, ...] = ()

    @classmethod
    def from_export_observation(
        cls,
        observation: RuntimeExportObservation,
        *,
        source_workspaces: tuple[Path, ...] = (),
        image_set_policy: SourceImageSetIdentityPolicy = SourceImageSetIdentityPolicy(),
        execution_axis: ExportedTableAxis | None = None,
    ) -> "RuntimeOutputSnapshot":
        """Build a semantic output snapshot from observed runtime exports."""
        return cls(
            tables=cls.exported_table_snapshots(
                observation,
                execution_axis=execution_axis,
            ),
            images=cls.image_snapshots(
                observation.image_outputs,
                source_workspaces=source_workspaces,
                image_set_policy=image_set_policy,
            ),
        )

    @classmethod
    def exported_table_snapshots(
        cls,
        observation: RuntimeExportObservation,
        *,
        execution_axis: ExportedTableAxis | None = None,
        source_tables: tuple[RuntimeTableSnapshot, ...] | None = None,
    ) -> tuple[RuntimeTableSnapshot, ...]:
        """Derive each actual axis from admitted physical export tables."""
        tables = (
            tuple(
                RuntimeTableSnapshot.from_csv(path)
                for path in observation.table_outputs
            )
            if source_tables is None
            else source_tables
        )
        if tuple(table.path for table in tables) != observation.table_outputs:
            raise ValueError(
                "Prepared table sources differ from actual export observation."
            )
        if execution_axis is not None:
            execution_axis_id = execution_axis.axis_id
            for path in observation.table_outputs:
                if path not in observation.outputs.sample_numbers_by_export_path:
                    continue
                numbers = observation.outputs.sample_numbers_by_export_path[path][
                    execution_axis_id
                ]
                if tuple(sorted(numbers)) != tuple(
                    range(min(numbers), max(numbers) + 1)
                ):
                    raise ValueError(
                        "Comparison requires an exporter-admitted contiguous local image domain."
                    )
            tables = tuple(
                (
                    table.for_image_numbers(
                        observation.outputs.sample_numbers_by_export_path[table.path][
                            execution_axis_id
                        ],
                        dialect=execution_axis.dialect,
                        image_number_domain=tuple(
                            number
                            for numbers in observation.outputs.sample_numbers_by_export_path[
                                table.path
                            ].values()
                            for number in numbers
                        ),
                    )
                    if table.path in observation.outputs.sample_numbers_by_export_path
                    else table
                )
                for table in tables
            )
        return RuntimeTableNamespaceAdapter.normalize(tables)

    @classmethod
    def image_snapshots(
        cls,
        paths: tuple[Path, ...],
        *,
        source_workspaces: tuple[Path, ...],
        image_set_policy: SourceImageSetIdentityPolicy,
    ) -> tuple[RuntimeImageSnapshot, ...]:
        """Compare declared Z image sets while retaining every physical export."""
        if (
            not paths
            or not source_workspaces
            or image_set_policy.is_identity_component(Microscopy.ZIndex)
        ):
            return tuple(RuntimeImageSnapshot.from_image_file(path) for path in paths)
        expected_paths = frozenset(path.absolute() for path in paths)
        images = []
        for root in dict.fromkeys(Path(root).absolute() for root in source_workspaces):
            metadata = WorkspaceMetadataSubdirectories.from_path(
                workspace_metadata_config().metadata_path(root)
            ).metadata
            workspace = VirtualWorkspaceSourceProjection.from_workspace_metadata_if_available(
                root, metadata
            )
            projections = tuple(
                projection
                for virtual_path in workspace.relative_virtual_paths()
                for projection in (
                    workspace.source_projections_by_virtual_path[virtual_path],
                )
                if projection.projection_role is SourceArtifactRole
                and (root / projection.ref.backend_address).absolute() in expected_paths
            )
            if not projections:
                continue
            whole_images_list = []
            plane_cohorts: dict[tuple[object, ...], list] = {}
            for projection in SourceProjectionSet(projections).artifact_projections:
                cohort_key = projection.image_plane_cohort_key(image_set_policy)
                if cohort_key is None:
                    whole_images_list.append(projection)
                else:
                    plane_cohorts.setdefault(cohort_key, []).append(projection)
            ordered_groups = []
            for cohort_group in plane_cohorts.values():
                stack_axis = AxisFamily.active().one(StackAxis)
                stack_values = tuple(
                    projection.component_value(stack_axis) for projection in cohort_group
                )
                if any(value is None or not value.isdecimal() for value in stack_values):
                    raise ValueError(
                        f"Exported {stack_axis.name} planes require integral source "
                        "coordinates."
                    )
                ordered = tuple(
                    projection
                    for _, projection in sorted(
                        zip((int(value) for value in stack_values), cohort_group, strict=True),
                        key=lambda item: item[0],
                    )
                )
                first_value = int(ordered[0].component_value(stack_axis))
                if tuple(
                    int(projection.component_value(stack_axis)) for projection in ordered
                ) != tuple(range(first_value, first_value + len(ordered))):
                    raise ValueError(
                        f"Exported {stack_axis.name} planes must be unique and contiguous."
                    )
                ordered_groups.append(ordered)
            whole_images = tuple(whole_images_list)
            plane_groups = tuple(ordered_groups)
            for projection in whole_images:
                if projection.ref.source_axis_indices:
                    raise ValueError(
                        "Whole image exports cannot select hidden source axes."
                    )
                images.append(
                    RuntimeImageSnapshot.from_image_file(
                        (root / projection.ref.backend_address).absolute()
                    )
                )
            for group in plane_groups:
                images.append(
                    RuntimeImageSnapshot.from_source_planes(group, workspace_root=root)
                )
        snapshot = cls(images=tuple(images))
        snapshot.require_image_file_coverage(expected_paths)
        return snapshot.images

    def require_image_file_coverage(self, paths: frozenset[Path]) -> None:
        """Require each physical image export to own exactly one compared image."""
        covered = tuple(
            path.absolute() for image in self.images for path in image.physical_paths
        )
        if len(covered) != len(set(covered)) or frozenset(covered) != frozenset(
            path.absolute() for path in paths
        ):
            raise ValueError(
                "Compared images must cover every physical image file exactly once."
            )

    @classmethod
    def from_artifact_execution_observation(
        cls,
        observation: RuntimeArtifactExecutionObservation,
        *,
        source_workspaces: tuple[Path, ...] = (),
    ) -> "RuntimeOutputSnapshot":
        """Build a snapshot from files owned by observed runtime artifacts."""
        return cls.from_export_observation(
            observation.exports.with_runtime_artifact_tables(
                observation.records_by_axis
            ),
            source_workspaces=source_workspaces,
            image_set_policy=observation.source_image_set_identity_policy,
        )

    @classmethod
    def from_output_root(
        cls,
        output_root: Path,
        *,
        image_set_policy: SourceImageSetIdentityPolicy = SourceImageSetIdentityPolicy(),
    ) -> "RuntimeOutputSnapshot":
        """Build a semantic output snapshot from an output directory."""
        root = Path(output_root)
        if not root.exists():
            raise FileNotFoundError(f"Runtime output root does not exist: {root}")
        return cls.from_export_observation(
            RuntimeExportObservation.from_output_root(root),
            source_workspaces=(root,),
            image_set_policy=image_set_policy,
        )


def table_paths(output_root: Path) -> tuple[Path, ...]:
    """Return non-empty CSV output paths under an output root."""
    root = Path(output_root)
    return tuple(
        path
        for path in sorted(root.rglob("*.csv"))
        if path.is_file() and path.stat().st_size > 0
    )


class RuntimeTableNamespaceAdapter(ABC, metaclass=AutoRegisterMeta):
    """Normalize file-export table namespace without changing table contents."""

    __registry_key__ = "namespace_adapter"
    __registry__: ClassVar[dict[str, type["RuntimeTableNamespaceAdapter"]]] = {}
    namespace_adapter: ClassVar[str | None] = None

    @classmethod
    def normalize(
        cls,
        tables: tuple[RuntimeTableSnapshot, ...],
    ) -> tuple[RuntimeTableSnapshot, ...]:
        adapters = tuple(
            adapter_type()
            for adapter_type in cls.__registry__.values()
            if adapter_type().supports(tables)
        )
        if not adapters:
            return tables
        if len(adapters) > 1:
            names = tuple(type(adapter).__name__ for adapter in adapters)
            raise ValueError(
                "Ambiguous runtime table namespace adapters for exported tables: "
                f"{names!r}."
            )
        return adapters[0].normalize_tables(tables)

    @abstractmethod
    def supports(self, tables: tuple[RuntimeTableSnapshot, ...]) -> bool:
        """Return whether this adapter owns the table namespace."""

    @abstractmethod
    def normalize_tables(
        self,
        tables: tuple[RuntimeTableSnapshot, ...],
    ) -> tuple[RuntimeTableSnapshot, ...]:
        """Return semantic table snapshots with normalized path identities."""


class CommonStemRuntimeTableNamespaceAdapter(RuntimeTableNamespaceAdapter):
    """Remove an exporter-wide filename namespace shared by all table outputs."""

    namespace_adapter = "common_stem"

    def supports(self, tables: tuple[RuntimeTableSnapshot, ...]) -> bool:
        return _common_table_namespace_prefix(tables) is not None

    def normalize_tables(
        self,
        tables: tuple[RuntimeTableSnapshot, ...],
    ) -> tuple[RuntimeTableSnapshot, ...]:
        prefix = _common_table_namespace_prefix(tables)
        if prefix is None:
            return tables
        return tuple(
            replace(
                table,
                path=table.path.with_name(
                    f"{table.path.stem[len(prefix):]}{table.path.suffix}"
                ),
            )
            for table in tables
        )


def _common_table_namespace_prefix(
    tables: tuple[RuntimeTableSnapshot, ...],
) -> str | None:
    if len(tables) < 2:
        return None
    stems = tuple(table.path.stem for table in tables)
    shared = commonprefix(stems)
    if "_" not in shared:
        return None
    prefix = shared[: shared.rfind("_") + 1]
    suffixes = tuple(stem[len(prefix) :] for stem in stems)
    if not prefix or any(not suffix for suffix in suffixes):
        return None
    if all(_table_has_object_identity(table) for table in tables):
        return None
    return prefix


def _table_has_object_identity(table: RuntimeTableSnapshot) -> bool:
    normalized_header = {_normalize_table_header_field(field) for field in table.header}
    return bool(
        normalized_header & set(MeasurementRowAxisField.object_id_field_names())
    )


def _normalize_table_header_field(field: str) -> str:
    return normalize_runtime_identifier(field)


def image_paths(output_root: Path) -> tuple[Path, ...]:
    """Return image output paths under an output root."""
    root = Path(output_root)
    return tuple(
        path
        for path in sorted(root.rglob("*"))
        if path.is_file() and _is_image_path(path)
    )


def _is_image_path(path: Path) -> bool:
    return ImageFileFormat.is_image_path(path)

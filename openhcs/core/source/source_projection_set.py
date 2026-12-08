"""Source projection sets, diagnostics, and metadata serialization."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import PurePosixPath
from typing import Any, ClassVar, Mapping, cast

from openhcs.core.axes.axis_declarations import AxisFamily, StackAxis
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_binding_roles import (
    PrimaryPlaneRole,
    SourceArtifactRole,
)
from openhcs.core.source.source_matching import (
    source_component_metadata_values,
    source_metadata_component,
    source_metadata_values_equal,
    with_declared_source_metadata,
    with_source_component_metadata,
)
from openhcs.core.source.source_metadata import (
    SourceMetadataFields,
    source_metadata_scalar,
)
from openhcs.core.source.source_metadata_records import source_metadata_dict
from openhcs.core.source.source_projection import (
    SourceArtifactProjection,
    SourcePlaneProjection,
    SourceProjection,
)


class SourceDatasetDiagnostic(ABC):
    """Nominal root for typed store diagnostics retained with a source dataset."""

    @abstractmethod
    def metadata_payload(self) -> Mapping[str, Any]:
        """Return this diagnostic's leaf-owned canonical metadata payload."""


@dataclass(frozen=True)
class SourceProjectionSet:
    """Validated source projection set for one OpenHCS source workspace."""

    projections: tuple[SourceProjection, ...]
    diagnostics: tuple[SourceDatasetDiagnostic, ...] = ()

    def __post_init__(self) -> None:
        projections = tuple(self.projections)
        if not projections:
            raise ValueError("SourceProjectionSet requires at least one projection.")
        if any(
            False for projection in projections
        ):
            raise TypeError(
                "SourceProjectionSet.projections must contain SourceProjection values."
            )
        diagnostics = tuple(self.diagnostics)
        if any(
            False
            for diagnostic in diagnostics
        ):
            raise TypeError(
                "SourceProjectionSet.diagnostics must contain "
                "SourceDatasetDiagnostic values."
            )
        seen: set[tuple[object, ...]] = set()
        for projection in projections:
            identity = projection.identity_key
            if identity in seen:
                raise ValueError(
                    f"Duplicate source projection address: {projection.address}"
                )
            seen.add(identity)
        object.__setattr__(self, "projections", projections)
        object.__setattr__(self, "diagnostics", diagnostics)

    @property
    def plane_projections(self) -> tuple[SourcePlaneProjection, ...]:
        """Return projections that define primary image-plane semantics."""

        return cast(
            tuple[SourcePlaneProjection, ...],
            tuple(
                projection
                for projection in self.projections
                if projection.projection_role is PrimaryPlaneRole
            ),
        )

    @property
    def artifact_projections(self) -> tuple[SourceArtifactProjection, ...]:
        """Return projections that define typed source artifacts."""

        return cast(
            tuple[SourceArtifactProjection, ...],
            tuple(
                projection
                for projection in self.projections
                if projection.projection_role is SourceArtifactRole
            ),
        )

    def image_export_groups(
        self,
        image_set_policy: SourceImageSetIdentityPolicy,
    ) -> tuple[
        tuple[SourceArtifactProjection, ...],
        tuple[tuple[SourceArtifactProjection, ...], ...],
    ]:
        """Partition whole exports and ordered stack-plane cohorts from one set.

        Producer, execution scope and all other source coordinates remain
        distinct. Coordinates alone never declare a pixel axis.
        """
        whole_images = []
        groups: dict[tuple[object, ...], list[SourceArtifactProjection]] = {}
        for projection in self.artifact_projections:
            key = projection.image_plane_cohort_key(image_set_policy)
            if key is None:
                whole_images.append(projection)
            else:
                groups.setdefault(key, []).append(projection)
        ordered_groups = []
        for group in groups.values():
            stack_axis = AxisFamily.active().one(StackAxis)
            stack_values = tuple(
                projection.component_value(stack_axis) for projection in group
            )
            if any(value is None or not value.isdecimal() for value in stack_values):
                raise ValueError(
                    f"Exported {stack_axis.name} planes require integral source "
                    "coordinates."
                )
            ordered = tuple(
                projection
                for _, projection in sorted(
                    zip((int(value) for value in stack_values), group, strict=True),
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
        return tuple(whole_images), tuple(ordered_groups)

    @property
    def execution_anchor_projections(self) -> tuple[SourceProjection, ...]:
        """Return primary planes, or typed artifacts for artifact-only source sets."""

        return self.plane_projections or self.artifact_projections

    def metadata_dict(
        self,
        *,
        parser: Any,
        microscope_handler_name: str,
        source_filename_parser_name: str,
        grid_dimensions: list[int],
        pixel_size: float,
        available_backends: Mapping[str, bool] | None = None,
        main: bool | None = None,
        results_dir: str | None = None,
        image_extension: str = ".tif",
    ) -> dict[str, Any]:
        """Serialize the projection set to one OpenHCS subdirectory metadata dict."""

        serializer = SourceProjectionMetadataSerializer(
            parser=parser,
            image_extension=image_extension,
        )
        return serializer.metadata_dict(
            self,
            microscope_handler_name=microscope_handler_name,
            source_filename_parser_name=source_filename_parser_name,
            grid_dimensions=grid_dimensions,
            pixel_size=pixel_size,
            available_backends=available_backends,
            main=main,
            results_dir=results_dir,
        )


@dataclass(frozen=True)
class SourceProjectionMetadataSerializer:
    """Serialize projection identity into OpenHCS metadata-compatible fields."""

    WORKSPACE_MAPPING_FIELD: ClassVar[str] = "workspace_mapping"
    SOURCE_METADATA_FIELD: ClassVar[str] = "source_metadata"
    SOURCE_PROJECTION_FIELD: ClassVar[str] = "source_projection"
    IMAGE_METADATA_FIELD: ClassVar[str] = "image_metadata"
    MICROSCOPE_HANDLER_NAME_FIELD: ClassVar[str] = "microscope_handler_name"
    SOURCE_FILENAME_PARSER_NAME_FIELD: ClassVar[str] = "source_filename_parser_name"
    GRID_DIMENSIONS_FIELD: ClassVar[str] = "grid_dimensions"
    PIXEL_SIZE_FIELD: ClassVar[str] = "pixel_size"
    IMAGE_FILES_FIELD: ClassVar[str] = "image_files"
    AVAILABLE_BACKENDS_FIELD: ClassVar[str] = "available_backends"
    MAIN_FIELD: ClassVar[str] = "main"
    RESULTS_DIR_FIELD: ClassVar[str] = "results_dir"
    SOURCE_DIAGNOSTICS_FIELD: ClassVar[str] = "source_diagnostics"

    parser: Any
    image_extension: str = ".tif"
    path_prefix: str | None = None

    def metadata_dict(
        self,
        projection_set: SourceProjectionSet,
        *,
        microscope_handler_name: str,
        source_filename_parser_name: str,
        grid_dimensions: list[int],
        pixel_size: float,
        available_backends: Mapping[str, bool] | None = None,
        main: bool | None = None,
        results_dir: str | None = None,
        projection_paths: tuple[tuple[SourceProjection, str], ...] | None = None,
    ) -> dict[str, Any]:
        """Return an OpenHCS subdirectory metadata dictionary."""

        if projection_paths is None:
            projection_paths = self.projection_paths(projection_set)
        execution_anchors = projection_set.execution_anchor_projections
        metadata: dict[str, Any] = {
            self.MICROSCOPE_HANDLER_NAME_FIELD: microscope_handler_name,
            self.SOURCE_FILENAME_PARSER_NAME_FIELD: source_filename_parser_name,
            self.GRID_DIMENSIONS_FIELD: list(grid_dimensions),
            self.PIXEL_SIZE_FIELD: pixel_size,
            self.IMAGE_FILES_FIELD: [
                path
                for projection, path in projection_paths
                if projection in execution_anchors
            ],
            **self.component_metadata(projection_set),
            self.AVAILABLE_BACKENDS_FIELD: dict(
                available_backends
                if available_backends is not None
                else self._available_backends(projection_set)
            ),
            **self.projection_fields(projection_paths),
        }
        if main is not None:
            metadata[self.MAIN_FIELD] = main
        if results_dir is not None:
            metadata[self.RESULTS_DIR_FIELD] = results_dir
        if projection_set.diagnostics:
            metadata[self.SOURCE_DIAGNOSTICS_FIELD] = [
                dict(diagnostic.metadata_payload())
                for diagnostic in projection_set.diagnostics
            ]
        return metadata

    def component_metadata(
        self,
        projection_set: SourceProjectionSet,
        *,
        labels: Mapping[type[Axis], Mapping[str, str | None] | None] | None = None,
    ) -> dict[str, dict[str, str | None]]:
        """Project inventory keys from typed addresses; labels cannot add keys."""
        metadata = {}
        for component in AxisFamily.active().axes:
            values = self._component_values(projection_set, component)
            component_labels = (labels or {}).get(component) or {}
            metadata[
                component.metadata_collection_field
            ] = {
                value: label if label is not None else component_labels.get(value)
                for value, label in values.items()
            }
        return metadata

    @classmethod
    def projection_fields(
        cls,
        projection_paths: tuple[tuple[SourceProjection, str], ...],
    ) -> dict[str, Any]:
        """Serialize the coherent path-keyed projection fields as one unit."""

        return {
            **cls.workspace_fields(projection_paths),
            cls.SOURCE_PROJECTION_FIELD: cls.projection_records(projection_paths),
        }

    @classmethod
    def projection_records(
        cls,
        projection_paths: tuple[tuple[SourceProjection, str], ...],
    ) -> list[dict[str, Any]]:
        """Encode producer records independently of normalized workspace views."""
        return [
            cls._source_projection_payload(projection, path)
            for projection, path in projection_paths
        ]

    @classmethod
    def workspace_fields(
        cls,
        projection_paths: tuple[tuple[SourceProjection, str], ...],
    ) -> dict[str, Any]:
        """Derive normalized workspace views without encoding image records."""
        return {
            cls.WORKSPACE_MAPPING_FIELD: {
                path: projection.ref.to_workspace_mapping()
                for projection, path in projection_paths
            },
            cls.SOURCE_METADATA_FIELD: {
                path: cls._source_metadata(projection)
                for projection, path in projection_paths
            },
        }

    def projection_paths(
        self,
        projection_set: SourceProjectionSet,
    ) -> tuple[tuple[SourceProjection, str], ...]:
        """Return canonical workspace paths for one complete projection set."""

        execution_anchors = projection_set.execution_anchor_projections
        projection_paths = tuple(
            (
                projection,
                self.virtual_path(
                    projection,
                    execution_anchor=projection in execution_anchors,
                ),
            )
            for projection in projection_set.projections
        )
        paths = tuple(path for _projection, path in projection_paths)
        if len(paths) != len(set(paths)):
            raise ValueError(
                "Source projection addresses must produce unique virtual workspace "
                f"paths: {paths!r}."
            )
        return projection_paths

    def virtual_path(
        self,
        projection: SourceProjection,
        *,
        execution_anchor: bool,
    ) -> str:
        """Render and validate one canonical typed source virtual path."""

        address = projection.require_address(
            "Aggregate source artifacts require an explicit persisted path."
        )
        path = self.parser.construct_filename(
            self.parser.bind_declared_values(
                (
                    (component, _parser_component(value))
                    for component, value in address.component_values().items()
                ),
                extension=self.image_extension,
            )
        )
        parsed = self.parser.parse_filename(path)
        if parsed is None:
            raise ValueError(
                f"Generated virtual filename is not parser-readable: {path!r}"
            )
        parsed_address = OpenHCSPlaneAddress.from_component_values(
            parsed.declared_values()
        )
        if parsed_address != address:
            raise ValueError(
                "Generated virtual filename parsed to a different address: "
                f"{path!r} -> {parsed_address!r}, expected {address!r}."
            )
        virtual_path = projection.virtual_workspace_path(
            path,
            execution_anchor=execution_anchor,
        )
        if self.path_prefix is None:
            return virtual_path
        return str(PurePosixPath(self.path_prefix) / virtual_path)

    def _component_values(
        self,
        projection_set: SourceProjectionSet,
        component: type[Axis],
    ) -> dict[str, str | None]:
        values: dict[str, str | None] = {}
        for projection in projection_set.projections:
            key = projection.component_value(component)
            if key is None:
                continue
            label = projection.component_labels.get(component.name)
            previous = values.get(key)
            if previous is not None and label is not None and previous != label:
                raise ValueError(
                    f"Conflicting label for {component.name}={key!r}: "
                    f"{previous!r} vs {label!r}."
                )
            values[key] = label if label is not None else previous
        return values

    def _available_backends(
        self,
        projection_set: SourceProjectionSet,
    ) -> dict[str, bool]:
        return {
            projection.ref.backend: True for projection in projection_set.projections
        }

    @classmethod
    def _source_metadata(
        cls,
        projection: SourceProjection,
    ) -> dict[str, SourceMetadataValue]:
        metadata = source_metadata_dict(projection.source_metadata)
        source_component_fields = {
            field: value
            for field, value in SourceMetadataFields.scalar_items(metadata)
            if (
                (component := source_metadata_component(field)) is not None
                and field != component.name
            )
        }
        if source_component_fields:
            metadata = with_declared_source_metadata(
                metadata,
                source_component_fields,
                path=projection.ref.backend_address,
            )
        declared_metadata = dict(SourceMetadataFields.declared_items(metadata))
        for component, value in projection.source_component_values():
            normalized_value = metadata.get(component.name)
            conflicts_with_address = (
                normalized_value is not None
                and not isinstance(normalized_value, Mapping)
                and not source_metadata_values_equal(
                    source_metadata_scalar(normalized_value),
                    value,
                )
            )
            provenance_values = source_component_metadata_values(
                declared_metadata,
                component,
            )
            if conflicts_with_address and not any(
                source_metadata_values_equal(source_value, normalized_value)
                for source_value in provenance_values
            ):
                raise ValueError(
                    f"Source metadata {component.name}={normalized_value!r} conflicts "
                    f"with canonical {component.name}={value!r}."
                )
            metadata = with_source_component_metadata(metadata, component, value)
        projection.for_projection_source_metadata(metadata)
        projection.extend_source_metadata(metadata)
        return metadata

    @classmethod
    def _source_projection_payload(
        cls,
        projection: SourceProjection,
        path: str,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "virtual_path": path,
            "address": projection.serialized_address(),
            "ref": projection.ref.to_workspace_mapping(),
            "projection_role": projection.projection_role.name,
        }
        projection.for_projection_source_projection_payload(payload)
        if projection.source_metadata:
            payload["source_metadata"] = source_metadata_dict(
                projection.source_metadata
            )
        if projection.component_labels:
            payload["component_labels"] = dict(projection.component_labels)
        execution_scope = projection.serialized_execution_scope()
        if execution_scope is not None:
            payload["execution_scope"] = execution_scope
        projection.extend_serialized_payload(payload)
        return payload


def _parser_component(value: str) -> str | int:
    """Preserve semantic numeric axes while letting parsers own formatting."""

    return int(value) if value.isdecimal() else value

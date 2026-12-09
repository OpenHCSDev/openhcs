from __future__ import annotations

from dataclasses import Field, asdict, dataclass, field, fields
from typing import Any, Dict, List, Mapping, Optional

from arraypipe.axes.axis_declarations import AxisFamily
from arraypipe.dataset_sources.filename_parser import (
    MetadataViewDocument,
    MetadataViewEntry,
)
from arraypipe.dataset_sources.interfaces import MetadataHandler
from arraypipe.dataset_sources.metadata_component_values import MetadataComponentValueSet
from arraypipe.source.source_projection_set import SourceProjectionMetadataSerializer



@dataclass(frozen=True)
class WorkspaceMetadata:
    """
    Declarative OpenHCS metadata structure.

    Fail-loud: All fields are required, no defaults, no fallbacks.
    """

    source_handler_name: str = field(
        metadata={
            "subdirectory_aggregation": "consistent",
            "persisted_key": SourceProjectionMetadataSerializer.SOURCE_HANDLER_NAME_FIELD,
        }
    )
    source_filename_parser_name: str = field(
        metadata={"subdirectory_aggregation": "consistent"}
    )
    grid_dimensions: List[int]
    pixel_size: float
    image_files: List[str]
    axis_value_labels: Dict[str, Optional[Dict[str, Optional[str]]]]
    """Value labels per declared axis, keyed by its ``metadata_collection_field``."""
    available_backends: Dict[str, bool] = field(
        metadata={"subdirectory_aggregation": "merge_mapping"}
    )
    workspace_mapping: Optional[Dict[str, Any]] = field(
        default=None,
        metadata={"subdirectory_aggregation": "merge_mapping"},
    )  # Virtual path -> path string or structured backend ref
    source_metadata: Optional[Dict[str, Dict[str, str]]] = (
        None  # Virtual or real path → source metadata fields
    )
    source_projection: Optional[List[Dict[str, Any]]] = (
        None  # Typed source-plane projection records
    )
    source_diagnostics: Optional[List[Dict[str, Any]]] = (
        None  # Source-level exclusions and warnings
    )
    main: Optional[bool] = (
        None  # Indicates if this subdirectory is the primary/input subdirectory
    )
    results_dir: Optional[str] = (
        None  # Sibling directory containing analysis results for this subdirectory
    )

    @classmethod
    def consistent_subdirectory_fields(cls) -> tuple[str, ...]:
        """Fields that must agree across every subdirectory of a dataset."""
        return tuple(
            cls.persisted_key(f)
            for f in fields(cls)
            if f.metadata.get("subdirectory_aggregation") == "consistent"
        )

    @classmethod
    def merged_subdirectory_fields(cls) -> tuple[str, ...]:
        """Mapping fields merged across subdirectories of a dataset."""
        return tuple(
            cls.persisted_key(f)
            for f in fields(cls)
            if f.metadata.get("subdirectory_aggregation") == "merge_mapping"
        )

    @staticmethod
    def persisted_key(declared_field: Field) -> str:
        """The key this field is stored under in openhcs_metadata.json."""
        return declared_field.metadata.get("persisted_key", declared_field.name)

    @staticmethod
    def collection_fields() -> tuple[str, ...]:
        """Persisted value-label keys, one per declared axis."""

        return tuple(axis.metadata_collection_field for axis in AxisFamily.active().axes)

    @staticmethod
    def labels_by_field(
        values_by_axis: Mapping[type[Axis], Any],
    ) -> Dict[str, Any]:
        """Key one axis-keyed mapping by persisted collection field."""

        return {
            axis.metadata_collection_field: values_by_axis[axis]
            for axis in AxisFamily.active().axes
        }

    def labels_for(self, axis: type[Axis]) -> Optional[Dict[str, Optional[str]]]:
        return self.axis_value_labels[axis.metadata_collection_field]

    def to_document(self) -> Dict[str, Any]:
        """The persisted subdirectory record: value labels sit at top level."""

        document = {
            self.persisted_key(declared_field): value
            for declared_field, value in zip(fields(self), asdict(self).values())
        }
        document.update(document.pop("axis_value_labels"))
        return document

    @classmethod
    def from_component_value_set(
        cls,
        *,
        component_values: MetadataComponentValueSet,
        source_handler_name: str,
        source_filename_parser_name: str,
        grid_dimensions: List[int],
        pixel_size: float,
        image_files: List[str],
        available_backends: Dict[str, bool],
        source_diagnostics: Optional[List[Dict[str, Any]]] = None,
        main: Optional[bool] = None,
    ) -> WorkspaceMetadata:
        """Construct persisted metadata from per-axis value labels."""

        def serialized_values(
            component: type[Axis],
        ) -> Optional[Dict[str, str | None]]:
            values = component_values._component_values.value_for(component)
            return None if values is None else dict(values)

        return cls(
            source_handler_name=source_handler_name,
            source_filename_parser_name=source_filename_parser_name,
            grid_dimensions=grid_dimensions,
            pixel_size=pixel_size,
            image_files=image_files,
            axis_value_labels=cls.labels_by_field(
                {component: serialized_values(component) for component in AxisFamily.active().axes}
            ),
            available_backends=available_backends,
            source_diagnostics=source_diagnostics,
            main=main,
        )


def build_metadata_view_document(
    handler: MetadataHandler,
    dataset_root: object,
    source_handler: object,
) -> MetadataViewDocument:
    """Build a metadata view document from a metadata handler and its source handler."""

    component_values = handler.component_value_set(dataset_root)
    grid_dims = handler.get_metadata_grid_dimensions(dataset_root)
    pixel_size = handler.get_metadata_pixel_size(dataset_root)
    image_files = handler.get_image_files(dataset_root)

    parser = source_handler.parser
    if parser is None:
        raise ValueError(
            f"{source_handler.__class__.__name__} cannot build metadata view without a parser."
        )

    metadata = WorkspaceMetadata.from_component_value_set(
        component_values=component_values,
        source_handler_name=source_handler.source_name,
        source_filename_parser_name=parser.__class__.__name__,
        grid_dimensions=list(grid_dims),
        pixel_size=pixel_size,
        image_files=image_files,
        available_backends={"disk": True},
        source_diagnostics=[
            dict(diagnostic) for diagnostic in handler.source_diagnostics(dataset_root)
        ]
        or None,
        main=None,
    )
    title = f"Metadata - {source_handler.source_name}"
    return MetadataViewDocument(
        title=title,
        entries=(
            MetadataViewEntry(
                name=source_handler.source_name,
                object_instance=metadata,
                summary=f"Image files: {len(metadata.image_files)} (hidden)",
            ),
        ),
    )

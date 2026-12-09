from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, fields
from enum import Enum
from pathlib import Path
from typing import Any, Literal

from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.workspace_export import (
    CPAWorkspacePanel,
    CPAWorkspaceRenderer,
)


class CellProfilerObjectTableMode(str, Enum):
    """ExportToDatabase object-table layout requested by a CP pipeline."""

    def __new__(cls, value: str, cellprofiler_literal: str):
        member = str.__new__(cls, value)
        member._value_ = value
        member._cellprofiler_literal = cellprofiler_literal
        return member

    PER_OBJECT = ("per_object", "one table per object type")
    COMBINED = ("combined", "single object table")
    VIEW = ("view", "single object view")

    @property
    def cellprofiler_literal(self) -> str:
        return self._cellprofiler_literal

    @property
    def is_per_object(self) -> bool:
        return self is CellProfilerObjectTableMode.PER_OBJECT

    @property
    def uses_combined_objects(self) -> bool:
        return not self.is_per_object

    @property
    def writes_combined_table(self) -> bool:
        return self is CellProfilerObjectTableMode.COMBINED

    @classmethod
    def from_cellprofiler(cls, value: str) -> CellProfilerObjectTableMode:
        """Parse a public enum value or CellProfiler UI literal."""

        normalized = value.strip().casefold()
        matches = tuple(
            member
            for member in cls
            if normalized in {member.value, member.cellprofiler_literal}
        )
        if len(matches) != 1:
            raise ValueError(
                f"Unsupported ExportToDatabase object table mode {value!r}."
            )
        return matches[0]


PLATE_METADATA_TAG = "Plate"
"""CellProfiler's default metadata tag naming an image's plate."""


WELL_METADATA_TAG = "Well"
"""CellProfiler's default metadata tag naming an image's well."""


@dataclass(frozen=True)
class _DatabaseExportParameterMapping:
    add_table_prefix: bool
    access_images_via_url: bool
    wants_group_fields: bool
    write_image_thumbnails: bool
    table_prefix: str | None = None
    image_url_prepend: str | None = None
    group_fields: tuple[str, ...] | None = None
    thumbnail_image_names: tuple[str, ...] | None = None

    @classmethod
    def from_mapping(cls, parameters: Mapping[str, Any]) -> _DatabaseExportParameterMapping:
        return cls(
            add_table_prefix=parameters["add_table_prefix"],
            access_images_via_url=parameters["access_images_via_url"],
            wants_group_fields=parameters["wants_group_fields"],
            write_image_thumbnails=parameters["write_image_thumbnails"],
            table_prefix=parameters.get("table_prefix"),
            image_url_prepend=parameters.get("image_url_prepend"),
            group_fields=parameters.get("group_fields"),
            thumbnail_image_names=parameters.get("thumbnail_image_names"),
        )

    def apply_conditional_defaults(self, values: dict[str, Any]) -> None:
        if self.add_table_prefix:
            if self.table_prefix is None:
                raise KeyError("table_prefix")
            values["table_prefix"] = self.table_prefix
        else:
            values["table_prefix"] = ""
        if self.access_images_via_url:
            if self.image_url_prepend is None:
                raise KeyError("image_url_prepend")
            values["image_url_prepend"] = self.image_url_prepend
        else:
            values["image_url_prepend"] = ""
        if self.wants_group_fields:
            if self.group_fields is None:
                raise KeyError("group_fields")
            values["group_fields"] = self.group_fields
        else:
            values["group_fields"] = ()
        if self.write_image_thumbnails:
            if self.thumbnail_image_names is None:
                raise KeyError("thumbnail_image_names")
            values["thumbnail_image_names"] = self.thumbnail_image_names
        else:
            values["thumbnail_image_names"] = ()


@dataclass(frozen=True, slots=True)
class CellProfilerDatabaseExportSettings:
    """Subset of CellProfiler ExportToDatabase settings needed for CPA projection."""

    sqlite_file: str
    experiment_name: str
    table_prefix: str
    object_table_mode: CellProfilerObjectTableMode
    selected_objects: tuple[str, ...] | None
    wants_properties_file: bool
    wants_relationship_tables: bool
    wants_workspace_file: bool = False
    workspace_panels: tuple[CPAWorkspacePanel, ...] = ()
    maximum_column_name_length: int = 64
    location_object: str | None = None
    plate_type: str | None = None
    plate_metadata: str = PLATE_METADATA_TAG
    well_metadata: str = WELL_METADATA_TAG
    image_url_prepend: str = ""
    group_fields: tuple[tuple[str, str], ...] = ()
    classification_type: Literal["object", "image"] = "object"
    phenotype_class_table: str = ""
    calculate_per_image_mean: bool = False
    calculate_per_image_median: bool = False
    calculate_per_image_standard_deviation: bool = False
    write_image_thumbnails: bool = False
    thumbnail_image_names: tuple[str, ...] = ()
    auto_scale_thumbnail_intensities: bool = True

    @classmethod
    def from_export_parameters(
        cls, parameters: Mapping[str, Any]
    ) -> CellProfilerDatabaseExportSettings:
        """Bind the public export controls to the declared settings schema."""
        values = {
            field.name: parameters[field.name]
            for field in fields(cls)
            if field.name in parameters
        }
        _DatabaseExportParameterMapping.from_mapping(parameters).apply_conditional_defaults(values)
        return cls(**values)

    def __post_init__(self) -> None:
        if not self.sqlite_file:
            raise ValueError(
                "CellProfilerDatabaseExportSettings.sqlite_file is required."
            )
        if not self.experiment_name:
            raise ValueError(
                "CellProfilerDatabaseExportSettings.experiment_name is required."
            )
        if isinstance(self.maximum_column_name_length, bool):
            raise TypeError(
                "CellProfilerDatabaseExportSettings.maximum_column_name_length "
                "must be an integer."
            )
        if not 10 <= self.maximum_column_name_length <= 64:
            raise ValueError(
                "CellProfilerDatabaseExportSettings.maximum_column_name_length "
                "must be between 10 and 64."
            )
        object.__setattr__(
            self,
            "object_table_mode",
            (
                self.object_table_mode
            ),
        )
        if self.selected_objects is not None:
            normalized = tuple(str(name) for name in self.selected_objects)
            if any(not name for name in normalized):
                raise ValueError(
                    "CellProfilerDatabaseExportSettings.selected_objects cannot "
                    "contain empty object names."
                )
            object.__setattr__(self, "selected_objects", normalized)
        if self.location_object is not None:
            normalized_location = str(self.location_object).strip()
            object.__setattr__(
                self,
                "location_object",
                normalized_location or None,
            )
        plate_type = (
            None if self.plate_type is None else str(self.plate_type).strip() or None
        )
        plate_metadata = str(self.plate_metadata).strip()
        well_metadata = str(self.well_metadata).strip()
        if not plate_metadata:
            raise ValueError(
                "CellProfilerDatabaseExportSettings.plate_metadata is required."
            )
        if not well_metadata:
            raise ValueError(
                "CellProfilerDatabaseExportSettings.well_metadata is required."
            )
        object.__setattr__(self, "plate_type", plate_type)
        object.__setattr__(self, "plate_metadata", plate_metadata)
        object.__setattr__(self, "well_metadata", well_metadata)
        object.__setattr__(self, "image_url_prepend", str(self.image_url_prepend))
        normalized_groups = tuple(
            (str(name).strip(), str(columns).strip())
            for name, columns in self.group_fields
        )
        if any(not name or not columns for name, columns in normalized_groups):
            raise ValueError(
                "CellProfilerDatabaseExportSettings.group_fields requires non-empty "
                "group names and column expressions."
            )
        object.__setattr__(self, "group_fields", normalized_groups)
        if self.classification_type not in {"object", "image"}:
            raise ValueError(
                "CellProfilerDatabaseExportSettings.classification_type must be "
                "'object' or 'image'."
            )
        object.__setattr__(
            self,
            "phenotype_class_table",
            str(self.phenotype_class_table).strip(),
        )
        thumbnail_names = tuple(
            dict.fromkeys(str(name).strip() for name in self.thumbnail_image_names)
        )
        if any(not name for name in thumbnail_names):
            raise ValueError(
                "CellProfilerDatabaseExportSettings.thumbnail_image_names cannot "
                "contain empty names."
            )
        object.__setattr__(self, "thumbnail_image_names", thumbnail_names)

    def workspace_files(
        self, dialect: CellProfilerDatabaseColumnDialect
    ) -> dict[str, str]:
        """Resolve enabled workspace filenames from this exact export request."""
        if not self.wants_workspace_file:
            return {}
        if dialect.table_prefix != self.table_prefix:
            raise ValueError(
                "CPA workspace dialect disagrees with export table prefix."
            )
        name = str(Path(self.sqlite_file).with_suffix(""))
        prefix = self.table_prefix.removesuffix("_")
        if prefix:
            name = f"{name}_{prefix}"
        return {
            f"{name}.workspace": CPAWorkspaceRenderer(dialect).render(
                self.workspace_panels
            )
        }

    def exports_object(self, object_name: str) -> bool:
        """Return whether this export includes one declared object subject."""

        return self.selected_objects is None or object_name in self.selected_objects

    def for_settings_property_fields_for_table(self):
        """Handle settings presence for CPAPropertiesRenderer._property_fields_for_table."""
        return MeasurementSubject(MeasurementScope.OBJECT, self.location_object) if self.location_object is not None else None

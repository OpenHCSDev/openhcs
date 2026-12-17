from __future__ import annotations
from typing import cast

from collections.abc import Mapping
from dataclasses import dataclass, fields
from enum import Enum
from pathlib import Path
from typing import Literal

from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)

from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
)
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.workspace_export import (
    CPAWorkspacePanel,
    render_cpa_workspace,
)


class CellProfilerObjectTableMode(CellProfilerLiteralEnumMixin, str, Enum):
    """ExportToDatabase object-table layout requested by a CP pipeline."""

    def __new__(cls, value: str, cellprofiler_literal: str):
        member = str.__new__(cls, value)
        member._value_ = value
        member._cellprofiler_literal = cellprofiler_literal
        member.cellprofiler_literals = (cellprofiler_literal,)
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


PLATE_METADATA_TAG = "Plate"
"""CellProfiler's default metadata tag naming an image's plate."""


WELL_METADATA_TAG = "Well"
"""CellProfiler's default metadata tag naming an image's well."""


_CONDITIONAL_EXPORT_DEFAULTS: tuple[tuple[str, str, object], ...] = (
    ("add_table_prefix", "table_prefix", ""),
    ("access_images_via_url", "image_url_prepend", ""),
    ("wants_group_fields", "group_fields", ()),
    ("write_image_thumbnails", "thumbnail_image_names", ()),
)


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
        cls, parameters: Mapping[str, object]
    ) -> CellProfilerDatabaseExportSettings:
        """Bind the public export controls to the declared settings schema."""
        values = {
            field.name: parameters[field.name]
            for field in fields(cls)
            if field.name in parameters
        }
        for flag_key, value_key, default in _CONDITIONAL_EXPORT_DEFAULTS:
            if parameters[flag_key]:
                value = parameters.get(value_key)
                if value is None:
                    raise KeyError(value_key)
                values[value_key] = value
            else:
                values[value_key] = default
        raw_cls_type = str(values.get("classification_type", "object"))
        cls_type: Literal["object", "image"] = "image" if raw_cls_type == "image" else "object"
        raw_sel = values.get("selected_objects")
        sel_objs = tuple(str(x) for x in raw_sel) if isinstance(raw_sel, (list, tuple)) else None
        raw_panels = values.get("workspace_panels", ())
        panels = tuple(x for x in raw_panels if isinstance(x, CPAWorkspacePanel)) if isinstance(raw_panels, (list, tuple)) else ()
        raw_groups = values.get("group_fields", ())
        groups = tuple((str(a), str(b)) for a, b in raw_groups) if isinstance(raw_groups, (list, tuple)) else ()
        raw_thumbs = values.get("thumbnail_image_names", ())
        thumbs = tuple(str(x) for x in raw_thumbs) if isinstance(raw_thumbs, (list, tuple)) else ()
        loc_obj = values.get("location_object")
        p_type = values.get("plate_type")
        max_col = values.get("maximum_column_name_length", 64)
        return cls(
            sqlite_file=str(values["sqlite_file"]),
            experiment_name=str(values["experiment_name"]),
            table_prefix=str(values["table_prefix"]),
            object_table_mode=cast(CellProfilerObjectTableMode, values["object_table_mode"]),
            selected_objects=sel_objs,
            wants_properties_file=bool(values["wants_properties_file"]),
            wants_relationship_tables=bool(values["wants_relationship_tables"]),
            wants_workspace_file=bool(values.get("wants_workspace_file", False)),
            workspace_panels=panels,
            maximum_column_name_length=int(max_col) if isinstance(max_col, (int, float, str)) else 64,
            location_object=None if loc_obj is None else str(loc_obj),
            plate_type=None if p_type is None else str(p_type),
            plate_metadata=str(values.get("plate_metadata", PLATE_METADATA_TAG)),
            well_metadata=str(values.get("well_metadata", WELL_METADATA_TAG)),
            image_url_prepend=str(values.get("image_url_prepend", "")),
            group_fields=groups,
            classification_type=cls_type,
            phenotype_class_table=str(values.get("phenotype_class_table", "")),
            calculate_per_image_mean=bool(values.get("calculate_per_image_mean", False)),
            calculate_per_image_median=bool(values.get("calculate_per_image_median", False)),
            calculate_per_image_standard_deviation=bool(values.get("calculate_per_image_standard_deviation", False)),
            write_image_thumbnails=bool(values.get("write_image_thumbnails", False)),
            thumbnail_image_names=thumbs,
            auto_scale_thumbnail_intensities=bool(values.get("auto_scale_thumbnail_intensities", True)),
        )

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
            f"{name}.workspace": render_cpa_workspace(
                dialect,
                self.workspace_panels
            )
        }

    def exports_object(self, object_name: str) -> bool:
        """Return whether this export includes one declared object subject."""

        return self.selected_objects is None or object_name in self.selected_objects

    def for_settings_property_fields_for_table(self):
        """Handle settings presence for CPAPropertiesRenderer._property_fields_for_table."""
        return MeasurementSubject(MeasurementScope.OBJECT, self.location_object) if self.location_object is not None else None

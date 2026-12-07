from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, fields
from enum import Enum
from pathlib import Path
from typing import Any, ClassVar, Literal

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from openhcs.core.source.source_bindings import CompiledSourceBindingPlan
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.workspace_export import (
    CPAWorkspacePanel,
    CPAWorkspaceRenderer,
)


_MISSING_KEY = object()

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


class CPAPropertyName(str, Enum):
    """Canonical static keys in a CellProfiler Analyst properties export."""

    DATABASE_TYPE = "db_type"
    SQLITE_FILE = "db_sqlite_file"
    IMAGE_TABLE = "image_table"
    OBJECT_TABLE = "object_table"
    IMAGE_ID = "image_id"
    OBJECT_ID = "object_id"
    PLATE_ID = "plate_id"
    WELL_ID = "well_id"
    SERIES_ID = "series_id"
    GROUP_ID = "group_id"
    TIMEPOINT_ID = "timepoint_id"
    CELL_X_LOCATION = "cell_x_loc"
    CELL_Y_LOCATION = "cell_y_loc"
    CELL_Z_LOCATION = "cell_z_loc"
    IMAGE_PATH_COLUMNS = "image_path_cols"
    IMAGE_FILE_COLUMNS = "image_file_cols"
    IMAGE_NAMES = "image_names"
    IMAGE_CHANNEL_COLORS = "image_channel_colors"
    CHANNELS_PER_IMAGE = "channels_per_image"
    IMAGE_THUMBNAIL_COLUMNS = "image_thumbnail_cols"
    IMAGE_CHANNEL_BLEND_MODES = "image_channel_blend_modes"
    IMAGE_URL_PREPEND = "image_url_prepend"
    OBJECT_NAME = "object_name"
    PLATE_TYPE = "plate_type"
    CLASSIFIER_IGNORE_COLUMNS = "classifier_ignore_columns"
    IMAGE_TILE_SIZE = "image_tile_size"
    IMAGE_SIZE = "image_size"
    CLASSIFICATION_TYPE = "classification_type"
    TRAINING_SET = "training_set"
    AREA_SCORING_COLUMN = "area_scoring_column"
    CLASS_TABLE = "class_table"
    CHECK_TABLES = "check_tables"
    FORCE_BIOFORMATS = "force_bioformats"
    USE_LEGACY_FETCHER = "use_legacy_fetcher"
    PROCESS_3D = "process_3D"

    def normalized_value(self, value: str) -> str:
        if self is CPAPropertyName.SQLITE_FILE:
            return Path(value).name
        return ",".join(part.strip() for part in value.split(","))


PLATE_METADATA_TAG = "Plate"
"""CellProfiler's default metadata tag naming an image's plate."""


WELL_METADATA_TAG = "Well"
"""CellProfiler's default metadata tag naming an image's well."""


@dataclass(frozen=True)
class _CellProfilerDatabaseExportSettingsFromExportParametersRecord:
    add_table_prefix: object
    access_images_via_url: object
    wants_group_fields: object
    write_image_thumbnails: object
    table_prefix: object = _MISSING_KEY
    image_url_prepend: object = _MISSING_KEY
    group_fields: object = _MISSING_KEY
    thumbnail_image_names: object = _MISSING_KEY

    def require_table_prefix(self) -> object:
        if self.table_prefix is _MISSING_KEY:
            raise KeyError('table_prefix')
        return self.table_prefix

    def require_image_url_prepend(self) -> object:
        if self.image_url_prepend is _MISSING_KEY:
            raise KeyError('image_url_prepend')
        return self.image_url_prepend

    def require_group_fields(self) -> object:
        if self.group_fields is _MISSING_KEY:
            raise KeyError('group_fields')
        return self.group_fields

    def require_thumbnail_image_names(self) -> object:
        if self.thumbnail_image_names is _MISSING_KEY:
            raise KeyError('thumbnail_image_names')
        return self.thumbnail_image_names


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
        _decoded_parameters = _CellProfilerDatabaseExportSettingsFromExportParametersRecord(
            add_table_prefix=parameters['add_table_prefix'],
            access_images_via_url=parameters['access_images_via_url'],
            wants_group_fields=parameters['wants_group_fields'],
            write_image_thumbnails=parameters['write_image_thumbnails'],
            table_prefix=parameters.get('table_prefix', _MISSING_KEY),
            image_url_prepend=parameters.get('image_url_prepend', _MISSING_KEY),
            group_fields=parameters.get('group_fields', _MISSING_KEY),
            thumbnail_image_names=parameters.get('thumbnail_image_names', _MISSING_KEY),
        )
        values["table_prefix"] = (
            _decoded_parameters.require_table_prefix() if _decoded_parameters.add_table_prefix else ""
        )
        values["image_url_prepend"] = (
            _decoded_parameters.require_image_url_prepend()
            if _decoded_parameters.access_images_via_url
            else ""
        )
        values["group_fields"] = (
            _decoded_parameters.require_group_fields() if _decoded_parameters.wants_group_fields else ()
        )
        values["thumbnail_image_names"] = (
            _decoded_parameters.require_thumbnail_image_names()
            if _decoded_parameters.write_image_thumbnails
            else ()
        )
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
        if isinstance(self.maximum_column_name_length, bool) or not isinstance(
            self.maximum_column_name_length,
            int,
        ):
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


@dataclass(frozen=True, slots=True)
class CPAImageChannelSpec:
    """One CPA image channel backed by a monochrome OpenHCS image identity."""

    alias: str
    image_name: str
    channel_color: str
    channels_per_image: int = 1

    DEFAULT_CHANNEL_COLORS: ClassVar[tuple[str, ...]] = (
        "red",
        "green",
        "blue",
        "cyan",
        "magenta",
        "yellow",
        "gray",
    )

    def __post_init__(self) -> None:
        for field_name, value in (
            ("alias", self.alias),
            ("image_name", self.image_name),
            ("channel_color", self.channel_color),
        ):
            if not value:
                raise ValueError(f"CPAImageChannelSpec.{field_name} is required.")
        if self.channels_per_image <= 0:
            raise ValueError("CPAImageChannelSpec.channels_per_image must be positive.")

    @classmethod
    def defaults_for_artifacts(
        cls,
        image_specs: Sequence[ArtifactSpec],
        *,
        source_binding_plan: CompiledSourceBindingPlan,
    ) -> tuple[CPAImageChannelSpec, ...]:
        """Derive CellProfiler's default CPA channel declarations in source order."""

        if not isinstance(source_binding_plan, CompiledSourceBindingPlan):
            raise TypeError(
                "CPAImageChannelSpec.defaults_for_artifacts requires a "
                "CompiledSourceBindingPlan."
            )
        specs = tuple(image_specs)
        for spec in specs:
            if not isinstance(spec, ArtifactSpec):
                raise TypeError(
                    "CPAImageChannelSpec.defaults_for_artifacts requires "
                    f"ArtifactSpec values, got {type(spec).__name__}."
                )
            if spec.artifact_type is not ImageArtifactType:
                raise TypeError(
                    "CPAImageChannelSpec.defaults_for_artifacts requires image "
                    f"artifacts, got {spec.artifact_type.value}:{spec.name}."
                )
        specs_by_ref = {
            spec.ref().for_plan_type(ArtifactInputPlan): spec for spec in specs
        }
        if len(specs_by_ref) != len(specs):
            raise ValueError(
                "CPAImageChannelSpec.defaults_for_artifacts requires unique image "
                "artifact references."
            )
        source_refs = tuple(
            binding.input_spec().ref()
            for binding in source_binding_plan.binding_declarations
            if binding.input_spec().ref() in specs_by_ref
        )
        ordered_specs = tuple(specs_by_ref[ref] for ref in source_refs) + tuple(
            spec
            for spec in specs
            if spec.ref().for_plan_type(ArtifactInputPlan) not in source_refs
        )
        return tuple(
            cls(
                alias=spec.name,
                image_name=spec.name,
                channel_color=(
                    cls.DEFAULT_CHANNEL_COLORS[index]
                    if index < len(cls.DEFAULT_CHANNEL_COLORS)
                    else "none"
                ),
            )
            for index, spec in enumerate(ordered_specs)
        )

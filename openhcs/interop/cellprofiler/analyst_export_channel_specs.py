from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import ClassVar

from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.dataset_sources.source_binding_plans import CompiledSourceBindingPlan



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

    @classmethod
    def for_object_location_axis(cls, axis_name: str) -> CPAPropertyName:
        return cls(f"cell_{axis_name.lower()}_loc")

    def normalized_value(self, value: str) -> str:
        if self is CPAPropertyName.SQLITE_FILE:
            return Path(value).name
        return ",".join(part.strip() for part in value.split(","))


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

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.processing_contracts import FlexibleContract
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.payload_axes import PayloadAxes
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily, setting_values
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)


def _parse_tile_first_corner_setting(value: str) -> str:
    return coerce_cellprofiler_enum(PlaceFirst, value).value


def _parse_tile_direction_setting(value: str) -> str:
    return coerce_cellprofiler_enum(TileStyle, value).value


def _parse_tile_assembly_method(value: str) -> str:
    normalized = normalize_cellprofiler_setting_name(value)
    if normalized != "within_cycles":
        raise NotImplementedError(
            f"Tile assembly method is not supported by the converter: {value!r}"
        )
    return normalized


class TileModule(CellProfilerModule):
    module_name = "Tile"
    function_name = "tile"
    input_image_setting = SettingNameFamily("Select an input image")
    additional_image_setting = SettingNameFamily("Select an additional image to tile")
    output_image_setting = SettingNameFamily("Name the output image")
    assembly_method_setting = SettingNameFamily("Tile assembly method")
    rows_setting = SettingNameFamily("Final number of rows")
    columns_setting = SettingNameFamily("Final number of columns")
    first_corner_setting = SettingNameFamily("Image corner to begin tiling")
    direction_setting = SettingNameFamily("Direction to begin tiling")
    meander_setting = SettingNameFamily("Use meander mode?")
    auto_rows_setting = SettingNameFamily("Automatically calculate number of rows?")
    auto_columns_setting = SettingNameFamily(
        "Automatically calculate number of columns?"
    )
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    additional_image_binding = SettingToKeywordBinding.input(
        additional_image_setting,
        ImageArtifactType,
        repeated=True,
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    assembly_method_binding = SettingToKeywordBinding(
        assembly_method_setting,
        "tile_assembly_method",
        _parse_tile_assembly_method,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        additional_image_binding,
        output_image_binding,
        assembly_method_binding,
        SettingToKeywordBinding(rows_setting, "rows", parse_cellprofiler_int),
        SettingToKeywordBinding(columns_setting, "columns", parse_cellprofiler_int),
        SettingToKeywordBinding(
            first_corner_setting,
            "place_first",
            _parse_tile_first_corner_setting,
        ),
        SettingToKeywordBinding(
            direction_setting,
            "tile_style",
            _parse_tile_direction_setting,
        ),
        SettingToKeywordBinding(
            meander_setting,
            "meander",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            auto_rows_setting,
            "auto_rows",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            auto_columns_setting,
            "auto_columns",
            parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        """Preserve the primary tiled image's source-stack identity."""
        del module, invocation_key, step_context, binding, name, output_position
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if not image_inputs:
            raise ValueError("Tile requires a primary image input.")
        return (SourceStackLineageSourceRelation(source=image_inputs[0].ref()),)

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        additional_names = setting_values(module, cls.additional_image_setting)
        if not additional_names:
            return bound
        return bound.with_kwargs(
            {cls.additional_image_binding.require_parameter_name(): additional_names}
        )


class TileMethod(Enum):
    WITHIN_CYCLES = "within_cycles"
    ACROSS_CYCLES = "across_cycles"


class PlaceFirst(Enum):
    TOP_LEFT = "top_left"
    BOTTOM_LEFT = "bottom_left"
    TOP_RIGHT = "top_right"
    BOTTOM_RIGHT = "bottom_right"

    @property
    def row_from_bottom(self) -> bool:
        return self.value.startswith("bottom_")

    @property
    def column_from_right(self) -> bool:
        return self.value.endswith("_right")

    def orient_tile(
        self, tile_i: int, tile_j: int, rows: int, columns: int
    ) -> tuple[int, int]:
        """Reflect montage row/column coordinates for this starting corner."""
        if self.value.startswith("bottom_"):
            tile_i = rows - tile_i - 1
        if self.value.endswith("_right"):
            tile_j = columns - tile_j - 1
        return (tile_i, tile_j)


class TileStyle(Enum):
    ROW = "row"
    COLUMN = "column"

    def tile_coordinates(
        self, image_index: int, rows: int, columns: int, *, meander: bool
    ) -> tuple[int, int]:
        """Compute row/column montage coordinates before corner reflection."""
        if self is TileStyle.ROW:
            tile_i = int(image_index / columns)
            tile_j = image_index % columns
            if meander and tile_i % 2 == 1:
                tile_j = columns - tile_j - 1
            return (tile_i, tile_j)
        tile_i = image_index % rows
        tile_j = int(image_index / rows)
        if meander and tile_j % 2 == 1:
            tile_i = rows - tile_i - 1
        return (tile_i, tile_j)


@dataclass(frozen=True, kw_only=True)
class RowsColumnsMixin:
    """Shared rows, columns, tile_style declarations."""

    __slots__ = ()

    rows: int
    columns: int
    tile_style: TileStyle
    place_first: PlaceFirst
    meander: bool


@dataclass(frozen=True, slots=True, kw_only=True)
class TileSettings(RowsColumnsMixin):
    auto_rows: bool
    auto_columns: bool

    def geometry(self, image_count: int) -> TileGeometry:
        grid_rows, grid_columns = tile_grid_dimensions(
            image_count, self.rows, self.columns, self.auto_rows, self.auto_columns
        )
        return TileGeometry(
            rows=grid_rows,
            columns=grid_columns,
            tile_style=self.tile_style,
            place_first=self.place_first,
            meander=self.meander,
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class TileGeometry(RowsColumnsMixin):
    @property
    def tile_count(self) -> int:
        return self.rows * self.columns

    def coordinates(self, image_index: int) -> tuple[int, int]:
        """Return row/column coordinates for one tile index."""
        tile_i, tile_j = self.tile_style.tile_coordinates(
            image_index, self.rows, self.columns, meander=self.meander
        )
        return self.place_first.orient_tile(tile_i, tile_j, self.rows, self.columns)


def tile_grid_dimensions(
    image_count: int, rows: int, columns: int, auto_rows: bool, auto_columns: bool
) -> tuple[int, int]:
    """Calculate CellProfiler Tile grid dimensions from auto/manual settings."""
    if auto_rows:
        if auto_columns:
            row_count = int(np.sqrt(image_count))
            column_count = int((image_count + row_count - 1) / row_count)
            return (row_count, column_count)
        column_count = columns
        row_count = int((image_count + column_count - 1) / column_count)
        return (row_count, column_count)
    if auto_columns:
        row_count = rows
        column_count = int((image_count + row_count - 1) / row_count)
        return (row_count, column_count)
    return (rows, columns)


def put_tile(
    pixels: np.ndarray,
    output_pixels: np.ndarray,
    image_index: int,
    geometry: TileGeometry,
) -> None:
    """Place one image plane into a CellProfiler Tile output montage."""
    tile_height = int(output_pixels.shape[0] / geometry.rows)
    tile_width = int(output_pixels.shape[1] / geometry.columns)
    tile_i, tile_j = geometry.coordinates(image_index)
    tile_i *= tile_height
    tile_j *= tile_width
    img_height = min(tile_height, pixels.shape[0])
    img_width = min(tile_width, pixels.shape[1])
    output_pixels[tile_i : tile_i + img_height, tile_j : tile_j + img_width] = pixels[
        :img_height, :img_width
    ]


def tile_output_shape(
    image: np.ndarray, output_height: int, output_width: int
) -> tuple[int, ...]:
    """Return CellProfiler Tile output shape for grayscale or color stacks."""
    if image.ndim == 4:
        return (output_height, output_width, image.shape[3])
    return (output_height, output_width)


@numpy(contract=FlexibleContract)
def tile(
    image: ImagePayload,
    rows: int = 8,
    columns: int = 12,
    place_first: PlaceFirst = PlaceFirst.TOP_LEFT,
    tile_style: TileStyle = TileStyle.ROW,
    meander: bool = False,
    auto_rows: bool = False,
    auto_columns: bool = False,
) -> RuntimeArrayData:
    """Tile multiple images together to form a CellProfiler montage image."""
    image_data = image.data
    if image_data.ndim not in {3, 4}:
        raise ValueError(
            "Tile expects an image stack shaped (N, H, W) or (N, H, W, C), "
            f"got {image_data.shape!r}."
        )
    num_images = image_data.shape[0]
    if num_images == 0:
        raise ValueError("No images provided for tiling")
    geometry = TileSettings(
        rows=rows,
        columns=columns,
        place_first=place_first,
        tile_style=tile_style,
        meander=meander,
        auto_rows=auto_rows,
        auto_columns=auto_columns,
    ).geometry(num_images)
    if geometry.tile_count < num_images:
        raise ValueError(
            f"Grid size ({geometry.rows}x{geometry.columns}={geometry.tile_count}) is too small for {num_images} images"
        )
    tile_height = image_data.shape[1]
    tile_width = image_data.shape[2]
    output_height = tile_height * geometry.rows
    output_width = tile_width * geometry.columns
    output_pixels = np.zeros(
        tile_output_shape(image_data, output_height, output_width),
        dtype=image_data.dtype,
    )
    for image_index in range(num_images):
        put_tile(image_data[image_index], output_pixels, image_index, geometry)
    metadata = image.metadata.plane_axis.collapse_leading_axis_on(image.metadata)
    return (
        metadata.replace_fields(
            axes=PayloadAxes.colour_samples(-1 if image_data.ndim == 4 else None)
        )
        .with_spatial_resize((output_height, output_width))
        .payload_with(output_pixels, None)
    )

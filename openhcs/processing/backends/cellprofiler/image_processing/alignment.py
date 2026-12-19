"""Alignment backends for CellProfiler-compatible processing."""

from __future__ import annotations
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import Annotated, ClassVar
import numpy as np
from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.array_artifacts.payload_relations import ImageMeasurementSubjectRelation
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.axes.axis_declarations import ColourAxis, TileAxis
from arraypipe.memory.decorators import attach_processing_prepare
from arraypipe.array_callable.processing_contracts import Pure3DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.callable.function_contracts import required_axis_roles
from arraypipe.array_artifacts.payload_kinds import SourcePlaneIdentitySequenceAlignment
from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
    PayloadOnlyMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_name_matches,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)

from arraypipe.payload.runtime_image_values import (
    MaskedImagePayload,
)
from metaclass_registry import AutoRegisterMeta
from scipy.fftpack import fft2, ifft2
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from typing import NamedTuple
from arraypipe.payload.numba_runtime import njit

class MutualInformationOffsetWorkspace(NamedTuple):
    """Numba-compatible workspace shared by mutual-information offset scorers."""

    reference_pixels: np.ndarray
    moving_pixels: np.ndarray
    row_offset: int
    column_offset: int
    ref_hist: np.ndarray
    moving_hist: np.ndarray
    joint_hist: np.ndarray
    used_ref_bins: np.ndarray
    used_moving_bins: np.ndarray
    used_joint_bins: np.ndarray

@njit(cache=True)
def mutual_information_offset_unmasked_numba(
    reference_pixels: np.ndarray,
    moving_pixels: np.ndarray,
) -> tuple[int, int]:
    (
        reference_global_min,
        reference_global_max,
        moving_global_min,
        moving_global_max,
    ) = _global_min_max_pair_numba(reference_pixels, moving_pixels)
    reference_bins = _global_uint8_bins_numba(
        reference_pixels,
        reference_global_min,
        reference_global_max,
    )
    moving_bins = _global_uint8_bins_numba(
        moving_pixels,
        moving_global_min,
        moving_global_max,
    )
    ref_hist = np.zeros(256, dtype=np.int64)
    moving_hist = np.zeros(256, dtype=np.int64)
    joint_hist = np.zeros(65536, dtype=np.int64)
    used_ref_bins = np.empty(256, dtype=np.int64)
    used_moving_bins = np.empty(256, dtype=np.int64)
    used_joint_bins = np.empty(65536, dtype=np.int64)
    best = _mutual_information_for_offset_unmasked_numba(
        MutualInformationOffsetWorkspace(
            reference_pixels,
            moving_pixels,
            0,
            0,
            ref_hist,
            moving_hist,
            joint_hist,
            used_ref_bins,
            used_moving_bins,
            used_joint_bins,
        ),
        reference_bins,
        moving_bins,
        reference_global_min,
        reference_global_max,
        moving_global_min,
        moving_global_max,
    )
    row_offset = 0
    column_offset = 0
    while True:
        previous_row_offset = row_offset
        previous_column_offset = column_offset
        for candidate_row in range(previous_row_offset - 1, previous_row_offset + 2):
            for candidate_column in range(
                previous_column_offset - 1,
                previous_column_offset + 2,
            ):
                if candidate_row == 0 and candidate_column == 0:
                    continue
                information = _mutual_information_for_offset_unmasked_numba(
                    MutualInformationOffsetWorkspace(
                        reference_pixels,
                        moving_pixels,
                        candidate_row,
                        candidate_column,
                        ref_hist,
                        moving_hist,
                        joint_hist,
                        used_ref_bins,
                        used_moving_bins,
                        used_joint_bins,
                    ),
                    reference_bins,
                    moving_bins,
                    reference_global_min,
                    reference_global_max,
                    moving_global_min,
                    moving_global_max,
                )
                if information > best:
                    best = information
                    row_offset = candidate_row
                    column_offset = candidate_column
        if (
            row_offset == previous_row_offset
            and column_offset == previous_column_offset
        ):
            return int(column_offset), int(row_offset)

@njit(cache=True)
def _mutual_information_overlap_bounds_numba(
    rows: int, cols: int, row_offset: int, column_offset: int
) -> tuple[int, int, int, int, int, int]:
    if row_offset < 0:
        moving_row_start, reference_row_start, height = -row_offset, 0, rows + row_offset
    else:
        moving_row_start, reference_row_start, height = 0, row_offset, rows - row_offset
    if column_offset < 0:
        moving_col_start, reference_col_start, width = -column_offset, 0, cols + column_offset
    else:
        moving_col_start, reference_col_start, width = 0, column_offset, cols - column_offset
    return reference_row_start, reference_col_start, moving_row_start, moving_col_start, height, width

@njit(cache=True)
def _quantize_byte_bin_numba(value: float, minimum: float, span: float) -> int:
    if span <= 0.0:
        return 0
    bin_value = int((value - minimum) * 255.0 / span)
    if bin_value < 0:
        return 0
    if bin_value > 255:
        return 255
    return bin_value

@njit(cache=True)
def _record_histogram_pair_numba(
    ref_bin: int,
    moving_bin: int,
    ref_hist: np.ndarray,
    moving_hist: np.ndarray,
    joint_hist: np.ndarray,
    used_ref_bins: np.ndarray,
    used_moving_bins: np.ndarray,
    used_joint_bins: np.ndarray,
    used_ref_count: int,
    used_moving_count: int,
    used_joint_count: int,
) -> tuple[int, int, int]:
    if ref_hist[ref_bin] == 0:
        used_ref_bins[used_ref_count] = ref_bin
        used_ref_count += 1
    ref_hist[ref_bin] += 1
    if moving_hist[moving_bin] == 0:
        used_moving_bins[used_moving_count] = moving_bin
        used_moving_count += 1
    moving_hist[moving_bin] += 1
    joint_bin = ref_bin * 256 + moving_bin
    if joint_hist[joint_bin] == 0:
        used_joint_bins[used_joint_count] = joint_bin
        used_joint_count += 1
    joint_hist[joint_bin] += 1
    return used_ref_count, used_moving_count, used_joint_count

@njit(cache=True)
def _finish_mutual_information_histograms_numba(
    ref_hist: np.ndarray,
    moving_hist: np.ndarray,
    joint_hist: np.ndarray,
    used_ref_bins: np.ndarray,
    used_moving_bins: np.ndarray,
    used_joint_bins: np.ndarray,
    used_ref_count: int,
    used_moving_count: int,
    used_joint_count: int,
    count: int,
) -> float:
    information = (
        _used_histogram_entropy_numba(ref_hist, used_ref_bins, used_ref_count, count)
        + _used_histogram_entropy_numba(moving_hist, used_moving_bins, used_moving_count, count)
        - _used_histogram_entropy_numba(joint_hist, used_joint_bins, used_joint_count, count)
    )
    _clear_used_histogram_bins_numba(ref_hist, used_ref_bins, used_ref_count)
    _clear_used_histogram_bins_numba(moving_hist, used_moving_bins, used_moving_count)
    _clear_used_histogram_bins_numba(joint_hist, used_joint_bins, used_joint_count)
    return information

@njit(cache=True)
def _mutual_information_for_offset_unmasked_numba(
    workspace: MutualInformationOffsetWorkspace,
    reference_bins: np.ndarray,
    moving_bins: np.ndarray,
    reference_global_min: float,
    reference_global_max: float,
    moving_global_min: float,
    moving_global_max: float,
) -> float:
    (
        reference_row_start,
        reference_col_start,
        moving_row_start,
        moving_col_start,
        height,
        width,
    ) = _mutual_information_overlap_bounds_numba(
        workspace.reference_pixels.shape[0],
        workspace.reference_pixels.shape[1],
        workspace.row_offset,
        workspace.column_offset,
    )
    if height <= 0 or width <= 0:
        return 0.0

    count = height * width
    ref_min = workspace.reference_pixels[reference_row_start, reference_col_start]
    ref_max = ref_min
    moving_min = workspace.moving_pixels[moving_row_start, moving_col_start]
    moving_max = moving_min
    for y in range(height):
        ref_y = reference_row_start + y
        mov_y = moving_row_start + y
        for x in range(width):
            ref_value = workspace.reference_pixels[ref_y, reference_col_start + x]
            moving_value = workspace.moving_pixels[mov_y, moving_col_start + x]
            if ref_value < ref_min:
                ref_min = ref_value
            if ref_value > ref_max:
                ref_max = ref_value
            if moving_value < moving_min:
                moving_min = moving_value
            if moving_value > moving_max:
                moving_max = moving_value

    used_ref_count = 0
    used_moving_count = 0
    used_joint_count = 0
    ref_span = ref_max - ref_min
    moving_span = moving_max - moving_min
    if (
        ref_min == reference_global_min
        and ref_max == reference_global_max
        and moving_min == moving_global_min
        and moving_max == moving_global_max
    ):
        return _mutual_information_for_offset_prebinned_unmasked_numba(
            reference_bins,
            moving_bins,
            reference_row_start,
            reference_col_start,
            moving_row_start,
            moving_col_start,
            height,
            width,
            workspace.ref_hist,
            workspace.moving_hist,
            workspace.joint_hist,
            workspace.used_ref_bins,
            workspace.used_moving_bins,
            workspace.used_joint_bins,
        )
    for y in range(height):
        ref_y = reference_row_start + y
        mov_y = moving_row_start + y
        for x in range(width):
            ref_bin = _quantize_byte_bin_numba(
                workspace.reference_pixels[ref_y, reference_col_start + x], ref_min, ref_span
            )
            moving_bin = _quantize_byte_bin_numba(
                workspace.moving_pixels[mov_y, moving_col_start + x], moving_min, moving_span
            )
            used_ref_count, used_moving_count, used_joint_count = _record_histogram_pair_numba(
                ref_bin,
                moving_bin,
                workspace.ref_hist,
                workspace.moving_hist,
                workspace.joint_hist,
                workspace.used_ref_bins,
                workspace.used_moving_bins,
                workspace.used_joint_bins,
                used_ref_count,
                used_moving_count,
                used_joint_count,
            )

    return _finish_mutual_information_histograms_numba(
        workspace.ref_hist,
        workspace.moving_hist,
        workspace.joint_hist,
        workspace.used_ref_bins,
        workspace.used_moving_bins,
        workspace.used_joint_bins,
        used_ref_count,
        used_moving_count,
        used_joint_count,
        count,
    )

@njit(cache=True)
def _mutual_information_for_offset_prebinned_unmasked_numba(
    reference_bins: np.ndarray,
    moving_bins: np.ndarray,
    reference_row_start: int,
    reference_col_start: int,
    moving_row_start: int,
    moving_col_start: int,
    height: int,
    width: int,
    ref_hist: np.ndarray,
    moving_hist: np.ndarray,
    joint_hist: np.ndarray,
    used_ref_bins: np.ndarray,
    used_moving_bins: np.ndarray,
    used_joint_bins: np.ndarray,
) -> float:
    count = height * width
    used_ref_count = 0
    used_moving_count = 0
    used_joint_count = 0
    for y in range(height):
        ref_y = reference_row_start + y
        mov_y = moving_row_start + y
        for x in range(width):
            used_ref_count, used_moving_count, used_joint_count = _record_histogram_pair_numba(
                int(reference_bins[ref_y, reference_col_start + x]),
                int(moving_bins[mov_y, moving_col_start + x]),
                ref_hist,
                moving_hist,
                joint_hist,
                used_ref_bins,
                used_moving_bins,
                used_joint_bins,
                used_ref_count,
                used_moving_count,
                used_joint_count,
            )

    return _finish_mutual_information_histograms_numba(
        ref_hist,
        moving_hist,
        joint_hist,
        used_ref_bins,
        used_moving_bins,
        used_joint_bins,
        used_ref_count,
        used_moving_count,
        used_joint_count,
        count,
    )

@njit(cache=True)
def _global_min_max_pair_numba(
    reference_pixels: np.ndarray,
    moving_pixels: np.ndarray,
) -> tuple[float, float, float, float]:
    rows, cols = reference_pixels.shape
    reference_min = reference_pixels[0, 0]
    reference_max = reference_min
    moving_min = moving_pixels[0, 0]
    moving_max = moving_min
    for y in range(rows):
        for x in range(cols):
            reference_value = reference_pixels[y, x]
            moving_value = moving_pixels[y, x]
            if reference_value < reference_min:
                reference_min = reference_value
            if reference_value > reference_max:
                reference_max = reference_value
            if moving_value < moving_min:
                moving_min = moving_value
            if moving_value > moving_max:
                moving_max = moving_value
    return reference_min, reference_max, moving_min, moving_max

@njit(cache=True)
def _global_uint8_bins_numba(
    pixels: np.ndarray,
    pixel_min: float,
    pixel_max: float,
) -> np.ndarray:
    rows, cols = pixels.shape
    bins = np.empty((rows, cols), dtype=np.uint8)
    span = pixel_max - pixel_min
    for y in range(rows):
        for x in range(cols):
            bins[y, x] = _quantize_byte_bin_numba(pixels[y, x], pixel_min, span)
    return bins

@njit(cache=True)
def mutual_information_offset_numba(
    reference_pixels: np.ndarray,
    moving_pixels: np.ndarray,
    reference_mask: np.ndarray,
    moving_mask: np.ndarray,
) -> tuple[int, int]:
    ref_hist = np.zeros(256, dtype=np.int64)
    moving_hist = np.zeros(256, dtype=np.int64)
    joint_hist = np.zeros(65536, dtype=np.int64)
    used_ref_bins = np.empty(256, dtype=np.int64)
    used_moving_bins = np.empty(256, dtype=np.int64)
    used_joint_bins = np.empty(65536, dtype=np.int64)
    best = _mutual_information_for_offset_numba(
        MutualInformationOffsetWorkspace(
            reference_pixels,
            moving_pixels,
            0,
            0,
            ref_hist,
            moving_hist,
            joint_hist,
            used_ref_bins,
            used_moving_bins,
            used_joint_bins,
        ),
        reference_mask,
        moving_mask,
    )
    row_offset = 0
    column_offset = 0
    while True:
        previous_row_offset = row_offset
        previous_column_offset = column_offset
        for candidate_row in range(previous_row_offset - 1, previous_row_offset + 2):
            for candidate_column in range(
                previous_column_offset - 1,
                previous_column_offset + 2,
            ):
                if candidate_row == 0 and candidate_column == 0:
                    continue
                information = _mutual_information_for_offset_numba(
                    MutualInformationOffsetWorkspace(
                        reference_pixels,
                        moving_pixels,
                        candidate_row,
                        candidate_column,
                        ref_hist,
                        moving_hist,
                        joint_hist,
                        used_ref_bins,
                        used_moving_bins,
                        used_joint_bins,
                    ),
                    reference_mask,
                    moving_mask,
                )
                if information > best:
                    best = information
                    row_offset = candidate_row
                    column_offset = candidate_column
        if (
            row_offset == previous_row_offset
            and column_offset == previous_column_offset
        ):
            return int(column_offset), int(row_offset)

@njit(cache=True)
def _mutual_information_for_offset_numba(
    workspace: MutualInformationOffsetWorkspace,
    reference_mask: np.ndarray,
    moving_mask: np.ndarray,
) -> float:
    (
        reference_row_start,
        reference_col_start,
        moving_row_start,
        moving_col_start,
        height,
        width,
    ) = _mutual_information_overlap_bounds_numba(
        workspace.reference_pixels.shape[0],
        workspace.reference_pixels.shape[1],
        workspace.row_offset,
        workspace.column_offset,
    )
    if height <= 0 or width <= 0:
        return 0.0

    count = 0
    ref_min = 0.0
    ref_max = 0.0
    moving_min = 0.0
    moving_max = 0.0
    first = True
    for y in range(height):
        ref_y = reference_row_start + y
        mov_y = moving_row_start + y
        for x in range(width):
            ref_x = reference_col_start + x
            mov_x = moving_col_start + x
            if reference_mask[ref_y, ref_x] and moving_mask[mov_y, mov_x]:
                ref_value = workspace.reference_pixels[ref_y, ref_x]
                moving_value = workspace.moving_pixels[mov_y, mov_x]
                if first:
                    ref_min = ref_value
                    ref_max = ref_value
                    moving_min = moving_value
                    moving_max = moving_value
                    first = False
                else:
                    if ref_value < ref_min:
                        ref_min = ref_value
                    if ref_value > ref_max:
                        ref_max = ref_value
                    if moving_value < moving_min:
                        moving_min = moving_value
                    if moving_value > moving_max:
                        moving_max = moving_value
                count += 1
    if count <= 0:
        return 0.0

    used_ref_count = 0
    used_moving_count = 0
    used_joint_count = 0
    ref_span = ref_max - ref_min
    moving_span = moving_max - moving_min
    for y in range(height):
        ref_y = reference_row_start + y
        mov_y = moving_row_start + y
        for x in range(width):
            ref_x = reference_col_start + x
            mov_x = moving_col_start + x
            if reference_mask[ref_y, ref_x] and moving_mask[mov_y, mov_x]:
                ref_bin = _quantize_byte_bin_numba(
                    workspace.reference_pixels[ref_y, ref_x], ref_min, ref_span
                )
                moving_bin = _quantize_byte_bin_numba(
                    workspace.moving_pixels[mov_y, mov_x], moving_min, moving_span
                )
                used_ref_count, used_moving_count, used_joint_count = _record_histogram_pair_numba(
                    ref_bin,
                    moving_bin,
                    workspace.ref_hist,
                    workspace.moving_hist,
                    workspace.joint_hist,
                    workspace.used_ref_bins,
                    workspace.used_moving_bins,
                    workspace.used_joint_bins,
                    used_ref_count,
                    used_moving_count,
                    used_joint_count,
                )

    return _finish_mutual_information_histograms_numba(
        workspace.ref_hist,
        workspace.moving_hist,
        workspace.joint_hist,
        workspace.used_ref_bins,
        workspace.used_moving_bins,
        workspace.used_joint_bins,
        used_ref_count,
        used_moving_count,
        used_joint_count,
        count,
    )

@njit(cache=True)
def _used_histogram_entropy_numba(
    histogram: np.ndarray,
    used_bins: np.ndarray,
    used_count: int,
    count: int,
) -> float:
    if count <= 0:
        return 0.0
    weighted = 0.0
    for index in range(used_count):
        value = histogram[used_bins[index]]
        if value > 0:
            weighted += value * np.log2(value)
    return float(np.log2(count) - weighted / count)

@njit(cache=True)
def _clear_used_histogram_bins_numba(
    histogram: np.ndarray,
    used_bins: np.ndarray,
    used_count: int,
) -> None:
    for index in range(used_count):
        histogram[used_bins[index]] = 0

class AlignmentBackendStrategy(
    NumbaNumpyDefaultBackend,
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Numba-accelerated NumPy alignment operations keyed by memory type/provider."""

    def prepare_backend(self) -> None:
        pixels = np.arange(16, dtype=np.float64).reshape((4, 4))
        mask = np.ones(pixels.shape, dtype=np.bool_)
        self.mutual_information_offset(pixels, pixels, mask, mask)
        partial_mask = mask.copy()
        partial_mask[0, 0] = False
        self.mutual_information_offset(pixels, pixels, partial_mask, mask)

    def mutual_information_offset(
        self,
        reference_pixels: np.ndarray,
        moving_pixels: np.ndarray,
        reference_mask: np.ndarray,
        moving_mask: np.ndarray,
    ) -> tuple[int, int]:
        """Return column/row offset maximizing mutual information."""
        max_shape = np.maximum(reference_pixels.shape, moving_pixels.shape)
        reshaped_reference_pixels = _reshape_image(reference_pixels, max_shape)
        reshaped_moving_pixels = _reshape_image(moving_pixels, max_shape)
        reshaped_reference_mask = _reshape_image(reference_mask, max_shape)
        reshaped_moving_mask = _reshape_image(moving_mask, max_shape)
        if bool(np.all(reshaped_reference_mask)) and bool(np.all(reshaped_moving_mask)):
            return mutual_information_offset_unmasked_numba(
                np.asarray(reshaped_reference_pixels, dtype=np.float64),
                np.asarray(reshaped_moving_pixels, dtype=np.float64),
            )
        return mutual_information_offset_numba(
            np.asarray(reshaped_reference_pixels, dtype=np.float64),
            np.asarray(reshaped_moving_pixels, dtype=np.float64),
            np.asarray(reshaped_reference_mask, dtype=np.bool_),
            np.asarray(reshaped_moving_mask, dtype=np.bool_),
        )

def align_output_payload(
    *,
    image: np.ndarray,
    mask: np.ndarray,
    metadata: ImagePayloadMetadata,
    offset: tuple[int, int],
    shape: tuple[int, int],
) -> np.ndarray | MaskedImagePayload:
    """Apply one Align output geometry to an image and 2-D mask."""
    image_array = np.asarray(image)
    output_shape = tuple(shape) + tuple(image_array.shape[2:])
    output = np.zeros(output_shape, dtype=image_array.dtype)
    source_view, output_view = offset_slice(image_array, output, *offset)
    output_view[...] = source_view
    source_mask = np.asarray(mask, dtype=bool)
    output_mask = np.zeros(tuple(shape), dtype=bool)
    source_mask_view, output_mask_view = offset_slice(source_mask, output_mask, *offset)
    output_mask_view[...] = source_mask_view
    return metadata.payload_with(output, None if np.all(output_mask) else output_mask)

def cross_correlation_offset(
    reference_pixels: np.ndarray, moving_pixels: np.ndarray
) -> tuple[int, int]:
    shape = np.maximum(reference_pixels.shape, moving_pixels.shape)
    fft_shape = shape * 2
    row_grid, column_grid = np.mgrid[-shape[0] : shape[0], -shape[1] : shape[1]]
    overlap_count = np.abs(row_grid * column_grid).astype(float)
    overlap_count[overlap_count < 1] = 1
    reference_pixels = reference_pixels - np.mean(reference_pixels)
    moving_pixels = moving_pixels - np.mean(moving_pixels)
    reference_fft = fft2(reference_pixels, fft_shape.tolist())
    moving_fft = fft2(moving_pixels, fft_shape.tolist())
    correlation = ifft2(reference_fft * moving_fft.conj()).real
    ref_rows, ref_columns = reference_pixels.shape
    ref_sum = np.zeros(fft_shape)
    ref_sum[:ref_rows, :ref_columns] = cumsum_quadrant(
        reference_pixels, row_forwards=False, column_forwards=False
    )
    ref_sum[:ref_rows, -ref_columns:] = cumsum_quadrant(
        reference_pixels, row_forwards=False, column_forwards=True
    )
    ref_sum[-ref_rows:, :ref_columns] = cumsum_quadrant(
        reference_pixels, row_forwards=True, column_forwards=False
    )
    ref_sum[-ref_rows:, -ref_columns:] = cumsum_quadrant(
        reference_pixels, row_forwards=True, column_forwards=True
    )
    ref_mean = ref_sum / overlap_count
    moving_rows, moving_columns = moving_pixels.shape
    moving_sum = np.zeros(fft_shape)
    moving_sum[:moving_rows, :moving_columns] = cumsum_quadrant(
        moving_pixels, row_forwards=False, column_forwards=False
    )
    moving_sum[:moving_rows, -moving_columns:] = cumsum_quadrant(
        moving_pixels, row_forwards=False, column_forwards=True
    )
    moving_sum[-moving_rows:, :moving_columns] = cumsum_quadrant(
        moving_pixels, row_forwards=True, column_forwards=False
    )
    moving_sum[-moving_rows:, -moving_columns:] = cumsum_quadrant(
        moving_pixels, row_forwards=True, column_forwards=True
    )
    moving_mean = np.fliplr(np.flipud(moving_sum)) / overlap_count
    ref_sd = np.sum(reference_pixels**2) - ref_mean**2 * np.prod(shape)
    moving_sd = np.sum(moving_pixels**2) - moving_mean**2 * np.prod(shape)
    sd = np.sqrt(np.maximum(ref_sd * moving_sd, 0))
    normalized = np.divide(
        correlation, sd, out=np.zeros_like(correlation), where=sd != 0
    )
    normalized[(overlap_count < np.prod(shape) / 2) & (sd < np.mean(sd) / 100)] = 0
    row_offset, column_offset = np.unravel_index(np.argmax(normalized), fft_shape)
    if row_offset > reference_pixels.shape[0]:
        row_offset -= int(fft_shape[0])
    if column_offset > reference_pixels.shape[1]:
        column_offset -= int(fft_shape[1])
    return (int(column_offset), int(row_offset))

def cumsum_quadrant(
    values: np.ndarray, *, row_forwards: bool, column_forwards: bool
) -> np.ndarray:
    if row_forwards:
        values = values.cumsum(0)
    else:
        values = np.flipud(np.flipud(values).cumsum(0))
    if column_forwards:
        return values.cumsum(1)
    return np.fliplr(np.fliplr(values).cumsum(1))

def offset_slice(
    source: np.ndarray, target: np.ndarray, row_offset: int, column_offset: int
) -> tuple[np.ndarray, np.ndarray]:
    if row_offset < 0:
        height = min(source.shape[0] + row_offset, target.shape[0])
        source_row_start = -row_offset
        target_row_start = 0
    else:
        height = min(source.shape[0], target.shape[0] - row_offset)
        source_row_start = 0
        target_row_start = row_offset
    if column_offset < 0:
        width = min(source.shape[1] + column_offset, target.shape[1])
        source_column_start = -column_offset
        target_column_start = 0
    else:
        width = min(source.shape[1], target.shape[1] - column_offset)
        source_column_start = 0
        target_column_start = column_offset
    if height <= 0 or width <= 0:
        empty = (slice(0, 0), slice(0, 0))
        return (source[empty], target[empty])
    source_slices = (
        slice(source_row_start, source_row_start + height),
        slice(source_column_start, source_column_start + width),
        *(slice(None),) * max(0, source.ndim - 2),
    )
    target_slices = (
        slice(target_row_start, target_row_start + height),
        slice(target_column_start, target_column_start + width),
        *(slice(None),) * max(0, target.ndim - 2),
    )
    return (source[source_slices], target[target_slices])

def _reshape_image(source: np.ndarray, new_shape: tuple[int, int]) -> np.ndarray:
    if tuple(source.shape) == tuple(new_shape):
        return source
    result = np.zeros(new_shape, source.dtype)
    result[: source.shape[0], : source.shape[1]] = source
    return result



AlignImageGeometry = tuple[tuple[int, int], tuple[int, int]]
AlignGeometryPair = tuple[AlignImageGeometry, AlignImageGeometry]


def _align_keep_size(
    offsets: AlignImageGeometry,
    shapes: AlignImageGeometry,
) -> AlignGeometryPair:
    return (offsets, shapes)


def _shift_and_bound_alignment_geometry(
    offsets: AlignImageGeometry,
    shapes: AlignImageGeometry,
    *,
    offset_reducer: Callable[..., np.ndarray],
    shape_reducer: Callable[..., np.ndarray],
) -> AlignGeometryPair:
    offsets_array = np.asarray(offsets, dtype=int)
    shapes_array = np.asarray(shapes, dtype=int)
    offsets_array = offsets_array - offset_reducer(offsets_array, axis=0)[np.newaxis, :]
    shapes_array = shapes_array + offsets_array
    output_shape = shape_reducer(shapes_array, axis=0)
    output_shapes = np.tile(output_shape, (len(shapes), 1))
    return (
        (
            (int(offsets_array[0, 0]), int(offsets_array[0, 1])),
            (int(offsets_array[1, 0]), int(offsets_array[1, 1])),
        ),
        (
            (int(output_shapes[0, 0]), int(output_shapes[0, 1])),
            (int(output_shapes[1, 0]), int(output_shapes[1, 1])),
        ),
    )


def _align_pad_images(
    offsets: AlignImageGeometry,
    shapes: AlignImageGeometry,
) -> AlignGeometryPair:
    return _shift_and_bound_alignment_geometry(
        offsets,
        shapes,
        offset_reducer=np.min,
        shape_reducer=np.max,
    )


def _align_crop_to_overlap(
    offsets: AlignImageGeometry,
    shapes: AlignImageGeometry,
) -> AlignGeometryPair:
    return _shift_and_bound_alignment_geometry(
        offsets,
        shapes,
        offset_reducer=np.max,
        shape_reducer=np.min,
    )


class _AlignShiftFieldRole(str, Enum):
    """Routing roles carried by the Align producer row schema."""

    IMAGE_OUTPUT_INDEX = "image_output_index"




class AlignModule(
    FieldDerivedMeasurementFeatureModule,
    NoObjectNameMeasurementRecordMixin,
    PayloadOnlyMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    measurement_feature_family = "Align"
    measurement_feature_token_aliases = (("shift", "shift"),)
    module_name = "Align"
    function_name = "align"
    group_by_role = TileAxis

    class Method(Enum):
        """Image-registration metric supported by CellProfiler Align."""

        MUTUAL_INFORMATION = "Mutual Information"
        NORMALIZED_CROSS_CORRELATION = "Normalized Cross Correlation"

    method_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the alignment method"
    )
    crop_mode_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Crop mode",
        aliases=("Crop output images to retain just the aligned regions?",),
    )
    first_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the first input image"
    )
    first_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the first output image"
    )
    second_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the second input image"
    )
    second_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the second output image"
    )
    additional_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the additional image"
    )
    additional_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the output image"
    )
    additional_mode_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select how the alignment is to be applied"
    )
    fixed_image_input_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding.input(first_input_setting, ImageArtifactType),
        SettingToKeywordBinding.input(second_input_setting, ImageArtifactType),
    )
    fixed_image_output_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding.output(first_output_setting, ImageArtifactType),
        SettingToKeywordBinding.output(second_output_setting, ImageArtifactType),
    )

    class AdditionalMode(CellProfilerLiteralEnumMixin, str, Enum):
        SIMILARLY = "Similarly"

    class CropMode(CellProfilerLiteralEnumMixin, str, Enum):
        _apply_fn: Callable[[AlignImageGeometry, AlignImageGeometry], AlignGeometryPair]

        def __new__(
            cls,
            value: str,
            apply_fn: Callable[[AlignImageGeometry, AlignImageGeometry], AlignGeometryPair],
        ) -> AlignModule.CropMode:
            member = str.__new__(cls, value)
            member._value_ = value
            member._apply_fn = apply_fn
            return member

        KEEP_SIZE = ("Keep size", _align_keep_size)
        CROP_TO_ALIGNED_REGION = ("Crop to aligned region", _align_crop_to_overlap)
        PAD_IMAGES = ("Pad images", _align_pad_images)

        def apply(
            self,
            offsets: AlignImageGeometry,
            shapes: AlignImageGeometry,
        ) -> AlignGeometryPair:
            """Return first/second image outputs for this crop mode."""
            return self._apply_fn(offsets, shapes)

        @classmethod
        def _literal_aliases(
            cls,
        ) -> dict[str, AlignModule.CropMode]:
            return {
                "yes": cls.CROP_TO_ALIGNED_REGION,
                "true": cls.CROP_TO_ALIGNED_REGION,
                "no": cls.KEEP_SIZE,
                "false": cls.KEEP_SIZE,
            }

    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        *fixed_image_input_bindings,
        SettingToKeywordBinding.input(
            additional_input_setting,
            ImageArtifactType,
            repeated=True,
        ),
        *fixed_image_output_bindings,
        SettingToKeywordBinding.output(
            additional_output_setting,
            ImageArtifactType,
            repeated=True,
        ),
        SettingToKeywordBinding(method_setting, "method"),
        SettingToKeywordBinding(
            crop_mode_setting,
            "crop_mode",
            CropMode.from_literal,
        ),
        SettingToKeywordBinding(
            additional_mode_setting,
            "additional_alignment_modes",
            AdditionalMode.from_literal,
        ),
    )

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        """Declare every aligned image as a subject of Align measurements."""

        return (
            *super().measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
            *(
                ImageMeasurementSubjectRelation(
                    source=ArtifactSpec.output(
                        output_name,
                        ImageArtifactType,
                    ).ref()
                )
                for output_name in cls._image_output_names(module)
            ),
        )

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        method_text = optional_setting_value(module, cls.method_setting)
        kwargs: dict[str, object] = {
            "method": (
                cls.Method(method_text)
                if method_text is not None
                else cls.Method.MUTUAL_INFORMATION
            ),
            "crop_mode": cls._crop_mode(module),
        }
        additional_modes = cls._additional_alignment_modes(module)
        if additional_modes:
            kwargs["additional_alignment_modes"] = additional_modes
        return bound.with_kwargs(kwargs)

    @classmethod
    def _image_output_names(cls, module: ModuleBlock) -> tuple[str, ...]:
        return (
            *(
                required_setting_value(module, binding.setting_name)
                for binding in cls.fixed_image_output_bindings
            ),
            *setting_values(module, cls.additional_output_setting),
        )

    @classmethod
    def _crop_mode(cls, module: ModuleBlock) -> AlignModule.CropMode:
        return cls.CropMode.from_literal(
            optional_setting_value(module, cls.crop_mode_setting) or "No"
        )

    @classmethod
    def _additional_alignment_modes(
        cls, module: ModuleBlock
    ) -> tuple[AlignModule.AdditionalMode, ...]:
        additional_inputs = setting_values(module, cls.additional_input_setting)
        additional_outputs = setting_values(module, cls.additional_output_setting)
        if len(additional_inputs) != len(additional_outputs):
            raise ValueError(
                f"Module Align({module.module_num}) has {len(additional_inputs)} additional inputs but {len(additional_outputs)} additional outputs."
            )
        raw_modes = setting_values(module, cls.additional_mode_setting)
        if not raw_modes:
            return (cls.AdditionalMode.SIMILARLY,) * len(additional_inputs)
        modes = tuple((cls.AdditionalMode.from_literal(value) for value in raw_modes))
        if len(modes) != len(additional_inputs):
            raise ValueError(
                f"Module Align({module.module_num}) has {len(modes)} additional alignment modes for {len(additional_inputs)} additional images."
            )
        return modes

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Derive one output identity for every reconstructed Align input."""

        del invocation
        fixed_inputs = tuple(
            cls._setting_record_values(existing_records, binding.setting_name)
            for binding in cls.fixed_image_input_bindings
        )
        additional_inputs = cls._setting_record_values(
            existing_records, cls.additional_input_setting
        )
        if any(len(names) != 1 for names in fixed_inputs):
            raise ValueError(
                "Align reconstruction requires exactly one first and second image."
            )

        expected_outputs = (
            *((binding.setting_name, 1) for binding in cls.fixed_image_output_bindings),
            (cls.additional_output_setting, len(additional_inputs)),
        )
        records: list[ModuleSetting] = []
        output_position = 0
        for setting, expected_count in expected_outputs:
            existing_names = cls._setting_record_values(existing_records, setting)
            if len(existing_names) > expected_count:
                raise ValueError(
                    f"Align output setting {setting_names(setting)[0]!r} declares "
                    f"{len(existing_names)} names for {expected_count} inputs."
                )
            for _ in range(expected_count - len(existing_names)):
                records.append(
                    ModuleSetting(
                        setting_names(setting)[0],
                        cls.canonical_output_artifact_name(
                            artifact_type=ImageArtifactType,
                            output_position=output_position + len(existing_names),
                            block_position=block_position,
                            step_context=step_context,
                        ),
                    )
                )
                existing_names = (*existing_names, records[-1].value)
            output_position += expected_count
        return tuple(records)

    @staticmethod
    def _setting_record_values(records, setting) -> tuple[str, ...]:
        return tuple(
            str(record.value)
            for record in records
            if setting_name_matches(record.name, setting)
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
        """Preserve each aligned output's corresponding input stack scope."""
        del (
            invocation_key,
            step_context,
            binding,
        )
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if output_position >= len(image_inputs):
            raise ValueError(
                f"Align output {name!r} at position {output_position} has no "
                f"corresponding input in {image_inputs!r}."
            )
        return (
            SourceStackLineageSourceRelation(
                source=image_inputs[output_position].ref()
            ),
        )

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:
        del rows
        image_output_specs = tuple(
            primary
            for spec in request.callable_contract.artifact_outputs.of_artifact_type(
                ImageArtifactType
            )
            for primary in spec.as_primary_spec_tuple()
        )
        if not image_output_specs:
            raise ValueError(
                f"{cls.__name__} requires at least one declared image output."
            )
        source_payloads = tuple(
            ImagePayload.of(request.artifact_output_value(spec))
            for spec in image_output_specs
        )
        identity_policy = (
            request.adapter.request.source_binding_plan.image_set_identity_policy()
        )
        identity_axes = tuple(
            payload.metadata.source_provenance.image_set_axis(identity_policy)
            for payload in source_payloads
        )
        missing_identity_specs = tuple(
            image_output_specs[index].ref()
            for index, identity_axis in enumerate(identity_axes)
            if not identity_axis
        )
        if missing_identity_specs:
            raise ValueError(
                f"{cls.__name__} image outputs do not carry producer-declared "
                f"source identity: {missing_identity_specs!r}."
            )
        unaligned_indexes = SourcePlaneIdentitySequenceAlignment.unaligned_axis_indexes(
            identity_axes
        )
        if unaligned_indexes:
            raise ValueError(
                f"{cls.__name__} image outputs do not share one source image-set "
                "axis: "
                f"reference={image_output_specs[0].ref()!r}; "
                f"unaligned={tuple(image_output_specs[index].ref() for index in unaligned_indexes)!r}."
            )
        source_metadata = ImagePayloadMetadata.compose(
            source_payloads,
            source_metadata=tuple(payload.metadata for payload in source_payloads),
        ).collapse_leading_plane_axis()
        return source_metadata

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Shift features emitted from producer-annotated Align result fields."""

        X_SHIFT = "Xshift"
        Y_SHIFT = "Yshift"

    @dataclass(frozen=True)
    class MeasurementRecord(MeasurementFeatureRecord):
        """Raw Align measurements before CP row projection."""

        slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
        source_image_name: Annotated[str, MeasurementRowAxisField.SOURCE_IMAGE_NAME]
        x_shift: int
        y_shift: int

    @dataclass(frozen=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project absorbed Align results into CP image measurement rows."""

        image_output_names: tuple[str, ...]

        @classmethod
        def for_request(cls, module_type, request):
            image_output_names = (
                request.callable_contract.artifact_outputs.for_artifact_type(
                    ImageArtifactType
                ).names()
            )
            return cls(
                request.output_value,
                module_type=module_type,
                image_output_names=image_output_names,
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            records: list[dict[str, object]] = []
            slice_field = self.producer_field_annotated_by(
                AlignShiftMeasurement,
                MeasurementRowAxisField.SLICE_INDEX,
            )
            output_index_field = self.producer_field_annotated_by(
                AlignShiftMeasurement,
                _AlignShiftFieldRole.IMAGE_OUTPUT_INDEX,
            )
            shift_fields = self.producer_fields_annotated_with(
                AlignShiftMeasurement,
                RuntimeMeasurementFeature,
            )
            if not shift_fields:
                raise TypeError(
                    "AlignShiftMeasurement must annotate at least one shift feature."
                )
            for result in self.results.iter_row_mappings():
                output_index = int(result[output_index_field.name])
                if output_index < 0 or output_index >= len(self.image_output_names):
                    raise ValueError(
                        f"Align measurement output_index {output_index} does not match "
                        f"declared image outputs {self.image_output_names!r}."
                    )
                source_image_name = self.image_output_names[output_index]
                records.append(
                    {
                        slice_field.name: int(result[slice_field.name]),
                        MeasurementRowAxisField.SOURCE_IMAGE_NAME.value: source_image_name,
                        **{
                            self.module_type.measurement_feature_name(
                                feature.feature_name,
                                source_image_name,
                            ): int(result[field_spec.name])
                            for field_spec, feature in shift_fields
                        },
                    }
                )
            fields = (
                slice_field,
                FieldSpec(MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, str),
                *(
                    FieldSpec(
                        self.module_type.measurement_feature_name(
                            feature.feature_name,
                            output_name,
                        ),
                        field_spec.dtype,
                        required=False,
                    )
                    for output_name in self.image_output_names
                    for field_spec, feature in shift_fields
                ),
            )
            return MeasurementSparseColumnarRows.from_rows(
                records,
                fields=fields,
            )


AlignAdditionalModes = tuple[AlignModule.AdditionalMode, ...]


@dataclass(frozen=True)
class AlignShiftMeasurement:
    """Per-output translation reported by CellProfiler Align."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    output_index: Annotated[int, _AlignShiftFieldRole.IMAGE_OUTPUT_INDEX]
    x_shift: Annotated[int, AlignModule.MeasurementFeature.X_SHIFT]
    y_shift: Annotated[int, AlignModule.MeasurementFeature.Y_SHIFT]

    @classmethod
    def from_offset(
        cls,
        *,
        output_index: int,
        offset: tuple[int, int],
        slice_index: int = 0,
    ) -> AlignShiftMeasurement:
        return cls(
            slice_index=slice_index,
            output_index=output_index,
            x_shift=int(-offset[1]),
            y_shift=int(-offset[0]),
        )


def _translation_offset(
    reference_image: np.ndarray,
    moving_image: np.ndarray,
    *,
    method: AlignModule.Method,
    first_mask: np.ndarray,
    second_mask: np.ndarray,
    alignment_backend_provider: BackendProviderInput,
) -> tuple[int, int]:
    """Return integer row/column offsets in CellProfiler's native convention."""
    reference_pixels = np.asarray(reference_image, dtype=float)
    moving_pixels = np.asarray(moving_image, dtype=float)
    if reference_pixels.ndim != 2 or moving_pixels.ndim != 2:
        raise ValueError(
            "Align offset computation requires explicitly projected 2-D "
            "registration images."
        )
    if method is AlignModule.Method.NORMALIZED_CROSS_CORRELATION:
        column_offset, row_offset = cross_correlation_offset(
            reference_pixels, moving_pixels
        )
    else:
        selected_backend = AlignmentBackendStrategy.for_memory_type(
            backend_provider=alignment_backend_provider
        )
        column_offset, row_offset = selected_backend.mutual_information_offset(
            reference_pixels,
            moving_pixels,
            np.asarray(first_mask, dtype=bool),
            np.asarray(second_mask, dtype=bool),
        )
    return (int(row_offset), int(column_offset))


def _similarly_aligned_output_geometry(
    additional_image: np.ndarray,
    second_image: np.ndarray,
    second_offset: tuple[int, int],
    second_shape: tuple[int, int],
    crop_mode: AlignModule.CropMode,
) -> tuple[tuple[int, int], tuple[int, int]]:
    """Geometry for applying the second Align transform to additional images."""
    if crop_mode is AlignModule.CropMode.KEEP_SIZE:
        return (second_offset, tuple(np.asarray(additional_image).shape[:2]))
    if tuple(np.asarray(additional_image).shape[:2]) != tuple(
        np.asarray(second_image).shape[:2]
    ):
        raise ValueError(
            "Align additional images with non-keep-size crop modes must share the second input image spatial shape."
        )
    return (second_offset, second_shape)


def _align_registration_image(
    image: np.ndarray,
    metadata: ImagePayloadMetadata,
) -> np.ndarray:
    """Return 2-D registration pixels from declared channel semantics."""
    channel_axis = metadata.axis_index(ColourAxis, image)
    if channel_axis is None:
        if image.ndim != 2:
            raise ValueError(
                "Align image planes without a source channel axis must be 2-D."
            )
        return np.asarray(image, dtype=float)
    projected = np.mean(np.asarray(image, dtype=float), axis=channel_axis)
    if projected.ndim != 2:
        raise ValueError(
            "Align source channel projection must produce a 2-D image."
        )
    return projected


def _align_spatial_mask(
    payload: ImagePayload,
    image: np.ndarray,
    metadata: ImagePayloadMetadata,
) -> np.ndarray:
    """Return a 2-D mask using the image plane's declared channel axis."""
    mask = payload.mask
    if mask is None:
        return np.ones(image.shape[:2], dtype=bool)
    mask_array = metadata.mask_domain(image).broadcast_to_data(mask)
    channel_axis = metadata.axis_index(ColourAxis, image)
    if channel_axis is not None:
        mask_array = np.all(mask_array, axis=channel_axis)
    if mask_array.ndim != 2:
        raise ValueError("Align image-plane masks must resolve to 2-D.")
    return np.asarray(mask_array, dtype=bool)


def prepare_align() -> None:
    """Compile alignment backend kernels outside measured execution."""
    reference = np.zeros((32, 32), dtype=np.float32)
    moving = np.zeros((32, 32), dtype=np.float32)
    reference[8:20, 9:21] = 1.0
    moving[9:21, 8:20] = 1.0
    full_mask = np.ones(reference.shape, dtype=bool)
    _translation_offset(
        reference,
        moving,
        method=AlignModule.Method.MUTUAL_INFORMATION,
        first_mask=full_mask,
        second_mask=full_mask,
        alignment_backend_provider=DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    )


@required_axis_roles(ColourAxis)
@numpy(contract=Pure3DContract)
def align(
    image: ImagePayload,
    *,
    method: AlignModule.Method = AlignModule.Method.MUTUAL_INFORMATION,
    crop_mode: AlignModule.CropMode = AlignModule.CropMode.KEEP_SIZE,
    additional_alignment_modes: AlignAdditionalModes = (),
    alignment_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[AlignedImageStack, DataclassMeasurementColumnarRows]:
    """Align primary images and apply declared additional-image shifts."""
    input_data = np.asarray(image.data)
    input_metadata = image.metadata
    input_metadata.plane_axis.require_leading_data(
        "Align requires a declared input image plane axis."
    )
    plane_count = input_metadata.source_provenance.source_plane_count
    if plane_count < 2:
        raise ValueError(
            "Align requires at least two declared source image planes."
        )
    plane_projection = RuntimePlaneAxisValueProjection.preserve(
        axis=input_metadata.plane_axis,
        axis_size=plane_count,
    )
    plane_projection.validate_shape(input_data.shape, value_name="Align input")
    image_payloads = tuple(
        RuntimeSliceProjection.value_for_slice(
            image,
            plane_projection.selected_plane(index),
        )
        for index in range(plane_count)
    )
    images = tuple(np.asarray(payload.data) for payload in image_payloads)
    first_image, second_image = images[:2]
    metadata = tuple(payload.metadata for payload in image_payloads)
    masks = tuple(
        _align_spatial_mask(payload, plane_image, plane_metadata)
        for payload, plane_image, plane_metadata in zip(
            image_payloads,
            images,
            metadata,
            strict=True,
        )
    )
    registration_images = tuple(
        _align_registration_image(plane_image, plane_metadata)
        for plane_image, plane_metadata in zip(images, metadata, strict=True)
    )
    additional_count = len(images) - 2
    if additional_count == 0:
        if additional_alignment_modes:
            raise ValueError(
                "Align got additional alignment modes without extra images."
            )
        additional_modes: tuple[AlignModule.AdditionalMode, ...] = ()
    elif not additional_alignment_modes:
        additional_modes = (
            AlignModule.AdditionalMode.SIMILARLY,
        ) * additional_count
    else:
        additional_modes = tuple(
            AlignModule.AdditionalMode.from_literal(mode)
            for mode in additional_alignment_modes
        )
        if len(additional_modes) != additional_count:
            raise ValueError(
                "Align additional alignment mode count must match additional "
                f"image count; got {len(additional_modes)} modes for "
                f"{additional_count} images."
            )
    row_offset, column_offset = _translation_offset(
        registration_images[0],
        registration_images[1],
        method=method,
        first_mask=masks[0],
        second_mask=masks[1],
        alignment_backend_provider=alignment_backend_provider,
    )
    offsets, shapes = crop_mode.apply(
        ((0, 0), (row_offset, column_offset)),
        (first_image.shape[:2], second_image.shape[:2]),
    )
    outputs = [
        align_output_payload(
            image=first_image,
            mask=masks[0],
            metadata=metadata[0],
            offset=offsets[0],
            shape=shapes[0],
        ),
        align_output_payload(
            image=second_image,
            mask=masks[1],
            metadata=metadata[1],
            offset=offsets[1],
            shape=shapes[1],
        ),
    ]
    additional_measurements: list[AlignShiftMeasurement] = []
    for output_index, (
        additional_image,
        additional_mask,
        additional_metadata,
        mode,
    ) in enumerate(
        zip(images[2:], masks[2:], metadata[2:], additional_modes, strict=True),
        start=2,
    ):
        if mode is not AlignModule.AdditionalMode.SIMILARLY:
            raise ValueError(
                f"Unsupported Align additional-image mode {mode.value!r}."
            )
        additional_offset, additional_shape = _similarly_aligned_output_geometry(
            additional_image=additional_image,
            second_image=second_image,
            second_offset=offsets[1],
            second_shape=shapes[1],
            crop_mode=crop_mode,
        )
        outputs.append(
            align_output_payload(
                image=additional_image,
                mask=additional_mask,
                metadata=additional_metadata,
                offset=additional_offset,
                shape=additional_shape,
            )
        )
        additional_measurements.append(
            AlignShiftMeasurement.from_offset(
                output_index=output_index,
                offset=additional_offset,
            )
        )
    measurements = (
        AlignShiftMeasurement.from_offset(
            output_index=0,
            offset=offsets[0],
        ),
        AlignShiftMeasurement.from_offset(
            output_index=1,
            offset=offsets[1],
        ),
        *additional_measurements,
    )
    return (
        AlignedImageStack(tuple(outputs)),
        DataclassMeasurementColumnarRows(
            measurements,
            row_type=AlignShiftMeasurement,
        ),
    )


attach_processing_prepare(align, prepare_align)


__all__ = public_names_from_objects(
    AlignShiftMeasurement,
    align,
    prepare_align,
)

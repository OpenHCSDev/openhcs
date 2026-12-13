from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from enum import Enum

import numpy as np
import scipy.ndimage
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_heatmap import ImageLabelsMixin
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    MeanStdIntensityFieldsMixin,
)
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    calculate_cumulative_lengths,
    control_points_for_label_image,
)


class FlipMode(Enum):
    """CellProfiler head/tail alignment policy for straightened worms."""

    NONE = "do_not_align"
    TOP = "top_brightest"
    BOTTOM = "bottom_brightest"
    MANUAL = "flip_manually"

    @property
    def aligns_automatically(self) -> bool:
        return self in {FlipMode.TOP, FlipMode.BOTTOM}

    def validate_headless_supported(self) -> None:
        if self is FlipMode.MANUAL:
            raise NotImplementedError("StraightenWorms manual flipping is interactive.")

    def should_flip(self, top_intensity: float, bottom_intensity: float) -> bool:
        if self is FlipMode.TOP:
            return top_intensity < bottom_intensity
        if self is FlipMode.BOTTOM:
            return bottom_intensity < top_intensity
        return False

    def evaluate_flip(
        self, sample_intensities: Callable[[], tuple[float, float] | None]
    ) -> bool:
        """Return whether a worm should be flipped, sampling intensities only if automatic."""
        if self not in {FlipMode.TOP, FlipMode.BOTTOM}:
            return False
        intensities = sample_intensities()
        if intensities is None:
            return False
        top_intensity, bottom_intensity = intensities
        return self.should_flip(top_intensity, bottom_intensity)


class WormTrainingFileSettingsMixin:
    """Shared CellProfiler worm training-set file setting names."""

    training_file_location_setting = "Training set file location"
    training_file_name_setting = "Training set file name"


@dataclass(frozen=True, slots=True)
class WormMeasurement(MeanStdIntensityFieldsMixin):
    """StraightenWorms per-object intensity row."""

    slice_index: int
    object_number: int
    center_x: float
    center_y: float


@dataclass(frozen=True, slots=True)
class StraightenedWormPlacement:
    """Source-to-output mapping for one straightened worm block."""

    object_number: int
    output_y: slice
    output_x: slice
    source_y: np.ndarray
    source_x: np.ndarray


@dataclass(frozen=True, slots=True)
class StraightenWormControlPoints:
    """Control-point normalization policy for StraightenWorms."""

    points: np.ndarray | None
    labels: np.ndarray
    num_control_points: int

    @property
    def normalized(self) -> np.ndarray:
        if self.points is None:
            return control_points_for_label_image(self.labels, self.num_control_points)
        points = np.asarray(self.points, dtype=float)
        if points.ndim != 3:
            raise ValueError(
                "StraightenWorms control_points must have shape (objects, 2, control_points) or (2, control_points, objects)."
            )
        if points.shape[1] == 2:
            normalized = points
        elif points.shape[0] == 2:
            normalized = points.transpose(2, 0, 1)
        else:
            raise ValueError(
                "StraightenWorms control_points must include one coordinate axis of length 2."
            )
        if normalized.shape[2] != self.num_control_points:
            raise ValueError(
                f"StraightenWorms expected {self.num_control_points} control points; got {normalized.shape[2]}."
            )
        return normalized


@dataclass(frozen=True, slots=True, kw_only=True)
class StraightenWormsSliceRequest(ImageLabelsMixin):
    """Executable StraightenWorms request for one 2-D runtime slice."""

    control_points: np.ndarray
    worm_width: int
    num_control_points: int
    flip_mode: FlipMode
    measure_intensity: bool

    def for_slice(
        self,
        *,
        image: np.ndarray,
        slice_index: int,
    ) -> StraightenWormsSliceRequest:
        """Return a non-flipping slice execution request reusing this alignment geometry."""
        return replace(
            self,
            image=image,
            slice_index=slice_index,
            flip_mode=FlipMode.NONE,
        )

    @property
    def half_width(self) -> int:
        return self.worm_width // 2

    @property
    def output_width(self) -> int:
        return 2 * self.half_width + 1

    @property
    def positive_labels(self) -> np.ndarray:
        labels = np.unique(self.labels)
        return labels[labels > 0]

    def planned_placements(self) -> list[StraightenedWormPlacement]:
        """Return object placements using this slice's alignment intensities."""

        unique_labels = self.positive_labels
        if len(unique_labels) == 0:
            return []
        lengths = self.worm_lengths(len(unique_labels))
        if not lengths:
            return []
        return self.placements(unique_labels, lengths)

    def execute(
        self,
        placements: list[StraightenedWormPlacement] | None = None,
    ) -> tuple[np.ndarray, np.ndarray, DataclassMeasurementColumnarRows]:
        image = self.image
        resolved_placements = (
            self.planned_placements() if placements is None else placements
        )
        if not resolved_placements:
            shape = (self.output_width, self.output_width)
            return (
                np.zeros(shape, dtype=image.dtype),
                np.zeros(shape, dtype=np.int32),
                DataclassMeasurementColumnarRows((), row_type=WormMeasurement),
            )
        shape = (
            max(placement.output_y.stop for placement in resolved_placements),
            max(placement.output_x.stop for placement in resolved_placements),
        )
        straightened_image = np.zeros(shape, dtype=image.dtype)
        straightened_labels = np.zeros(shape, dtype=np.int32)
        self.apply_placements(
            straightened_image,
            straightened_labels,
            resolved_placements,
        )
        return (
            straightened_image,
            straightened_labels,
            self.measurements(
                straightened_image,
                straightened_labels,
                resolved_placements,
            ),
        )

    def worm_lengths(self, worm_count: int) -> list[int]:
        lengths: list[int] = []
        for index in range(min(worm_count, self.control_points.shape[0])):
            control_point = self.control_points[index]
            lengths.append(
                int(np.ceil(calculate_cumulative_lengths(control_point.T)[-1]))
            )
        return lengths

    def placements(
        self, unique_labels: np.ndarray, lengths: list[int]
    ) -> list[StraightenedWormPlacement]:
        placements: list[StraightenedWormPlacement] = []
        for index, object_number in enumerate(unique_labels):
            if index >= len(lengths) or lengths[index] == 0:
                continue
            if index >= self.control_points.shape[0]:
                continue
            placements.append(
                self.placement_for_object(
                    object_number=int(object_number),
                    object_index=index,
                    length=lengths[index],
                )
            )
        return placements

    def placement_for_object(
        self, *, object_number: int, object_index: int, length: int
    ) -> StraightenedWormPlacement:
        control_point = self.control_points[object_index]
        ii = control_point[0]
        jj = control_point[1]
        t_orig = np.linspace(0, length, self.num_control_points)
        t_new = np.arange(0, length + 1)
        ci = np.interp(t_new, t_orig, ii)
        cj = np.interp(t_new, t_orig, jj)
        di = np.diff(ci, prepend=ci[0])
        dj = np.diff(cj, prepend=cj[0])
        di[0] = di[1] if len(di) > 1 else 0
        dj[0] = dj[1] if len(dj) > 1 else 0
        norm = np.sqrt(di**2 + dj**2)
        norm[norm == 0] = 1
        ni = -dj / norm
        nj = di / norm
        half_width = self.half_width
        ci_ext = np.concatenate(
            [
                np.arange(-half_width, 0) * nj[0] + ci[0],
                ci,
                np.arange(1, half_width + 1) * nj[-1] + ci[-1],
            ]
        )
        cj_ext = np.concatenate(
            [
                np.arange(-half_width, 0) * -ni[0] + cj[0],
                cj,
                np.arange(1, half_width + 1) * -ni[-1] + cj[-1],
            ]
        )
        ni_ext = np.concatenate([[ni[0]] * half_width, ni, [ni[-1]] * half_width])
        nj_ext = np.concatenate([[nj[0]] * half_width, nj, [nj[-1]] * half_width])
        iii, jjj = np.mgrid[0 : len(ci_ext), -half_width : half_width + 1]
        source_y = ci_ext[iii] + ni_ext[iii] * jjj
        source_x = cj_ext[iii] + nj_ext[iii] * jjj
        if self.should_flip(object_number, ci_ext, cj_ext, ni_ext, nj_ext, iii, jjj):
            iii_flip = len(ci_ext) - iii - 1
            jjj_flip = -jjj
            source_y = ci_ext[iii_flip] + ni_ext[iii_flip] * jjj_flip
            source_x = cj_ext[iii_flip] + nj_ext[iii_flip] * jjj_flip
        return StraightenedWormPlacement(
            object_number=object_number,
            output_y=slice(0, len(ci_ext)),
            output_x=slice(
                self.output_width * object_index, self.output_width * (object_index + 1)
            ),
            source_y=np.ascontiguousarray(source_y, dtype=float),
            source_x=np.ascontiguousarray(source_x, dtype=float),
        )

    def should_flip(
        self,
        object_number: int,
        ci_ext: np.ndarray,
        cj_ext: np.ndarray,
        ni_ext: np.ndarray,
        nj_ext: np.ndarray,
        iii: np.ndarray,
        jjj: np.ndarray,
    ) -> bool:
        def _sample_intensities() -> tuple[float, float] | None:
            source_y = ci_ext[iii] + ni_ext[iii] * jjj
            source_x = cj_ext[iii] + nj_ext[iii] * jjj
            sampled_image = scipy.ndimage.map_coordinates(
                self.image, [source_y, source_x], order=1, mode="constant"
            )
            sampled_mask = scipy.ndimage.map_coordinates(
                (self.labels == object_number).astype(np.float32),
                [source_y, source_x],
                order=0,
            )
            sampled_image = sampled_image * sampled_mask
            halfway = len(ci_ext) // 2
            area_top = np.sum(sampled_mask[:halfway, :])
            area_bottom = np.sum(sampled_mask[halfway:, :])
            if area_top <= 0 or area_bottom <= 0:
                return None
            top_intensity = np.sum(sampled_image[:halfway, :]) / area_top
            bottom_intensity = np.sum(sampled_image[halfway:, :]) / area_bottom
            return (float(top_intensity), float(bottom_intensity))

        return self.flip_mode.evaluate_flip(_sample_intensities)

    def apply_placements(
        self,
        straightened_image: np.ndarray,
        straightened_labels: np.ndarray,
        placements: list[StraightenedWormPlacement],
    ) -> None:
        if not placements:
            return
        flat_source_y = np.concatenate(
            [placement.source_y.ravel() for placement in placements]
        )
        flat_source_x = np.concatenate(
            [placement.source_x.ravel() for placement in placements]
        )
        flat_image = scipy.ndimage.map_coordinates(
            self.image, [flat_source_y, flat_source_x], order=1, mode="constant"
        )
        flat_labels = scipy.ndimage.map_coordinates(
            self.labels,
            [flat_source_y, flat_source_x],
            order=0,
            mode="constant",
            cval=0,
        )
        offset = 0
        for placement in placements:
            block_shape = placement.source_y.shape
            block_size = placement.source_y.size
            next_offset = offset + block_size
            image_block = flat_image[offset:next_offset].reshape(block_shape)
            label_block = flat_labels[offset:next_offset].reshape(block_shape)
            straightened_image[placement.output_y, placement.output_x] = image_block
            output_label_block = straightened_labels[
                placement.output_y, placement.output_x
            ]
            output_label_block[label_block == placement.object_number] = (
                placement.object_number
            )
            offset = next_offset

    def measurements(
        self,
        straightened_image: np.ndarray,
        straightened_labels: np.ndarray,
        placements: list[StraightenedWormPlacement],
    ) -> DataclassMeasurementColumnarRows:
        if not self.measure_intensity:
            return DataclassMeasurementColumnarRows((), row_type=WormMeasurement)
        measurements: list[WormMeasurement] = []
        for placement in placements:
            mask = (
                straightened_labels[placement.output_y, placement.output_x]
                == placement.object_number
            )
            if np.sum(mask) == 0:
                continue
            image_block = straightened_image[placement.output_y, placement.output_x]
            values = image_block[mask]
            center_y, center_x = scipy.ndimage.center_of_mass(mask.astype(float))
            measurements.append(
                WormMeasurement(
                    slice_index=self.slice_index,
                    object_number=placement.object_number,
                    center_x=(
                        float(center_x) + float(placement.output_x.start)
                        if not np.isnan(center_x)
                        else 0.0
                    ),
                    center_y=(
                        float(center_y) + float(placement.output_y.start)
                        if not np.isnan(center_y)
                        else 0.0
                    ),
                    mean_intensity=float(np.mean(values)),
                    std_intensity=float(np.std(values)),
                )
            )
        return DataclassMeasurementColumnarRows(
            tuple(measurements),
            row_type=WormMeasurement,
        )

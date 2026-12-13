from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import dense_object_label_id_domain
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import project_image_mask_to_data_domain

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_backend import RadialDistributionBackendStrategy
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import IntensityDistributionHeatmapRuntimeOutput
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageLabelsFieldsMixin


@dataclass(frozen=True, kw_only=True)
class ImageLabelsMixin(ImageLabelsFieldsMixin):
    """Shared image, labels, slice_index declarations."""

    __slots__ = ()

    slice_index: int


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionSliceInput(ImageLabelsMixin):
    """One aligned 2D image/label slice."""

    image_mask: np.ndarray | None
    object_domain: tuple[int, ...]

    @classmethod
    def from_aligned_arrays(
        cls,
        *,
        image: np.ndarray,
        image_mask: np.ndarray | None = None,
        labels: ObjectLabelValue,
        slice_index: int,
        object_domain: tuple[int, ...] | None = None,
    ) -> IntensityDistributionSliceInput:
        image_array = np.asarray(image)
        label_array = np.asarray(object_label_dense_array(labels, dtype=np.int32))
        if image_array.ndim != 2 or label_array.ndim != 2:
            raise ValueError(
                "MeasureObjectIntensityDistribution requires image and labels "
                "already projected to one 2-D plane; got image "
                f"{image_array.shape!r} and labels {label_array.shape!r}."
            )
        if image_array.shape != label_array.shape:
            raise ValueError(
                "MeasureObjectIntensityDistribution image and projected labels "
                f"must share a shape; got image {image_array.shape!r} and labels "
                f"{label_array.shape!r}."
            )
        return cls(
            image=image_array,
            image_mask=image_mask,
            labels=label_array,
            slice_index=slice_index,
            object_domain=(
                intensity_distribution_object_domain(labels)
                if object_domain is None
                else object_domain
            ),
        )

    @property
    def radial_labels(self) -> np.ndarray:
        if self.image_mask is None:
            return self.labels
        mask = project_image_mask_to_data_domain(self.image_mask, self.labels)
        if mask is None:
            raise ValueError(
                "MeasureObjectIntensityDistribution image mask cannot be "
                f"projected into label domain; got mask {np.shape(self.image_mask)!r} "
                f"for labels {self.labels.shape!r}."
            )
        return np.where(np.asarray(mask, dtype=bool), self.labels, 0).astype(
            np.int32,
            copy=False,
        )


def _intensity_distribution_heatmap(
    image: RuntimeArrayData,
    request: IntensityDistributionHeatmapRuntimeOutput,
    *,
    radial_backend: RadialDistributionBackendStrategy,
) -> RuntimeArrayData:
    """Render one CellProfiler radial-distribution heatmap."""

    group = request.group
    source_names = image.metadata.source_image_names
    if source_names != (group.source_image_name,):
        raise ValueError(
            "MeasureObjectIntensityDistribution heatmap source does not match "
            f"the active image payload: {group.source_image_name!r} not in "
            f"{source_names!r}."
        )
    image_array = np.asarray(image.data)
    image_mask = image.mask
    projected_mask = image.mask_for_data(image_array)
    if image_mask is not None and projected_mask is None:
        raise ValueError(
            "MeasureObjectIntensityDistribution heatmap image mask must match "
            f"the source image domain: {np.shape(image_mask)!r} for "
            f"{image_array.shape!r}."
        )
    slice_input = IntensityDistributionSliceInput.from_aligned_arrays(
        image=image_array,
        image_mask=(
            None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
        ),
        labels=request.object_labels,
        slice_index=0,
    )
    labels = slice_input.radial_labels
    radial_arrays = radial_backend.measure_self_centered(
        slice_input.image,
        labels,
        bin_count=group.intensity_distribution_bin_group.bin_count,
        wants_scaled=group.intensity_distribution_bin_group.wants_scaled,
        maximum_radius=group.intensity_distribution_bin_group.maximum_radius,
    )
    heatmap = np.zeros(labels.shape, dtype=float)
    if labels.size and int(labels.max()) > 0:
        geometry = radial_backend.label_geometry(labels)
        center_fields = geometry.center_fields
        valid = (labels > 0) & (center_fields.center_labels > 0)
        normalized_distance = np.zeros(labels.shape, dtype=float)
        if group.intensity_distribution_bin_group.wants_scaled:
            total_distance = center_fields.d_from_center + geometry.d_to_edge
            normalized_distance[valid] = center_fields.d_from_center[valid] / (
                total_distance[valid] + 0.001
            )
        else:
            normalized_distance[valid] = (
                center_fields.d_from_center[valid] / group.intensity_distribution_bin_group.maximum_radius
            )
        bin_indices = (normalized_distance * group.intensity_distribution_bin_group.bin_count).astype(int)
        bin_indices[bin_indices > group.intensity_distribution_bin_group.bin_count] = group.intensity_distribution_bin_group.bin_count
        object_indices = labels - 1
        renderable = (
            valid
            & (object_indices >= 0)
            & (object_indices < radial_arrays.object_has_pixels.size)
            & (bin_indices >= 0)
            & (bin_indices < radial_arrays.n_bins)
        )
        rows, columns = np.nonzero(renderable)
        object_values = object_indices[rows, columns]
        bin_values = bin_indices[rows, columns]
        values = group.measurement.extract_values(
            radial_arrays, object_values, bin_values
        )
        heatmap[rows, columns] = values
    colormap_name = group.colormap
    if colormap_name == "gray":
        return image.with_pixels(heatmap,
            metadata=image.metadata.without_axis(ColourAxis),)
    if colormap_name == "Default":
        colormap_name = "viridis"
    import matplotlib
    from matplotlib.cm import ScalarMappable

    rgb = ScalarMappable(cmap=matplotlib.colormaps[colormap_name]).to_rgba(heatmap)[
        :, :, :3
    ]
    rgb[labels == 0] = 0
    return image.with_pixels(rgb,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)


def intensity_distribution_object_domain(labels: object) -> tuple[int, ...]:
    """Return the object domain for CP intensity-distribution rows."""
    return dense_object_label_id_domain(labels)

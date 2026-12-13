"""Watershed segmentation input containers and topology contracts."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.payload.array_shapes import trailing_spatial_factors

from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedDeclumpMethod,
    WatershedMethod,
    WatershedParameters,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageMaskFieldsMixin


def watershed_xy_downsample_factors(ndim: int, factor: int) -> tuple[int, ...]:
    """Return rank-matched factors that downsample only the XY image domain."""
    return tuple(
        (int(value) for value in trailing_spatial_factors(ndim, (factor, factor)))
    )


@dataclass(frozen=True, slots=True)
class WatershedInputTopology:
    """Nominal owner for method-dependent Watershed input roles."""

    watershed_method: WatershedMethod
    declump_method: WatershedDeclumpMethod

    @classmethod
    def from_values(
        cls,
        watershed_method: WatershedMethod = WatershedMethod.DISTANCE,
        declump_method: WatershedDeclumpMethod = WatershedDeclumpMethod.SHAPE,
    ) -> WatershedInputTopology:
        return cls(
            watershed_method=watershed_method,
            declump_method=declump_method,
        )

    def includes_artifact_binding(
        self,
        binding: object,
        *,
        markers_binding: object,
        intensity_image_binding: object,
    ) -> bool:
        needs_markers = self.watershed_method is WatershedMethod.MARKERS
        needs_intensity = (
            self.watershed_method is WatershedMethod.INTENSITY
            or self.declump_method.uses_intensity
        )
        return (needs_markers or binding is not markers_binding) and (
            needs_intensity or binding is not intensity_image_binding
        )

    def special_inputs(
        self,
        values: tuple[object, ...],
    ) -> WatershedSpecialInputs:
        """Assign ordered auxiliary images to this topology's exact roles."""

        needs_markers = self.watershed_method is WatershedMethod.MARKERS
        needs_intensity = (
            self.watershed_method is WatershedMethod.INTENSITY
            or self.declump_method.uses_intensity
        )
        required_count = int(needs_markers) + int(needs_intensity)
        if len(values) not in (required_count, required_count + 1):
            raise ValueError(
                f"Watershed {self.watershed_method.value}/{self.declump_method.value} "
                f"topology requires {required_count} special image input(s) and "
                f"accepts one trailing mask; got {len(values)}."
            )
        position = 0
        markers = None
        if needs_markers:
            markers = values[position]
            position += 1
        intensity_image = None
        if needs_intensity:
            intensity_image = values[position]
            position += 1
        mask = values[position] if position < len(values) else None
        return WatershedSpecialInputs(
            intensity_image=intensity_image,
            markers=markers,
            mask=mask,
        )


@dataclass(frozen=True, slots=True)
class WatershedSpecialInputs:
    """Method-resolved auxiliary images for one Watershed invocation."""

    intensity_image: object | None
    markers: object | None
    mask: object | None

    def for_resolved_inputs_execute(self):
        """Handle resolved_inputs presence for WatershedInvocationRequest.execute."""
        return None if self.intensity_image is None else watershed_image_array(self.intensity_image, parameter_name='intensity_image')

    def mask_array(self):
        """Handle resolved_inputs presence for WatershedInvocationRequest.execute."""
        return None if self.mask is None else watershed_image_array(self.mask, parameter_name='mask')

    def markers_array(self):
        """Handle resolved_inputs presence for WatershedInvocationRequest.execute."""
        return None if self.markers is None else watershed_image_array(self.markers, parameter_name='markers').astype(np.int32, copy=False)

    def watershed_inputs(self, image_array: np.ndarray) -> WatershedInputs:
        """Validate and bundle auxiliary arrays against ``image_array`` once."""
        intensity_image_array = self.for_resolved_inputs_execute()
        if (
            intensity_image_array is not None
            and intensity_image_array.shape != image_array.shape
        ):
            raise ValueError(
                "Watershed reference image shape must match the input image shape; "
                f"got intensity_image={intensity_image_array.shape!r}, "
                f"image={image_array.shape!r}."
            )
        binary = image_array.astype(bool, copy=False)
        raw_mask = self.mask_array()
        mask_array = (
            binary.astype(bool)
            if raw_mask is None
            else np.asarray(raw_mask, dtype=bool)
        )
        if mask_array.shape != image_array.shape:
            raise ValueError(
                f"Watershed mask shape must match the input image shape; got mask={mask_array.shape!r}, image={image_array.shape!r}."
            )
        return WatershedInputs.from_arrays(
            image=image_array,
            intensity_image=intensity_image_array,
            binary=binary,
            mask=mask_array,
            markers=self.markers_array(),
        )


def watershed_image_array(value: object, *, parameter_name: str) -> np.ndarray:
    """Return concrete NumPy image data for Watershed computation."""
    array = np.asarray(value)
    if array.ndim == 0:
        raise TypeError(
            f"Watershed {parameter_name} requires array-like image data, got {type(value).__name__}."
        )
    return array


@dataclass(frozen=True, slots=True)
class WatershedInputs(ImageMaskFieldsMixin):
    intensity_image: np.ndarray | None
    binary: np.ndarray
    markers: np.ndarray | None

    @classmethod
    def from_arrays(
        cls,
        *,
        image: np.ndarray,
        intensity_image: np.ndarray | None,
        binary: np.ndarray,
        mask: np.ndarray,
        markers: np.ndarray | None,
    ) -> WatershedInputs:
        """Build normalized Watershed input arrays."""
        return cls(
            image=image,
            intensity_image=intensity_image,
            binary=binary,
            mask=mask,
            markers=markers,
        )

    def required_intensity_image(
        self,
        message: str = "Watershed intensity mode requires a declared reference image.",
    ) -> np.ndarray:
        if self.intensity_image is None:
            raise ValueError(message)
        return self.intensity_image

    def required_markers(self, message: str) -> np.ndarray:
        if self.markers is None:
            raise ValueError(message)
        return np.asarray(self.markers)

    def for_library_runtime(self, downsample: int) -> WatershedInputs:
        """Prepare binary, mask, marker, and optional intensity arrays for library mode."""
        from skimage.transform import downscale_local_mean

        working_image: np.ndarray = self.binary
        working_mask: np.ndarray = self.mask
        working_markers = (
            None
            if self.markers is None
            else object_label_dense_array(self.markers, dtype=np.int32)
        )
        working_intensity_image = (
            None
            if self.intensity_image is None
            else np.asarray(self.intensity_image)
        )
        if downsample > 1:
            factors = watershed_xy_downsample_factors(self.binary.ndim, downsample)
            working_image = downscale_local_mean(
                self.binary.astype(np.float32), factors
            )
            if working_intensity_image is not None:
                working_intensity_image = downscale_local_mean(
                    working_intensity_image.astype(np.float32), factors
                )
            working_mask = (
                downscale_local_mean(working_mask.astype(np.float32), factors) > 0
            )
            if working_markers is not None:
                working_markers = downscale_local_mean(
                    working_markers.astype(np.float32), factors
                )
        return WatershedInputs.from_arrays(
            image=working_image,
            intensity_image=working_intensity_image,
            binary=working_image,
            mask=working_mask,
            markers=working_markers,
        )

    def for_inputs_markers(self, parameters: WatershedParameters) -> np.ndarray:
        """Handle inputs presence for MarkerWatershedMethodStrategy.markers."""
        if self.markers is None:
            raise ValueError('Watershed marker mode requires marker labels.')
        markers = object_label_dense_array(self.markers, dtype=np.int32)
        if markers.shape != self.image.shape:
            raise ValueError(f'Watershed marker shape must match the input image shape; got markers={markers.shape!r}, image={self.image.shape!r}.')
        from skimage.morphology import dilation
        return dilation(markers, footprint=parameters.structuring_element).astype(np.int32, copy=False)

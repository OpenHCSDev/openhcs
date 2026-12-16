"""Fiji ImageJ hyperstack construction and incremental slice updates."""

from __future__ import annotations

import logging
from collections.abc import Callable

from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.fiji.fiji_dimension_overlays import FijiDimensionOverlayController
from collections.abc import Sequence
from dataclasses import field
from typing import ClassVar
import numpy as np
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiCoordinateKey,
    FijiHyperstackCoordinates,
)
from openhcs.runtime.fiji.fiji_wire_payloads import FijiImagePayload
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiDisplayRanges,
)
from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings
from dataclasses import dataclass


def extract_2d_plane(np_data: np.ndarray) -> np.ndarray:
    """Extract a 2D plane from a 2D or 3D Fiji image array."""
    if np_data.ndim == 3:
        return np_data[np_data.shape[0] // 2]
    return np_data

def pad_plane_to_shape(
    np_data: np.ndarray,
    target_height: int,
    target_width: int,
) -> np.ndarray:
    """Zero-pad a 2D Fiji plane to the target spatial shape."""
    current_height, current_width = np_data.shape[-2:]
    if current_height == target_height and current_width == target_width:
        return np_data

    if current_height > target_height or current_width > target_width:
        raise ValueError(
            f"Cannot pad plane {(current_height, current_width)} "
            f"to smaller target {(target_height, target_width)}"
        )

    padded = np.zeros((target_height, target_width), dtype=np_data.dtype)
    padded[:current_height, :current_width] = np_data
    return padded

def fiji_target_spatial_shape(images: Sequence[FijiImagePayload]) -> tuple[int, int]:
    """Compute the maximum (height, width) across Fiji image payloads."""
    max_height = 0
    max_width = 0
    for image in images:
        height, width = extract_2d_plane(image.data).shape[-2:]
        max_height = max(max_height, height)
        max_width = max(max_width, width)
    return max_height, max_width

@dataclass(frozen=True)
class FijiImageStackBuilder:
    """Create an ImageJ ImageStack from typed Fiji image planes."""

    PLANES_PER_WORK_UNIT: ClassVar[int] = 32

    image_planes: dict[FijiCoordinateKey, np.ndarray]
    coordinates: FijiHyperstackCoordinates
    height: int = field(kw_only=True)
    width: int = field(kw_only=True)

    @classmethod
    def from_images(
        cls,
        images,
        *,
        coordinates: FijiHyperstackCoordinates,
        width: int,
        height: int,
    ) -> FijiImageStackBuilder:
        """Build a stack builder directly from raw image items and hyperstack coordinates."""
        return cls(
            image_planes={
                coordinates.key(item.metadata): item.data for item in images
            },
            coordinates=coordinates,
            width=width,
            height=height,
        )

    def _slice_label(self, key: FijiCoordinateKey) -> str:
        label_parts = [
            f"{axis.name.upper()}{'_'.join(str(value) for value in axis_key)}"
            for axis_key, axis in zip(key, self.coordinates.axes(), strict=True)
            if axis.components
        ]
        return "_".join(label_parts) if label_parts else "slice"

    def build(
        self,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        import scyjava as sj

        ImageStack = sj.jimport("ij.ImageStack")
        stack = ImageStack(self.width, self.height)
        pending_plane_count = 0

        for t_key in self.coordinates.t.values:
            for z_key in self.coordinates.z.values:
                for c_key in self.coordinates.c.values:
                    key = (c_key, z_key, t_key)
                    if key in self.image_planes:
                        processor = self._processor_for_key(key)
                        stack.addSlice(self._slice_label(key), processor)
                    else:
                        stack.addSlice("BLANK", self._blank_processor(sj))
                    pending_plane_count += 1
                    if pending_plane_count == self.PLANES_PER_WORK_UNIT:
                        if work_unit_completed is not None:
                            work_unit_completed()
                        pending_plane_count = 0
        if pending_plane_count and work_unit_completed is not None:
            work_unit_completed()
        return stack

    def _processor_for_key(self, key: FijiCoordinateKey):
        plane = extract_2d_plane(self.image_planes[key])
        plane = pad_plane_to_shape(plane, self.height, self.width)
        return self.processor_for_padded_plane(plane)

    def processor_for_padded_plane(self, plane: np.ndarray):
        """Convert one exact-size NumPy plane through ImageJ's pixel owner."""
        if plane.shape != (self.height, self.width):
            raise ValueError(
                f"Fiji padded plane has shape {plane.shape!r}, expected "
                f"{(self.height, self.width)!r}."
            )
        import jpype
        import scyjava as sj

        flattened = np.ascontiguousarray(plane).flatten()
        return self._processor_for_flattened_plane(flattened, jpype, sj)

    def _processor_for_flattened_plane(self, flattened: np.ndarray, jpype, sj):
        ByteProcessor = sj.jimport("ij.process.ByteProcessor")
        ShortProcessor = sj.jimport("ij.process.ShortProcessor")
        FloatProcessor = sj.jimport("ij.process.FloatProcessor")

        if flattened.dtype == np.uint8:
            java_array = jpype.JArray(jpype.JByte)(flattened.astype(np.int8))
            return ByteProcessor(self.width, self.height, java_array, None)
        if flattened.dtype in (np.uint16, np.int16):
            java_array = jpype.JArray(jpype.JShort)(flattened.astype(np.int16))
            return ShortProcessor(self.width, self.height, java_array, None)
        if flattened.dtype in NUMBA_FLOAT_DTYPES:
            java_array = jpype.JArray(jpype.JFloat)(flattened.astype(np.float32))
            return FloatProcessor(self.width, self.height, java_array)

        java_array = jpype.JArray(jpype.JShort)(flattened.astype(np.int16))
        return ShortProcessor(self.width, self.height, java_array, None)

    def _blank_processor(self, sj):
        ShortProcessor = sj.jimport("ij.process.ShortProcessor")
        return ShortProcessor(self.width, self.height)

def fiji_image_intensity_range(
    images: Sequence[FijiImagePayload],
) -> tuple[float, float]:
    """Compute global (min, max) display range across typed Fiji image payloads."""
    minimum = float("inf")
    maximum = float("-inf")
    for image in images:
        plane = extract_2d_plane(image.data)
        minimum = min(minimum, float(np.min(plane)))
        maximum = max(maximum, float(np.max(plane)))
    return minimum, maximum


logger = logging.getLogger(__name__)
_ACK_SUCCESS = ViewerProtocolStatus.SUCCESS.value


def build_single_hyperstack(
    server: object,
    overlays: FijiDimensionOverlayController,
    window_key: str,
    images: list[FijiImagePayload],
    display_config: FijiDisplaySettings,
    coordinates: FijiHyperstackCoordinates,
    component_names_metadata: ViewerComponentNameMetadata | None = None,
    work_unit_completed: Callable[[], None] | None = None,
) -> None:
    """Build or incrementally update one ImageJ hyperstack from streamed images."""
    existing_imp = server.windows.open_hyperstack(window_key)
    if existing_imp is not None:
        logger.info(
            f"🔬 FIJI SERVER: ⚡ BATCH UPDATE: Adding {len(images)} new images to existing hyperstack '{window_key}'"
        )
        _add_slices_to_existing_hyperstack(
            server,
            overlays,
            existing_imp,
            images,
            window_key,
            coordinates,
            display_config,
            component_names_metadata or ViewerComponentNameMetadata.empty(),
            work_unit_completed=work_unit_completed,
        )
        return

    logger.info(
        f"🔬 FIJI SERVER: ✨ NEW HYPERSTACK: Creating '{window_key}' with {len(images)} images"
    )
    _build_new_hyperstack(
        server,
        overlays,
        images,
        window_key,
        coordinates,
        display_config,
        is_new=True,
        component_names_metadata=component_names_metadata,
        work_unit_completed=work_unit_completed,
    )


def _add_slices_to_existing_hyperstack(
    server: object,
    overlays: FijiDimensionOverlayController,
    existing_imp,
    new_images: list[FijiImagePayload],
    window_key: str,
    coordinates: FijiHyperstackCoordinates,
    display_config: FijiDisplaySettings,
    component_names_metadata: ViewerComponentNameMetadata,
    work_unit_completed: Callable[[], None] | None = None,
) -> None:
    """Incrementally replace slices in an existing hyperstack or rebuild on dimension growth."""
    window = server.windows.state(window_key)
    existing_images = window.image_list()
    existing_lookup = {
        coordinates.key(item.metadata): item for item in existing_images
    }

    stack = existing_imp.getStack()
    stack_width = stack.getWidth()
    stack_height = stack.getHeight()
    old_nChannels = existing_imp.getNChannels()

    existing_coordinates = FijiHyperstackCoordinates.collect(
        coordinates.components(), existing_images
    )

    new_coords_added = []
    for item in new_images:
        coord = coordinates.key(item.metadata)
        if coord not in existing_lookup:
            new_coords_added.append(coord)
        existing_lookup[coord] = item

    dimensions_changed = any(
        not existing_coordinates.contains_axis_values(coord)
        for coord in new_coords_added
    )
    spatial_dimensions_changed = False
    if not dimensions_changed:
        for item in new_images:
            np_data = extract_2d_plane(item.data)
            height, width = np_data.shape[-2:]
            if height > stack_height or width > stack_width:
                spatial_dimensions_changed = True
                break

    if not dimensions_changed and not spatial_dimensions_changed:
        logger.info(
            f"🔬 FIJI SERVER: ⚡ INCREMENTAL: Replacing {len(new_images)} slices in '{window_key}' (no rebuild, no recalc)"
        )
        new_pixel_data = {}
        stack_builder = FijiImageStackBuilder.from_images(
            tuple(existing_lookup.values()),
            coordinates=coordinates,
            width=stack_width,
            height=stack_height,
        )
        for item in new_images:
            np_data = pad_plane_to_shape(
                extract_2d_plane(item.data),
                stack_height,
                stack_width,
            )
            coord = coordinates.key(item.metadata)
            new_pixel_data[coordinates.stack_index(coord)] = np_data

        pending_plane_count = 0
        for slice_idx, np_data in new_pixel_data.items():
            processor = stack_builder.processor_for_padded_plane(np_data)
            stack.setPixels(processor.getPixels(), slice_idx)
            pending_plane_count += 1
            if pending_plane_count == FijiImageStackBuilder.PLANES_PER_WORK_UNIT:
                if work_unit_completed is not None:
                    work_unit_completed()
                pending_plane_count = 0
        if pending_plane_count and work_unit_completed is not None:
            work_unit_completed()

        window.replace_images(list(existing_lookup.values()))
        existing_imp.updateAndRepaintWindow()
        logger.info(
            f"🔬 FIJI SERVER: ✅ Incremental update complete for '{window_key}'"
        )
        return

    all_images = list(existing_lookup.values())
    logger.info(
        f"🔬 FIJI SERVER: 🔄 REBUILDING: Merging {len(new_images)} new images into "
        f"'{window_key}' (total: {len(all_images)} images, existing had {len(existing_images)}, "
        f"spatial_changed={spatial_dimensions_changed}, coord_changed={dimensions_changed})"
    )

    display_ranges: FijiDisplayRanges = []
    if old_nChannels > 0:
        for c in range(1, old_nChannels + 1):
            try:
                existing_imp.setC(c)
                display_ranges.append(
                    (
                        existing_imp.getDisplayRangeMin(),
                        existing_imp.getDisplayRangeMax(),
                    )
                )
            except Exception as e:
                logger.warning(
                    f"Failed to get display range for channel {c}: {e}"
                )
                display_ranges.append((0, 255))

    existing_imp.close()
    _build_new_hyperstack(
        server,
        overlays,
        all_images,
        window_key,
        coordinates,
        display_config,
        is_new=False,
        preserved_display_ranges=display_ranges,
        component_names_metadata=component_names_metadata,
        work_unit_completed=work_unit_completed,
    )


def _convert_to_hyperstack(
    imp,
    coordinates: FijiHyperstackCoordinates,
    window_key: str,
):
    """Convert ImagePlus to HyperStack/CompositeImage with proper dimensions."""
    import scyjava as sj

    nChannels, nSlices, nFrames = coordinates.dimensions()
    imp.setDimensions(nChannels, nSlices, nFrames)

    if coordinates.requires_hyperstack_conversion():
        HyperStackConverter = sj.jimport("ij.plugin.HyperStackConverter")
        imp = HyperStackConverter.toHyperStack(
            imp, nChannels, nSlices, nFrames, "xyczt", "Composite"
        )
        imp.setTitle(window_key)

    if nChannels > 1:
        CompositeImage = sj.jimport("ij.CompositeImage")
        if not isinstance(imp, CompositeImage):
            comp = CompositeImage(imp, CompositeImage.COMPOSITE)
            comp.setTitle(window_key)
            imp = comp

    return imp


def _build_new_hyperstack(
    server: object,
    overlays: FijiDimensionOverlayController,
    all_images: list[FijiImagePayload],
    window_key: str,
    coordinates: FijiHyperstackCoordinates,
    display_config: FijiDisplaySettings,
    is_new: bool,
    preserved_display_ranges: FijiDisplayRanges | None = None,
    component_names_metadata: ViewerComponentNameMetadata | None = None,
    work_unit_completed: Callable[[], None] | None = None,
) -> None:
    """Build a new hyperstack from scratch."""
    import scyjava as sj

    nChannels, nSlices, nFrames = coordinates.dimensions()
    logger.info(
        f"🔬 FIJI SERVER: Building hyperstack '{window_key}': {nChannels}C x {nSlices}Z x {nFrames}T"
    )

    if not all_images:
        logger.error(f"🔬 FIJI SERVER: No images provided for '{window_key}'")
        return

    height, width = fiji_target_spatial_shape(all_images)
    logger.info(
        f"🔬 FIJI SERVER: Target stack shape for '{window_key}' is {height}x{width}"
    )

    logger.info(
        f"🔬 FIJI SERVER: Calculating global min/max from {len(all_images)} images"
    )
    min_intensity, max_intensity = fiji_image_intensity_range(all_images)
    logger.info(
        "🔬 FIJI SERVER: Global min/max: %s - %s",
        min_intensity,
        max_intensity,
    )

    stack = FijiImageStackBuilder.from_images(
        all_images,
        coordinates=coordinates,
        width=width,
        height=height,
    ).build(work_unit_completed=work_unit_completed)

    ImagePlus = sj.jimport("ij.ImagePlus")
    imp = ImagePlus(window_key, stack)
    imp.setDisplayRange(min_intensity, max_intensity)
    imp = _convert_to_hyperstack(imp, coordinates, window_key)

    logger.info(
        f"🏷️  FIJI SERVER: component_names_metadata = {component_names_metadata}"
    )

    resolved_metadata = (
        component_names_metadata or ViewerComponentNameMetadata.empty()
    )
    overlays.set_dimension_labels(imp, coordinates, resolved_metadata)

    title_suffix = coordinates.single_channel_title_suffix(resolved_metadata)
    if title_suffix:
        logger.info(
            f"🏷️  FIJI SERVER: Adding channel name to window title: {title_suffix}"
        )
        imp.setTitle(f"{window_key}{title_suffix}")

    server.windows.state(window_key).store_hyperstack(imp, all_images)
    imp.show()

    if is_new:
        display_auto_contrast = display_config.auto_contrast
        display_ranges = None
    else:
        display_auto_contrast = False
        display_ranges = preserved_display_ranges

    overlays.apply_display_settings(
        imp,
        window_key,
        display_config.lut,
        display_auto_contrast,
        nChannels,
        preserved_ranges=display_ranges,
        skip_auto_contrast=(not is_new) and (preserved_display_ranges is not None),
    )

    logger.info(
        f"🔬 FIJI SERVER: Displayed hyperstack '{window_key}' with {stack.getSize()} slices"
    )
    logger.info(
        f"🏷️  FIJI SERVER: Creating dimension label overlay for {window_key}"
    )
    overlays.create_dimension_label_overlay(
        window_key,
        imp,
        coordinates,
        resolved_metadata,
    )

    for image in all_images:
        server.send_ack(image.transfer, status=_ACK_SUCCESS)

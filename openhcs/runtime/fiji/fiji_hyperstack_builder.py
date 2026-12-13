"""Fiji ImageJ hyperstack construction and incremental slice updates."""

from __future__ import annotations

import logging
from collections.abc import Callable

from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.fiji.fiji_batch_dispatch import FijiViewerServerHost
from openhcs.runtime.fiji.fiji_dimension_overlays import FijiDimensionOverlayController
from openhcs.runtime.fiji.fiji_image_stacks import (
    FijiImageIntensityRange,
    FijiImageItemCollection,
    FijiImageStackBuilder,
    FijiPlaneGeometry,
)
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiDisplayRanges,
    FijiHyperstackCoordinateComponents,
    FijiHyperstackCoordinates,
)
from openhcs.runtime.fiji.fiji_wire_payloads import FijiImagePayload
from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings

logger = logging.getLogger(__name__)
_ACK_SUCCESS = ViewerProtocolStatus.SUCCESS.value


class FijiHyperstackBuilder:
    """Builds and incrementally updates ImageJ hyperstacks for streamed image batches."""

    def __init__(
        self,
        server: FijiViewerServerHost,
        overlays: FijiDimensionOverlayController,
    ) -> None:
        self._server = server
        self._overlays = overlays

    def build_single_hyperstack(
        self,
        window_key: str,
        images: list[FijiImagePayload],
        display_config: FijiDisplaySettings,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata | None = None,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Build or incrementally update one ImageJ hyperstack from streamed images."""
        existing_imp = self._server.windows.open_hyperstack(window_key)
        if existing_imp is not None:
            logger.info(
                f"🔬 FIJI SERVER: ⚡ BATCH UPDATE: Adding {len(images)} new images to existing hyperstack '{window_key}'"
            )
            self._add_slices_to_existing_hyperstack(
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
        self._build_new_hyperstack(
            images,
            window_key,
            coordinates,
            display_config,
            is_new=True,
            component_names_metadata=component_names_metadata,
            work_unit_completed=work_unit_completed,
        )

    def _add_slices_to_existing_hyperstack(
        self,
        existing_imp,
        new_images: list[FijiImagePayload],
        window_key: str,
        coordinates: FijiHyperstackCoordinates,
        display_config: FijiDisplaySettings,
        component_names_metadata: ViewerComponentNameMetadata,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Incrementally replace slices in an existing hyperstack or rebuild on dimension growth."""
        window = self._server.windows.state_for(window_key)
        existing_images = window.image_list()
        existing_collection = FijiImageItemCollection.from_images(existing_images)
        new_collection = FijiImageItemCollection.from_images(new_images)
        existing_lookup = existing_collection.coordinate_payload_lookup(coordinates)

        stack = existing_imp.getStack()
        stack_width = stack.getWidth()
        stack_height = stack.getHeight()
        old_nChannels = existing_imp.getNChannels()

        existing_coordinates = FijiHyperstackCoordinateComponents(
            c=coordinates.c.components,
            z=coordinates.z.components,
            t=coordinates.t.components,
        ).collect_images(existing_images)

        new_coords_added = []
        for item in new_collection.items:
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
            for item in new_collection.items:
                np_data = FijiPlaneGeometry.extract_2d_plane(item.data)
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
            for item in new_collection.items:
                np_data = FijiPlaneGeometry.extract_2d_plane(item.data)
                np_data = FijiPlaneGeometry.pad_to_shape(
                    np_data,
                    stack_height,
                    stack_width,
                )
                coord = coordinates.key(item.metadata)
                slice_idx = coordinates.stack_index(coord)
                new_pixel_data[slice_idx] = np_data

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
        self._build_new_hyperstack(
            all_images,
            window_key,
            coordinates,
            display_config,
            is_new=False,
            preserved_display_ranges=display_ranges,
            component_names_metadata=component_names_metadata,
            work_unit_completed=work_unit_completed,
        )

    @staticmethod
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
        self,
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

        height, width = FijiPlaneGeometry.target_spatial_shape(all_images)
        logger.info(
            f"🔬 FIJI SERVER: Target stack shape for '{window_key}' is {height}x{width}"
        )

        logger.info(
            f"🔬 FIJI SERVER: Calculating global min/max from {len(all_images)} images"
        )
        intensity_range = FijiImageIntensityRange.from_images(all_images)
        logger.info(
            "🔬 FIJI SERVER: Global min/max: %s - %s",
            intensity_range.minimum,
            intensity_range.maximum,
        )

        stack = FijiImageStackBuilder.from_images(
            all_images,
            coordinates=coordinates,
            width=width,
            height=height,
        ).build(work_unit_completed=work_unit_completed)

        ImagePlus = sj.jimport("ij.ImagePlus")
        imp = ImagePlus(window_key, stack)
        imp.setDisplayRange(intensity_range.minimum, intensity_range.maximum)
        imp = self._convert_to_hyperstack(imp, coordinates, window_key)

        logger.info(
            f"🏷️  FIJI SERVER: component_names_metadata = {component_names_metadata}"
        )

        resolved_metadata = (
            component_names_metadata or ViewerComponentNameMetadata.empty()
        )
        self._overlays.set_dimension_labels(imp, coordinates, resolved_metadata)

        title_suffix = coordinates.single_channel_title_suffix(resolved_metadata)
        if title_suffix:
            logger.info(
                f"🏷️  FIJI SERVER: Adding channel name to window title: {title_suffix}"
            )
            imp.setTitle(f"{window_key}{title_suffix}")

        self._server.windows.state_for(window_key).store_hyperstack(imp, all_images)
        imp.show()

        if is_new:
            display_auto_contrast = display_config.auto_contrast
            display_ranges = None
        else:
            display_auto_contrast = False
            display_ranges = preserved_display_ranges

        self._overlays.apply_display_settings(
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
        self._overlays.create_dimension_label_overlay(
            window_key,
            imp,
            coordinates,
            resolved_metadata,
        )

        for image in all_images:
            self._server.send_ack(image.transfer, status=_ACK_SUCCESS)

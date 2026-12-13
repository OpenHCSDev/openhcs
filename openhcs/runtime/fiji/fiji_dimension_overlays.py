"""Fiji ImagePlus display settings, channel metadata labels, and dimension text overlays."""

from __future__ import annotations

import logging
from collections.abc import Callable
from contextlib import AbstractContextManager
from typing import Protocol

from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata

from openhcs.runtime.fiji.fiji_window_state import FijiWindowRegistry
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiDisplayRanges,
    FijiHyperstackCoordinates,
)

logger = logging.getLogger(__name__)


class _ImageJRunner(Protocol):
    def run(self, imp: object, command: str, options: str) -> object: ...


class _ImageJGateway(Protocol):
    IJ: _ImageJRunner


def _build_dimension_text_roi(sj, label_text: str):
    """Build the styled ImageJ TextRoi used for top-left dimension labels."""
    TextRoi = sj.jimport("ij.gui.TextRoi")
    Font = sj.jimport("java.awt.Font")
    Color = sj.jimport("java.awt.Color")

    text_roi = TextRoi(10, 20, label_text)
    text_roi.setFont(Font("SansSerif", Font.BOLD, 16))
    text_roi.setFillColor(Color.WHITE)
    text_roi.setStrokeColor(Color.BLACK)
    text_roi.setStrokeWidth(2.0)
    return text_roi


class FijiDimensionOverlayController:
    """Applies display ranges/LUTs, channel labels, and live dimension overlays to ImagePlus windows."""

    def __init__(
        self,
        *,
        windows: FijiWindowRegistry,
        hyperstack_lock: AbstractContextManager[object],
        ij_gateway: Callable[[], _ImageJGateway | None],
    ) -> None:
        self._windows = windows
        self._hyperstack_lock = hyperstack_lock
        self._ij_gateway = ij_gateway

    def apply_display_settings(
        self,
        imp,
        window_key: str,
        lut_name: str,
        auto_contrast: bool,
        nChannels: int,
        preserved_ranges: FijiDisplayRanges | None = None,
        skip_auto_contrast: bool = False,
    ) -> None:
        """Apply LUT and display settings to ImagePlus."""
        if preserved_ranges:
            for c in range(1, min(nChannels, len(preserved_ranges)) + 1):
                min_val, max_val = preserved_ranges[c - 1]
                imp.setC(c)
                imp.setDisplayRange(min_val, max_val)
            return

        ij = self._ij_gateway()
        if ij is None:
            return
        if lut_name not in ("Grays", "grays") and nChannels == 1:
            try:
                ij.IJ.run(imp, lut_name, "")
            except Exception as e:
                logger.warning(
                    f"🔬 FIJI SERVER: Failed to apply LUT {lut_name}: {e}"
                )

        if auto_contrast and not skip_auto_contrast:
            try:
                ij.IJ.run(imp, "Enhance Contrast", "saturated=0.35")
                logger.info(
                    f"🔬 FIJI SERVER: ✅ Applied auto-contrast to '{window_key}' "
                    f"(nChannels={nChannels})"
                )
            except Exception as e:
                logger.warning(
                    f"🔬 FIJI SERVER: Failed to apply auto-contrast: {e}"
                )

    def set_dimension_labels(
        self,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> None:
        """Set ImageJ channel label properties from component metadata."""
        try:
            logger.info(
                f"🏷️  FIJI SERVER: _set_dimension_labels called with {len(coordinates.c.values)} channels"
            )
            logger.info(
                f"🏷️  FIJI SERVER: channel axis components = {coordinates.c.components}"
            )
            logger.info(
                f"🏷️  FIJI SERVER: component_names_metadata = {component_names_metadata}"
            )

            if coordinates.c.components and coordinates.c.values:
                logger.info(
                    f"🏷️  FIJI SERVER: Setting labels for {len(coordinates.c.values)} channels"
                )
                for idx, channel_tuple in enumerate(
                    coordinates.c.values, start=1
                ):
                    label = coordinates.c.label_for_value(
                        channel_tuple,
                        component_names_metadata,
                        fallback_label=f"{coordinates.c.name.upper()}{idx}",
                    )
                    imp.setProperty(f"Label{idx}", label)
                    logger.info(
                        f"🏷️  FIJI SERVER: Set channel {idx} label: '{label}' (property key: 'Label{idx}')"
                    )
                    verified_label = imp.getProperty(f"Label{idx}")
                    logger.info(
                        f"🏷️  FIJI SERVER: Verified channel {idx} label: '{verified_label}'"
                    )
        except Exception as e:
            logger.warning(f"Failed to set dimension labels: {e}", exc_info=True)

    def create_dimension_label_overlay(
        self,
        window_key: str,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> None:
        """Create an on-screen text overlay showing current dimension labels."""
        import scyjava as sj

        try:
            logger.info("🏷️  FIJI SERVER: Creating dimension label overlay")

            label_text = coordinates.label_text_for_position(
                imp=imp,
                component_names_metadata=component_names_metadata,
                fixed_labels=self._windows.fixed_labels(window_key),
            )
            if label_text is None:
                logger.info(
                    "🏷️  FIJI SERVER: No dimensions to label (no channels/slices/frames)"
                )
                return
            logger.info(f"🏷️  FIJI SERVER: Creating overlay with text: '{label_text}'")

            Overlay = sj.jimport("ij.gui.Overlay")
            text_roi = _build_dimension_text_roi(sj, label_text)

            overlay = imp.getOverlay()
            if overlay is None:
                overlay = Overlay()

            overlay.clear()
            overlay.add(text_roi)
            imp.setOverlay(overlay)

            logger.info(
                "🏷️  FIJI SERVER: Text overlay created successfully with white text"
            )

            self._add_dimension_change_listener(
                window_key,
                imp,
                coordinates,
                component_names_metadata,
            )
        except Exception as e:
            logger.error(
                f"🏷️  FIJI SERVER: Failed to create dimension label overlay: {e}",
                exc_info=True,
            )

    def _add_dimension_change_listener(
        self,
        window_key: str,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> None:
        """Attach scrollbar and window-close listeners to keep overlays and registry in sync."""
        import jpype
        import scyjava as sj

        try:

            def build_label_text():
                return coordinates.label_text_for_position(
                    imp=imp,
                    component_names_metadata=component_names_metadata,
                    fixed_labels=self._windows.fixed_labels(window_key),
                )

            def update_overlay():
                try:
                    label_text = build_label_text()
                    if label_text is None:
                        logger.info("🔄 FIJI SERVER: No overlay labels to update")
                        return
                    logger.info(
                        f"🔄 FIJI SERVER: Updating overlay text to: '{label_text}'"
                    )

                    Overlay = sj.jimport("ij.gui.Overlay")
                    text_roi = _build_dimension_text_roi(sj, label_text)

                    overlay = Overlay()
                    overlay.add(text_roi)
                    imp.setOverlay(overlay)
                    canvas = imp.getCanvas()
                    if canvas is not None:
                        canvas.repaint()
                    logger.info("🔄 FIJI SERVER: Overlay updated successfully")
                except Exception as e:
                    logger.error(
                        f"🔄 FIJI SERVER: Error updating overlay: {e}", exc_info=True
                    )

            window = imp.getWindow()
            if window is None:
                logger.warning("🏷️  FIJI SERVER: No window found, cannot add listeners")
                return

            try:
                @jpype.JImplements("java.awt.event.AdjustmentListener")
                class DimensionScrollbarListener:
                    @jpype.JOverride
                    def adjustmentValueChanged(self, event):
                        update_overlay()

                listener = DimensionScrollbarListener()
                added = []

                logger.info(
                    f"🏷️  FIJI SERVER: Window type: {type(window).__name__}"
                )
                logger.info(
                    f"🏷️  FIJI SERVER: Hyperstack: {imp.getNChannels()}C x {imp.getNSlices()}Z x {imp.getNFrames()}T"
                )

                try:
                    ScrollbarWithLabel = sj.jimport("ij.gui.ScrollbarWithLabel")
                    components = window.getComponents()
                    logger.info(
                        f"🏷️  FIJI SERVER: Window has {len(components)} components"
                    )

                    scrollbar_count = 0
                    for i, comp in enumerate(components):
                        comp_type = type(comp).__name__
                        logger.info(
                            f"🏷️  FIJI SERVER:   Component {i}: {comp_type}"
                        )
                        if isinstance(comp, ScrollbarWithLabel):
                            try:
                                comp.addAdjustmentListener(listener)
                                scrollbar_count += 1
                                added.append(f"scrollbar_{i}")
                                logger.info(
                                    f"🏷️  FIJI SERVER:     Added listener to scrollbar {i}"
                                )
                            except Exception as e:
                                logger.warning(
                                    f"🏷️  FIJI SERVER:     Could not attach listener: {e}"
                                )

                    logger.info(
                        f"🏷️  FIJI SERVER: Attached listeners to {scrollbar_count} scrollbars"
                    )
                except Exception as e:
                    logger.warning(
                        f"🏷️  FIJI SERVER: Could not enumerate components: {e}"
                    )

                if added:
                    logger.info(
                        f"🏷️  FIJI SERVER: Added scrollbar listeners for: {', '.join(added)}"
                    )
                else:
                    logger.warning(
                        "🏷️  FIJI SERVER: No scrollbars found to attach listener (not a hyperstack?)"
                    )

                captured_window_key = window_key
                captured_windows = self._windows
                captured_lock = self._hyperstack_lock

                @jpype.JImplements("java.awt.event.WindowListener")
                class WindowCloseListener:
                    @jpype.JOverride
                    def windowClosing(self, event):
                        with captured_lock:
                            captured_windows.remove(
                                captured_window_key,
                                close_hyperstack=False,
                            )
                            logger.info(
                                f"🔬 FIJI SERVER: Cleaned up hyperstack '{captured_window_key}' after window close"
                            )

                    @jpype.JOverride
                    def windowClosed(self, event):
                        pass

                    @jpype.JOverride
                    def windowOpened(self, event):
                        pass

                    @jpype.JOverride
                    def windowIconified(self, event):
                        pass

                    @jpype.JOverride
                    def windowDeiconified(self, event):
                        pass

                    @jpype.JOverride
                    def windowActivated(self, event):
                        pass

                    @jpype.JOverride
                    def windowDeactivated(self, event):
                        pass

                window.addWindowListener(WindowCloseListener())
                logger.info(
                    f"🏷️  FIJI SERVER: Added window close listener for '{window_key}'"
                )
            except Exception as e:
                logger.warning(
                    f"Could not add scrollbar listeners: {e}", exc_info=True
                )
        except Exception as e:
            logger.error(
                f"🏷️  FIJI SERVER: Failed to add dimension change listener: {e}",
                exc_info=True,
            )

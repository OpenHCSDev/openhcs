"""DisplayDataOnImage request and renderer for CellProfiler display modules."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional, Tuple

import numpy as np
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from skimage.measure import regionprops
import cv2
from matplotlib import cm


class DisplayMode(Enum):
    TEXT = "text"
    COLOR = "color"


class ObjectsOrImage(Enum):
    OBJECTS = "objects"
    IMAGE = "image"

    def render_on_background(
        self, request: DisplayDataOnImageRequest, background: np.ndarray
    ) -> np.ndarray:
        if self is ObjectsOrImage.IMAGE:
            return request._render_image_measurement(background)
        return request._render_object_measurements(background)


class ColorMapScale(CellProfilerLiteralEnumMixin, Enum):
    USE_MEASUREMENT_RANGE = "use_measurement_range"
    MANUAL = "manual"


@dataclass(frozen=True)
class DisplayDataOnImageRequest:
    """Typed request for rendering CellProfiler measurements onto an image."""

    image: np.ndarray
    labels: Optional[ObjectLabelValue]
    measurements: Optional[np.ndarray]
    objects_or_image: ObjectsOrImage
    display_mode: DisplayMode
    wants_background_image: bool
    text_color: Tuple[float, float, float]
    font_size: int
    decimals: int
    offset: int
    colormap: str
    color_map_scale_choice: ColorMapScale
    color_map_scale_min: float
    color_map_scale_max: float
    use_scientific_notation: bool
    image_measurement_value: Optional[float]

    def _format_value(self, value: float) -> str:
        if self.use_scientific_notation:
            return f"{value:.{self.decimals}e}"
        return f"{value:.{self.decimals}f}"

    def formatted_image_measurement_text(self) -> str | None:
        """Format the optional scalar image measurement according to display settings."""
        if self.image_measurement_value is None:
            return None
        return self._format_value(self.image_measurement_value)

    @property
    def text_color_bgr(self) -> Tuple[int, int, int]:
        return (
            int(self.text_color[2] * 255),
            int(self.text_color[1] * 255),
            int(self.text_color[0] * 255),
        )

    def render_slice(self) -> np.ndarray:
        """Process a single 2D slice."""
        image = self.image
        h, w = image.shape[:2]

        if self.wants_background_image:
            if image.ndim == 2:
                background = np.stack([image, image, image], axis=-1)
            else:
                background = image.copy()
        else:
            background = np.zeros((h, w, 3), dtype=np.float32)

        if background.max() > 1.0:
            background = background / 255.0
        background = background.astype(np.float32)
        return self.objects_or_image.render_on_background(self, background)

    def _render_image_measurement(self, background: np.ndarray) -> np.ndarray:
        text = self.formatted_image_measurement_text()
        if text is None:
            return background
        h, w = self.image.shape[:2]
        x_offset = np.random.uniform(-1.0, 1.0)
        y_offset = np.sqrt(1 - x_offset**2)
        x = int(w // 2 + self.offset * x_offset)
        y = int(h // 2 + self.offset * y_offset)
        output = (background * 255).astype(np.uint8)
        cv2.putText(
            output,
            text,
            (x, y),
            cv2.FONT_HERSHEY_SIMPLEX,
            self.font_size / 20.0,
            self.text_color_bgr,
            1,
            cv2.LINE_AA,
        )
        return output.astype(np.float32) / 255.0

    def _render_object_measurements(self, background: np.ndarray) -> np.ndarray:
        if self.labels is None:
            return background
        labels = object_label_dense_array(self.labels, dtype=np.int32)
        if labels.ndim != 2 or labels.shape != self.image.shape[:2]:
            raise ValueError(
                "DisplayDataOnImage requires labels already projected into the "
                f"display image plane; got labels {labels.shape!r} and image "
                f"{self.image.shape!r}."
            )
        measurements = self.measurements
        if self.display_mode == DisplayMode.COLOR and measurements is not None:
            cmap = cm.get_cmap(self.colormap)
            valid_measurements = (
                measurements[~np.isnan(measurements)]
                if len(measurements) > 0
                else np.array([0, 1])
            )
            if self.color_map_scale_choice == ColorMapScale.MANUAL:
                vmin, vmax = self.color_map_scale_min, self.color_map_scale_max
            else:
                vmin = valid_measurements.min() if len(valid_measurements) > 0 else 0
                vmax = valid_measurements.max() if len(valid_measurements) > 0 else 1
            if vmax == vmin:
                vmax = vmin + 1
            normalized = np.clip((measurements - vmin) / (vmax - vmin), 0, 1)
            output = background.copy()
            if output.ndim == 2:
                output = np.stack([output, output, output], axis=-1)
            for i, val in enumerate(normalized):
                if not np.isnan(val):
                    color = cmap(val)[:3]
                    mask = labels == (i + 1)
                    for c in range(3):
                        output[:, :, c] = np.where(
                            mask,
                            output[:, :, c] * 0.5 + color[c] * 0.5,
                            output[:, :, c],
                        )
            return output

        props = regionprops(labels)
        centers = [(p.centroid[1], p.centroid[0]) for p in props]
        output = (background * 255).astype(np.uint8)
        font_scale = self.font_size / 20.0
        if measurements is not None:
            for idx, (cx, cy) in enumerate(centers):
                if idx < len(measurements):
                    val = measurements[idx]
                    if np.isnan(val):
                        continue
                    x_off = np.random.uniform(-1.0, 1.0)
                    y_off = np.sqrt(1 - x_off**2)
                    x = int(cx + self.offset * x_off)
                    y = int(cy + self.offset * y_off)
                    cv2.putText(
                        output,
                        self._format_value(val),
                        (x, y),
                        cv2.FONT_HERSHEY_SIMPLEX,
                        font_scale,
                        self.text_color_bgr,
                        1,
                        cv2.LINE_AA,
                    )
        return output.astype(np.float32) / 255.0

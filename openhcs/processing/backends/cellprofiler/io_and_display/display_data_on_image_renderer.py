"""DisplayDataOnImage request and renderer for CellProfiler display modules."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional, Tuple

import numpy as np

from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin


class DisplayMode(Enum):
    TEXT = "text"
    COLOR = "color"


class ObjectsOrImage(Enum):
    OBJECTS = "objects"
    IMAGE = "image"

    @property
    def displays_image_measurement(self) -> bool:
        return self is ObjectsOrImage.IMAGE

    @property
    def displays_object_measurements(self) -> bool:
        return self is ObjectsOrImage.OBJECTS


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

    def formatted_image_measurement_text(self) -> str | None:
        """Format the optional scalar image measurement according to display settings."""
        if self.image_measurement_value is None:
            return None
        if self.use_scientific_notation:
            return f"{self.image_measurement_value:.{self.decimals}e}"
        return f"{self.image_measurement_value:.{self.decimals}f}"


@dataclass(frozen=True)
class DisplayDataOnImageRenderer:
    """Render CellProfiler DisplayDataOnImage requests."""

    request: DisplayDataOnImageRequest

    @property
    def text_color_bgr(self) -> Tuple[int, int, int]:
        return (
            int(self.request.text_color[2] * 255),
            int(self.request.text_color[1] * 255),
            int(self.request.text_color[0] * 255),
        )

    def render_slice(self) -> np.ndarray:
        """Process a single 2D slice."""
        from skimage.measure import regionprops
        import cv2

        request = self.request
        image = request.image
        labels = request.labels
        measurements = request.measurements
        h, w = image.shape[:2]

        # Prepare background
        if request.wants_background_image:
            if image.ndim == 2:
                # Grayscale to RGB
                background = np.stack([image, image, image], axis=-1)
            else:
                background = image.copy()
        else:
            background = np.zeros((h, w, 3), dtype=np.float32)

        # Normalize to 0-1 range if needed
        if background.max() > 1.0:
            background = background / 255.0
        background = background.astype(np.float32)

        if request.objects_or_image.displays_image_measurement:
            # Display single image measurement at center
            text = request.formatted_image_measurement_text()
            if text is not None:
                x = w // 2
                y = h // 2
                x_offset = np.random.uniform(-1.0, 1.0)
                y_offset = np.sqrt(1 - x_offset**2)
                x = int(x + request.offset * x_offset)
                y = int(y + request.offset * y_offset)

                # Convert to uint8 for cv2
                output = (background * 255).astype(np.uint8)
                font_scale = request.font_size / 20.0
                cv2.putText(
                    output,
                    text,
                    (x, y),
                    cv2.FONT_HERSHEY_SIMPLEX,
                    font_scale,
                    self.text_color_bgr,
                    1,
                    cv2.LINE_AA,
                )
                return output.astype(np.float32) / 255.0

        elif request.objects_or_image.displays_object_measurements and labels is not None:
            labels = object_label_dense_array(labels, dtype=np.int32)
            if labels.ndim != 2 or labels.shape != image.shape[:2]:
                raise ValueError(
                    "DisplayDataOnImage requires labels already projected into the "
                    f"display image plane; got labels {labels.shape!r} and image "
                    f"{image.shape!r}."
                )
            if request.display_mode == DisplayMode.COLOR and measurements is not None:
                # Color map mode
                from matplotlib import cm

                # Get colormap
                cmap = cm.get_cmap(request.colormap)

                # Determine scale
                valid_measurements = (
                    measurements[~np.isnan(measurements)]
                    if len(measurements) > 0
                    else np.array([0, 1])
                )
                if request.color_map_scale_choice == ColorMapScale.MANUAL:
                    vmin, vmax = (
                        request.color_map_scale_min,
                        request.color_map_scale_max,
                    )
                else:
                    vmin = (
                        valid_measurements.min() if len(valid_measurements) > 0 else 0
                    )
                    vmax = (
                        valid_measurements.max() if len(valid_measurements) > 0 else 1
                    )

                if vmax == vmin:
                    vmax = vmin + 1

                # Normalize measurements
                normalized = (measurements - vmin) / (vmax - vmin)
                normalized = np.clip(normalized, 0, 1)

                # Create colored output
                output = background.copy()
                if output.ndim == 2:
                    output = np.stack([output, output, output], axis=-1)

                # Apply colors to each labeled region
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

            else:
                # Text mode
                # Get object centers
                props = regionprops(labels)
                centers = [(p.centroid[1], p.centroid[0]) for p in props]

                # Convert to uint8 for cv2
                output = (background * 255).astype(np.uint8)
                font_scale = request.font_size / 20.0

                if measurements is not None:
                    for idx, (cx, cy) in enumerate(centers):
                        if idx < len(measurements):
                            val = measurements[idx]
                            if np.isnan(val):
                                continue

                            # Apply offset
                            x_off = np.random.uniform(-1.0, 1.0)
                            y_off = np.sqrt(1 - x_off**2)
                            x = int(cx + request.offset * x_off)
                            y = int(cy + request.offset * y_off)

                            if request.use_scientific_notation:
                                text = f"{val:.{request.decimals}e}"
                            else:
                                text = f"{val:.{request.decimals}f}"

                            cv2.putText(
                                output,
                                text,
                                (x, y),
                                cv2.FONT_HERSHEY_SIMPLEX,
                                font_scale,
                                self.text_color_bgr,
                                1,
                                cv2.LINE_AA,
                            )

                return output.astype(np.float32) / 255.0

        return background

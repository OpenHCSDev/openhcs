"""Tracking overlay image display rendering and Agg canvas helpers."""

from __future__ import annotations

import math
from enum import Enum

import numpy as np
from matplotlib import colormaps, colors, font_manager, transforms
from matplotlib.backends.backend_agg import FigureCanvasAgg, RendererAgg
from matplotlib.figure import Figure

from openhcs.processing.backends.cellprofiler._font_raster_native import rasterize


class TrackingDisplayMode(Enum):
    """Serialized CellProfiler choices for a retained tracked-object image."""

    COLOR = "Color"
    COLOR_AND_NUMBER = "Color and Number"

    def render_frame(
        self,
        labels: np.ndarray,
        object_numbers: np.ndarray,
        centers: tuple[np.ndarray, np.ndarray],
    ) -> np.ndarray:
        """Draw one label plane with CellProfiler's stable ID palette."""
        if labels.ndim != 2:
            raise ValueError("Tracked-image rendering requires a 2-D label plane.")
        if len(object_numbers) != len(centers[0]) or len(object_numbers) != len(centers[1]):
            raise ValueError("Tracked-image IDs and centers must share one label domain.")
        indexer = np.zeros(len(object_numbers) + 1, dtype=int)
        indexer[1:] = object_numbers
        powers = 2 ** np.mgrid[0:8, 0:len(indexer)][0]
        bits = (indexer & powers).astype(bool)
        indexer = np.sum(bits.transpose() * (2 ** np.arange(7, -1, -1)), axis=1)
        figure = Figure()
        canvas = CellProfilerFigureCanvasAgg(figure)
        axes = figure.add_subplot(1, 1, 1)
        colormap = colormaps.get_cmap("jet").with_extremes(bad=(0, 0, 0))
        axes.imshow(
            np.ma.array(indexer[labels], mask=labels == 0),
            cmap=colormap,
            norm=colors.BoundaryNorm(list(range(256)), 256),
        )
        if self is TrackingDisplayMode.COLOR_AND_NUMBER:
            y_centers, x_centers = centers
            for number, x, y in zip(object_numbers, x_centers, y_centers, strict=True):
                if np.isnan(x) or np.isnan(y):
                    continue
                axes.annotate(
                    str(number), xy=(x, y), color="white", arrowprops={"visible": False}
                )
        figure.set_frameon(False)
        axes.set_axis_off()
        figure.subplots_adjust(0, 0, 1, 1, 0, 0)
        dpi = figure.dpi
        width, height = float(labels.shape[1]) / dpi, float(labels.shape[0]) / dpi
        figure.set_figheight(height)
        figure.set_figwidth(width)
        figure.bbox = transforms.TransformedBbox(
            transforms.Bbox(np.array([[0.0, 0.0], [width, height]])),
            transforms.Affine2D(np.array([[dpi, 0, 0], [0, dpi, 0], [0, 0, 1]])),
        )
        canvas.draw()
        return np.asarray(canvas.buffer_rgba())[:, :, :3].copy()


class CellProfilerRendererAgg(RendererAgg):
    """Keep the native CellProfiler plaintext metrics and pre-hint grid local."""

    def _text_bitmap(self, text, properties):
        pixels, facts = rasterize(
            font_manager.findfont(properties), properties.get_size_in_points(),
            self.dpi, text,
        )
        return np.frombuffer(pixels, dtype=np.uint8).reshape(facts[1], facts[0]), facts

    def get_text_width_height_descent(self, text, properties, ismath):
        if ismath:
            return super().get_text_width_height_descent(text, properties, ismath)
        _, facts = self._text_bitmap(text, properties)
        return facts[2] / 64, facts[3] / 64, facts[4] / 64

    def draw_text(self, gc, x, y, text, properties, angle, ismath=False, mtext=None):
        if ismath:
            return self.draw_mathtext(gc, x, y, text, properties, angle)
        bitmap, facts = self._text_bitmap(text, properties)
        descent = facts[4] / 64
        x = round(x + facts[5] / 64 + descent * math.sin(math.radians(angle)))
        y = round(y + descent * math.cos(math.radians(angle)))
        self._renderer.draw_text_image(bitmap, x, y + 1, angle, gc)


class CellProfilerFigureCanvasAgg(FigureCanvasAgg):
    """Use the compatible renderer without changing process-wide Matplotlib."""

    def get_renderer(self):
        width, height = self.get_width_height(physical=True)
        key = width, height, self.figure.dpi
        if self._lastKey != key:
            self.renderer = CellProfilerRendererAgg(width, height, self.figure.dpi)
            self._lastKey = key
        return self.renderer

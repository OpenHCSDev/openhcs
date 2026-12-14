"""Object outline backends for CellProfiler-compatible processing."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from arraypipe.callable.object_label_execution_modes import MatchImageStackLabels
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.payload_axes import PayloadAxes
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    special_inputs,
)
from python_introspect import public_names_from_objects

from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.cellprofiler.image_processing.color_formats import (
    coerce_rgb_color,
)
from openhcs.processing.backends.cellprofiler.segmentation.outline_rendering import (
    LineMode,
    OutlineDisplayMode,
    _draw_object_labels,
    _draw_outline_image,
)
from openhcs.processing.backends.cellprofiler.segmentation.outlines_contracts import (
    OutlineSourceKind,
    OverlayOutlinesContractMixin,
)
from openhcs.processing.backends.cellprofiler.segmentation.outlines_strategies import (
    MaxType,
)


class OverlayOutlinesModule(OverlayOutlinesContractMixin):
    module_name = "OverlayOutlines"
    function_name = "overlay_outlines"


@dataclass(frozen=True, slots=True)
class OverlayOutlineRuntimeRow:
    """One runtime OverlayOutlines row after compiler lowering."""

    source_kind: OutlineSourceKind
    color: tuple[float, float, float]

    @classmethod
    def from_literals(
        cls, source_kind: OutlineSourceKind | str, color: str | Sequence[float]
    ) -> OverlayOutlineRuntimeRow:
        return cls(
            source_kind=coerce_cellprofiler_enum(OutlineSourceKind, source_kind),
            color=coerce_rgb_color(color),
        )


@dataclass(frozen=True, slots=True)
class OverlayOutlineExecutionContext:
    """Runtime OverlayOutlines plan shared by plane and single-slice execution."""

    rows: tuple[OverlayOutlineRuntimeRow, ...]
    object_labels: tuple[ObjectLabelValue, ...]
    blank_image: bool
    display_mode: OutlineDisplayMode
    line_mode: LineMode
    max_type: MaxType

    def __post_init__(self) -> None:
        if len(self.object_labels) != self.object_row_count:
            raise ValueError(
                "OverlayOutlines object_labels count must match object rows."
            )
        if not all(
            True for labels in self.object_labels
        ):
            raise TypeError(
                "OverlayOutlines requires runtime-projected ObjectLabelValue inputs."
            )

    @property
    def image_row_count(self) -> int:
        return sum((row.source_kind.is_image for row in self.rows))

    @property
    def object_row_count(self) -> int:
        return sum((row.source_kind.is_objects for row in self.rows))

    @property
    def first_outline_image_index(self) -> int:
        return 0 if self.blank_image else 1

    def render(self, image_sources: tuple[np.ndarray, ...]) -> np.ndarray:
        return self.render_single_plane(image_sources)

    def render_single_plane(self, image_sources: tuple[np.ndarray, ...]) -> np.ndarray:
        output = self.display_mode.base_image(
            image_sources=image_sources,
            object_labels=self.object_labels,
            blank_image=self.blank_image,
        )
        outline_intensity = self.max_type.outline_intensity(
            output, blank_image=self.blank_image
        )
        image_index = self.first_outline_image_index
        object_index = 0
        for row in self.rows:
            if row.source_kind.is_image:
                output = _draw_outline_image(
                    output,
                    image_sources[image_index],
                    row.color,
                    outline_intensity=outline_intensity,
                    display_mode=self.display_mode,
                )
                image_index += 1
                continue
            output = _draw_object_labels(
                output,
                self.object_labels[object_index],
                row.color,
                outline_intensity=outline_intensity,
                display_mode=self.display_mode,
                line_mode=self.line_mode,
            )
            object_index += 1
        return self.display_mode.finalize_output(output)


@numpy(contract=FlexibleContract)
@object_label_input_execution_mode(MatchImageStackLabels)
@special_inputs("object_labels")
def overlay_outlines(
    image: ImagePayload,
    *,
    blank_image: bool = False,
    display_mode: OutlineDisplayMode = OutlineDisplayMode.COLOR,
    line_mode: LineMode = LineMode.INNER,
    max_type: MaxType = MaxType.MAX_IMAGE,
    outline_source_kinds: Sequence[OutlineSourceKind] = (OutlineSourceKind.OBJECTS,),
    outline_colors: Sequence[str | Sequence[float]] = ("Red",),
    object_labels: Sequence[ObjectLabelValue] = (),
) -> np.ndarray:
    """Overlay object-derived or image-derived outlines onto one output image.

    Args:
        object_labels: Object-label inputs consumed by ``objects`` rows in
            ``outline_source_kinds``, in matching row order.
    """
    context = OverlayOutlineExecutionContext(
        rows=_runtime_rows(outline_source_kinds, outline_colors),
        object_labels=tuple(object_labels),
        blank_image=blank_image,
        display_mode=display_mode,
        line_mode=line_mode,
        max_type=max_type,
    )
    image_sources = _image_sources_from_payload(
        image, blank_image=context.blank_image, image_row_count=context.image_row_count
    )
    output = context.render(image_sources)
    return image.with_pixels(output,
        metadata=replace(
            image.metadata,
            axes=PayloadAxes.colour_samples(
                context.display_mode.colour_sample_position()
            ),
        ),)


def _runtime_rows(
    source_kinds: Sequence[OutlineSourceKind],
    colors: Sequence[str | Sequence[float]],
) -> tuple[OverlayOutlineRuntimeRow, ...]:
    if not source_kinds:
        raise ValueError("OverlayOutlines requires at least one outline row.")
    return tuple(
        (
            OverlayOutlineRuntimeRow.from_literals(
                source_kind, _indexed_value(colors, index, default="Red")
            )
            for index, source_kind in enumerate(source_kinds)
        )
    )


def _image_sources_from_payload(
    image: np.ndarray, *, blank_image: bool, image_row_count: int
) -> tuple[np.ndarray, ...]:
    expected_count = image_row_count if blank_image else image_row_count + 1
    if expected_count == 0:
        return ()
    if expected_count == 1:
        return (image,)
    if image.ndim < 3 or image.shape[0] != expected_count:
        raise ValueError(
            f"OverlayOutlines expected a stack whose first axis contains the base image plus outline images; expected {expected_count} planes, got shape {image.shape}."
        )
    return tuple((image[index] for index in range(expected_count)))


def _indexed_value(values: Sequence[Any], index: int, *, default: Any) -> Any:
    if not values:
        return default
    if index < len(values):
        return values[index]
    return values[-1]


__all__ = public_names_from_objects(
    OutlineSourceKind,
    OverlayOutlineExecutionContext,
    OverlayOutlineRuntimeRow,
    overlay_outlines,
)

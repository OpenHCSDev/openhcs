"""Layout calculation for slide export."""

from dataclasses import dataclass
from typing import Dict

from .models import FigureAsset, SlideContentSpec, SlideLayoutOptions


@dataclass(frozen=True)
class SlideBox:
    """Rectangular content box in inches."""

    left: float
    top: float
    width: float
    height: float


@dataclass(frozen=True)
class SlideLayoutSpec:
    """Computed placement for one slide."""

    title_box: SlideBox
    subtitle_box: SlideBox
    footer_box: SlideBox
    asset_boxes: Dict[str, SlideBox]



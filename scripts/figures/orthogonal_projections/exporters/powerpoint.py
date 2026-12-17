"""PowerPoint backend for slide deck export."""

from pathlib import Path
from typing import Dict, Sequence

from pptx import Presentation
from pptx.slide import Slide
from pptx.util import Inches

from .layouts import SlideBox, SlideLayoutSpec
from .models import (
    DeckExportOptions,
    DeckExportResult,
    SlideContentSpec,
    SlideLayoutOptions,
)


def _add_textbox(
    slide: Slide,
    box: SlideBox,
    text: str,
    font_size: int,
    bold: bool = False,
) -> None:
    shape = slide.shapes.add_textbox(
        Inches(box.left),
        Inches(box.top),
        Inches(box.width),
        Inches(box.height),
    )
    paragraph = shape.text_frame.paragraphs[0]
    run = paragraph.add_run()
    run.text = text
    run.font.size = Inches(font_size / 72.0)
    run.font.bold = bold


def _add_picture(slide: Slide, path: Path, box: SlideBox) -> None:
    slide.shapes.add_picture(
        str(path),
        Inches(box.left),
        Inches(box.top),
        width=Inches(box.width),
        height=Inches(box.height),
    )


def _compose_layout(
    slide: SlideContentSpec,
    options: SlideLayoutOptions,
    slide_width_inches: float,
    slide_height_inches: float,
) -> SlideLayoutSpec:
    margin = options.margin_inches
    usable_width = slide_width_inches - 2 * margin
    title_box = SlideBox(margin, margin, usable_width, options.title_height_inches)
    subtitle_top = title_box.top + title_box.height
    subtitle_box = SlideBox(
        margin,
        subtitle_top,
        usable_width,
        options.subtitle_height_inches,
    )
    footer_box = SlideBox(
        margin,
        slide_height_inches - margin - options.footer_height_inches,
        usable_width,
        options.footer_height_inches,
    )

    media_top = subtitle_box.top + subtitle_box.height + options.media_gap_inches
    media_bottom = footer_box.top - options.media_gap_inches
    media_height = media_bottom - media_top

    asset_boxes: Dict[str, SlideBox] = {}
    if len(slide.assets) == 1:
        asset_boxes[slide.assets[0].asset_type] = SlideBox(
            margin,
            media_top,
            usable_width,
            media_height,
        )
    else:
        panel_gap = options.media_gap_inches
        panel_width = (usable_width - panel_gap) / 2.0
        first_asset = slide.assets[0]
        second_asset = slide.assets[1]
        asset_boxes[first_asset.asset_type] = SlideBox(
            margin,
            media_top,
            panel_width,
            media_height,
        )
        asset_boxes[second_asset.asset_type] = SlideBox(
            margin + panel_width + panel_gap,
            media_top,
            panel_width,
            media_height,
        )

    return SlideLayoutSpec(
        title_box=title_box,
        subtitle_box=subtitle_box,
        footer_box=footer_box,
        asset_boxes=asset_boxes,
    )


def export_pptx_deck(
    slides: Sequence[SlideContentSpec],
    options: DeckExportOptions,
) -> DeckExportResult:
    """Write slide definitions to a PowerPoint deck."""
    presentation = Presentation()
    presentation.slide_width = Inches(13.333)
    presentation.slide_height = Inches(7.5)

    for slide_spec in slides:
        slide = presentation.slides.add_slide(presentation.slide_layouts[6])
        layout = _compose_layout(
            slide_spec,
            options.slide_layout,
            slide_width_inches=13.333,
            slide_height_inches=7.5,
        )
        _add_textbox(slide, layout.title_box, slide_spec.title, 24, bold=True)
        if slide_spec.subtitle:
            _add_textbox(slide, layout.subtitle_box, slide_spec.subtitle, 12)
        if slide_spec.notes:
            footer_text = " | ".join(slide_spec.notes)
            _add_textbox(slide, layout.footer_box, footer_text, 8)
        for asset in slide_spec.assets[:2]:
            asset_box = layout.asset_boxes[asset.asset_type]
            _add_picture(slide, asset.path, asset_box)

    options.output_path.parent.mkdir(parents=True, exist_ok=True)
    presentation.save(str(options.output_path))
    return DeckExportResult(
        output_path=options.output_path, slide_count=len(slides)
    )

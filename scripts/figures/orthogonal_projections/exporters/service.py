"""Orchestration for slide deck export."""

import importlib.util

from .assets import select_assets_for_export
from .models import DeckExportOptions, DeckExportResult, FigureAssetCollection
from scripts.figures.orthogonal_projections.exporters.models import FigureAsset
from typing import Sequence
from scripts.figures.orthogonal_projections.exporters.models import SlideContentSpec
from scripts.figures.orthogonal_projections.exporters.assets import index_assets_by_well

PPTX_AVAILABLE = importlib.util.find_spec("pptx") is not None

if PPTX_AVAILABLE:
    from .powerpoint import export_pptx_deck


def export_slide_deck(
    assets: FigureAssetCollection,
    options: DeckExportOptions,
) -> DeckExportResult:
    """Export a slide deck from generated figure assets."""
    if options.backend == "pptx" and not PPTX_AVAILABLE:
        raise RuntimeError(
            "python-pptx is not installed. Install it before using PPTX export."
        )

    selected_assets = select_assets_for_export(
        assets,
        include_composites=options.include_composites,
        include_sync_gifs=options.include_sync_gifs,
        include_movies=options.include_movies,
    )
    if not selected_assets:
        raise ValueError("No figure assets selected for slide export")

    slides = well_slide_grouper_build_slides(selected_assets, options)
    if not slides:
        raise ValueError("No slides were generated for deck export")
    return export_pptx_deck(slides, options)


def well_slide_grouper_build_slides(assets: Sequence[FigureAsset], options: DeckExportOptions) -> Sequence[SlideContentSpec]:
    grouped = index_assets_by_well(assets)
    motion_priority = "movie_mp4" if options.prefer_video_over_gif else "sync_gif"
    fallback_motion_priority = (
        "sync_gif" if motion_priority == "movie_mp4" else "movie_mp4"
    )
    asset_priority = {
        "composite_png": 0,
        motion_priority: 1,
        fallback_motion_priority: 2,
    }
    slides = []
    for well_id, well_assets in grouped.items():
        ordered_assets = tuple(
            sorted(
                well_assets,
                key=lambda asset: asset_priority[asset.asset_type],
            )
        )
        notes = tuple(str(asset.path) for asset in ordered_assets)
        subtitle = options.plate_name if options.plate_name else None
        slides.append(
            SlideContentSpec(
                slide_id=well_id,
                title=f"Well {well_id}",
                subtitle=subtitle,
                assets=ordered_assets,
                notes=notes,
            )
        )
    return tuple(slides)

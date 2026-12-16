"""ROI archive, point-ROI, spatial-graph ROI and SWC writers, registered into the materialization writer registry."""

from __future__ import annotations

from dataclasses import replace

from arraypipe.materialization.backend_saver import PathHelper
from arraypipe.materialization.contracts import MaterializationContext
from arraypipe.materialization.core import materialization_is_empty, writer_for
from arraypipe.materialization.input_projections import MaterializationInput
from arraypipe.materialization.materialization_path_authorities import PrimaryPathAuthority
from arraypipe.materialization.options import FileOutputOptions
from arraypipe.materialization.outputs import (
    MaterializationValue,
    Output,
    TextOutput,
)
from arraypipe.source.source_image_provenance import SourceImageProvenance

from openhcs.domains.microscopy.roi.options import (
    PointROIOptions,
    ROIOptions,
    SpatialGraphROIOptions,
    SWCOptions,
)
from openhcs.domains.microscopy.roi.outputs import ROIOutput
from arraypipe.payload.roi_source_metadata import ROIArchiveSourceMetadata
from openhcs.domains.microscopy.roi.spatial_graph_writers import (
    write_point_roi_zip,
    write_spatial_graph_roi_zip,
    write_spatial_graph_swc,
)
from openhcs.domains.microscopy.roi.target_policies import (
    resolve_roi_materialization_targets,
)
from openhcs.domains.microscopy.roi.targets import (
    roi_item_source_spatial_domain,
    roi_materialization_plane_metadata,
    roi_target_source_spatial_domain,
    ROIMaterializationTargetRequest,
    roi_emits_variable_component_planes,
)
from polystore.roi import extract_rois_from_labeled_mask

ROI_ARCHIVE_SUFFIX = ".roi.zip"


def roi_candidate_paths(options: FileOutputOptions, base_path: str) -> tuple[str, ...]:
    """Candidate paths emitted by ROI materialization."""
    if not isinstance(options, ROIOptions):
        raise TypeError(
            "roi_candidate_paths requires ROIOptions, "
            f"got {options.__class__.__name__}."
        )
    paths = PathHelper(base_path, options)
    return (
        paths.primary_output_path(),
        paths.related_output_path(options.summary_suffix),
    )


def roi_primary_path(outs: list[Output]) -> str:
    """Resolve the user-visible primary path for ROI materialization outputs."""
    for out in outs:
        if out.path.endswith(ROI_ARCHIVE_SUFFIX):
            return out.path
    return PrimaryPathAuthority.first_output_path(outs)


def _roi_output_path_projection(
    data: MaterializationValue,
    options: ROIOptions,
    context: MaterializationContext,
) -> tuple[str, ...]:
    """Derive possible runtime ROI outputs from the writer's target authority."""
    request = ROIMaterializationTargetRequest.from_context(data, options, context)
    if materialization_is_empty(request.materialization_input.data):
        return (request.summary_path,)
    return (
        *(
            target.archive.path
            for target in resolve_roi_materialization_targets(request)
        ),
        request.summary_path,
    )


@writer_for(
    ROIOptions,
    primary_path=roi_primary_path,
    candidate_paths=roi_candidate_paths,
    output_path_projection=_roi_output_path_projection,
    emits_variable_component_planes=roi_emits_variable_component_planes,
)
def _write_roi_zip(
    data: MaterializationValue,
    options: ROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:

    request = ROIMaterializationTargetRequest.from_context(data, options, ctx)
    materialization_input = request.materialization_input
    payload = materialization_input.data
    summary_path = request.summary_path

    if materialization_is_empty(payload):
        return [
            TextOutput(
                path=summary_path,
                content="No segmentation masks generated (empty data)\n",
            )
        ]

    targets = resolve_roi_materialization_targets(request)
    outs: list[Output] = []
    total_roi_count = 0
    roi_paths: list[str] = []
    for target in targets:
        target_rois: list = []
        for item in target.items:
            source_domain = roi_item_source_spatial_domain(item)
            rois = extract_rois_from_labeled_mask(
                item.data,
                min_area=options.min_area,
                extract_contours=options.extract_contours,
                spatial_origin_yx=source_domain.origin_yx,
                source_spatial_shape_yx=source_domain.source_shape_yx,
            )
            object_subject_binding = ctx.output_plan.object_subject_binding()
            if object_subject_binding is not None:
                rois = [
                    replace(
                        roi,
                        metadata={
                            **roi.metadata,
                            **object_subject_binding.feature_metadata(
                                roi.metadata,
                                producer_step_scope_id=(
                                    ctx.output_plan.producer_step_scope_id
                                ),
                                producer_step_index=(
                                    ctx.output_plan.producer_step_index
                                ),
                            ),
                        },
                    )
                    for roi in rois
                ]
            target_rois.extend(rois)

        total_roi_count += len(target_rois)
        if target_rois:
            roi_paths.append(target.archive.path)
            item_metadata = target.items[0].metadata
            item_metadata = item_metadata.with_source_provenance(
                item_metadata.source_provenance.with_common_scalar_identity_from_planes()
            )
            item_metadata = roi_materialization_plane_metadata(
                target,
                ctx.variable_components,
                item_metadata,
            )
            source_identity = target.archive.source_identity
            if source_identity is not None:
                item_metadata = item_metadata.with_source_provenance(
                    SourceImageProvenance(
                        source_path=source_identity.path,
                        source_component_metadata=source_identity.component_metadata,
                    ).with_missing_from(item_metadata.source_provenance)
                )
            item_metadata = item_metadata.replace_fields(
                source_spatial_domain=roi_target_source_spatial_domain(target)
            )
            outs.append(
                ROIOutput(
                    path=target.archive.path,
                    content=ROIArchiveSourceMetadata(target_rois).bind(item_metadata),
                    metadata=item_metadata,
                )
            )

    summary = (
        f"Segmentation ROIs: {total_roi_count} parent labels\n"
        "Spatial dimensions: 2D\n"
        f"Projected source planes: {len(materialization_input.items)}\n"
    )
    if roi_paths:
        summary += "ROI files:\n"
        for roi_path in roi_paths:
            summary += f"- {roi_path}\n"
    else:
        summary += "No ROIs extracted (all regions below min_area threshold)\n"
    outs.append(TextOutput(path=summary_path, content=summary))
    return outs


@writer_for(SWCOptions)
def _write_spatial_graph_swc(
    data: MaterializationValue,
    options: SWCOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_spatial_graph_swc(
        MaterializationInput.from_source(data, options).unprojected().data,
        options,
        ctx,
    )


@writer_for(PointROIOptions)
def _write_point_roi_zip(
    data: MaterializationValue,
    options: PointROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_point_roi_zip(
        MaterializationInput.from_source(data, options).unprojected().data,
        options,
        ctx,
    )


@writer_for(SpatialGraphROIOptions)
def _write_spatial_graph_roi_zip(
    data: MaterializationValue,
    options: SpatialGraphROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    return write_spatial_graph_roi_zip(
        MaterializationInput.from_source(data, options).unprojected().data,
        options,
        ctx,
    )

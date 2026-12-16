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
import logging
from arraypipe.source.source_image_identity import SourceImageIdentity
from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)
from openhcs.domains.microscopy.roi.targets import (
    ROIMaterializationArchiveIdentity,
    ROIMaterializationTarget,
    ROIMaterializationTargetRequest,
    ROIMaterializationTargets,
)
from openhcs.domains.microscopy.roi.targets import (
    roi_item_source_spatial_domain,
    roi_materialization_plane_metadata,
    roi_target_source_spatial_domain,
    roi_emits_variable_component_planes,
)
from polystore.roi import extract_rois_from_labeled_mask


logger = logging.getLogger(__name__)

class CombinedROIMaterializationTargetPolicy(
    AlwaysMatchesContextMixin[ROIMaterializationTargetRequest],
    MostDerivedContextStrategyMixin[ROIMaterializationTargetRequest],
):
    """Single archive behavior for ROI payloads without addressable planes."""

    strategy_key = "combined"

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        return (
            ROIMaterializationTarget(
                archive=ROIMaterializationArchiveIdentity(
                    request.paths.primary_output_path()
                ),
                items=request.materialization_input.unprojected_items,
            ),
        )

class ComponentAddressedCombinedROIMaterializationTargetPolicy(
    CombinedROIMaterializationTargetPolicy
):
    """Single archive behavior that preserves stream component identity."""

    strategy_key = "component_addressed_combined"

    def matches(self, request: ROIMaterializationTargetRequest) -> bool:
        return request.has_single_component_address

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        item = request.materialization_input.items[0]
        output_path = request.paths.primary_output_path()
        item_metadata = item.metadata
        archive = (
            ROIMaterializationArchiveIdentity(path=output_path)
            if item_metadata is None
            else ROIMaterializationArchiveIdentity.from_metadata(
                path=output_path,
                metadata=item_metadata,
            )
        )
        return (
            ROIMaterializationTarget(
                archive=archive,
                items=(item,),
            ),
        )

class ProjectedROIMaterializationTargetPolicy(CombinedROIMaterializationTargetPolicy):
    """Use one archive per runtime-slice-projected ROI plane."""

    strategy_key = "projected"

    def matches(self, request: ROIMaterializationTargetRequest) -> bool:
        return request.requires_projected_targeting

    def targets(
        self,
        request: ROIMaterializationTargetRequest,
    ) -> ROIMaterializationTargets:
        items = request.materialization_input.items
        request.validate_projected_targeting()
        reference_metadata = items[0].metadata
        reference_source_stem = request.source_stem_authority.required_source_stem(
            reference_metadata,
            request.artifact_filename_identity,
        )
        return tuple(
            ROIMaterializationTarget(
                archive=ROIMaterializationArchiveIdentity.from_metadata(
                    path=request.projected_path(
                        metadata=item.metadata,
                        reference_source_stem=reference_source_stem,
                        reference_metadata=reference_metadata,
                    ),
                    metadata=item.metadata,
                ),
                items=(item,),
            )
            for item in items
        )

def _coalesce_roi_materialization_targets(
    targets: ROIMaterializationTargets,
    *,
    common_source_identity: SourceImageIdentity | None = None,
) -> ROIMaterializationTargets:
    """Coalesce repeated ROI targets without allowing path identity conflicts."""
    targets_by_path: dict[str, ROIMaterializationTarget] = {}

    for target in targets:
        path = target.archive.path
        if path in targets_by_path:
            existing = targets_by_path[path]
            if (
                common_source_identity is not None
                and not existing.archive.compatible_with(target.archive)
            ):
                existing = existing.with_archive_source_identity(common_source_identity)
                target = target.with_archive_source_identity(common_source_identity)
            targets_by_path[path] = existing.merge_with(target)
            continue
        targets_by_path[path] = target

    coalesced = tuple(targets_by_path.values())
    if len(coalesced) != len(targets):
        logger.info(
            "ROI materialization coalesced %d target(s) into %d archive(s)",
            len(targets),
            len(coalesced),
        )
    return coalesced

def resolve_roi_materialization_targets(
    request: ROIMaterializationTargetRequest,
) -> ROIMaterializationTargets:
    """Resolve ROI archive targets through registered cardinality policies."""
    policy = MostDerivedContextStrategyMixin.for_context(
        request,
        error_subject="ROI materialization target",
    )
    targets = _coalesce_roi_materialization_targets(
        policy.targets(request),
        common_source_identity=request.artifact_source_identity,
    )
    if len(targets) > 1:
        logger.info(
            "ROI materialization split into %d addressable archive(s): %s",
            len(targets),
            [
                {
                    "path": target.archive.path,
                    "component_metadata": target.archive.source_component_metadata,
                }
                for target in targets
            ],
        )
    return targets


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

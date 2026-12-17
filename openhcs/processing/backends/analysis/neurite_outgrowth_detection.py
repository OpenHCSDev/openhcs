"""CellProfiler-backed body, neurite, and ownership detection stages."""

from __future__ import annotations

import numpy as np
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import (
    PresentObjectLabelIdsDomainDeclaration,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from scipy import ndimage as ndi
from skimage.measure import regionprops

from openhcs.processing.backends.analysis.metaxpress_utils import (
    local_background_response,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import (
    NeuriteAdmissionPlanes,
    _raw_processing_leaf,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_segmentation import (
    _cellprofiler_adaptive_window,
    _cellprofiler_foreground_image,
    _nuclear_supported_body_candidates,
    _relabel,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_settings import (
    CellProfilerNeuriteEngineProfileBase,
    MetaXpressCellBodySettings,
    MetaXpressOutgrowthSettings,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import (
    NeuriteAdmissionResult,
)
from openhcs.processing.backends.cellprofiler.enhancement.feature_enhancement import (
    enhance_or_suppress_features,
)
from openhcs.processing.backends.cellprofiler.segmentation.primary_objects_execution import (
    identify_primary_objects,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import (
    secondary_propagation_backend,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_execution import (
    identify_secondary_objects,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import (
    threshold,
)

_ENGINE_DEFAULTS = CellProfilerNeuriteEngineProfileBase()


def _detect_cell_body_candidates_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
) -> tuple[ObjectLabelValue, np.ndarray, np.ndarray, np.ndarray, float]:
    """Detect CP IPO candidates and apply the MetaXpress-owned body predicates."""

    maximum_width_px = settings.maximum_width_px(coordinate_scale)
    _, _, detected_payload, *_ = _raw_processing_leaf(identify_primary_objects)(
        _cellprofiler_foreground_image(image, bright_objects=bright_objects),
        **_ENGINE_DEFAULTS.compact_body_detection_kwargs(
            adaptive_window_size=_cellprofiler_adaptive_window(
                maximum_width_px,
                image.shape,
            ),
        ),
        threshold_correction_factor=settings.candidate_threshold_correction_factor,
    )
    detected_labels = object_label_dense_array(detected_payload, dtype=np.int32)
    response = local_background_response(
        image,
        object_width_px=maximum_width_px,
        bright_objects=bright_objects,
    )
    contract_candidates = settings.contract_candidates(
        detected_labels,
        response,
        coordinate_scale,
    )
    return (
        detected_payload,
        detected_labels,
        response,
        contract_candidates,
        maximum_width_px,
    )


def _finalize_cell_body_labels(
    detected_payload: ObjectLabelValue,
    detected_labels: np.ndarray,
    keep_mask: np.ndarray,
) -> ObjectLabelValue:
    filtered_labels = _relabel(detected_labels, keep_mask)
    return object_label_value_with_dense_labels(
        detected_payload,
        filtered_labels,
        domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
    )


def _identify_cell_bodies_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
) -> ObjectLabelValue:
    """Detect with CP IPO, then apply the MetaXpress-owned body predicates."""

    detected_payload, detected_labels, _response, contract_candidates, _max_w = (
        _detect_cell_body_candidates_cellprofiler(
            image,
            settings,
            coordinate_scale,
            bright_objects=bright_objects,
        )
    )
    return _finalize_cell_body_labels(
        detected_payload,
        detected_labels,
        contract_candidates.copy(),
    )


def _identify_nuclear_supported_cell_bodies_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
    nuclei_labels: np.ndarray,
) -> ObjectLabelValue:
    """Detect CP IPO body candidates and retain those supported by nuclear seeds."""

    (
        detected_payload,
        detected_labels,
        response,
        contract_candidates,
        maximum_width_px,
    ) = _detect_cell_body_candidates_cellprofiler(
        image,
        settings,
        coordinate_scale,
        bright_objects=bright_objects,
    )
    candidate_labels = np.where(
        contract_candidates[detected_labels],
        detected_labels,
        0,
    )
    nuclear_supported = _nuclear_supported_body_candidates(
        candidate_labels,
        response,
        nuclei_labels,
        maximum_width_px=maximum_width_px,
        intensity_threshold=settings.intensity_above_local_background,
    )
    keep = contract_candidates.copy()
    for label in np.flatnonzero(contract_candidates):
        keep[label] = label < nuclear_supported.size and nuclear_supported[label]
    return _finalize_cell_body_labels(detected_payload, detected_labels, keep)


def _identify_neurites_cellprofiler(
    image: np.ndarray,
    cell_body: MetaXpressCellBodySettings,
    settings: MetaXpressOutgrowthSettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
) -> NeuriteAdmissionResult:
    """Retain the original consumed evidence alongside detection results."""

    outgrowth_width_px = settings.maximum_width_px(coordinate_scale)
    body_width_px = cell_body.maximum_width_px(coordinate_scale)
    response = local_background_response(
        image,
        object_width_px=outgrowth_width_px,
        bright_objects=bright_objects,
    )
    local_support = response >= settings.intensity_above_local_background
    soma_attachment_response = local_background_response(
        image,
        object_width_px=body_width_px,
        bright_objects=bright_objects,
    )
    if not settings.enhance_neurites:
        return NeuriteAdmissionResult(
            local_support,
            NeuriteAdmissionPlanes(
                np.full(image.shape, np.nan, dtype=float),
                local_support,
                local_support,
                response,
                local_support,
                soma_attachment_response,
            ),
            outgrowth_width_px,
        )
    cp_image = _cellprofiler_foreground_image(
        image,
        bright_objects=bright_objects,
    )
    enhanced = _raw_processing_leaf(enhance_or_suppress_features)(
        cp_image,
        **_ENGINE_DEFAULTS.enhancement_kwargs(
            smoothing_value=max(0.5, 0.375 * outgrowth_width_px),
        ),
    )
    cp_mask_payload, _ = _raw_processing_leaf(threshold)(
        enhanced,
        **_ENGINE_DEFAULTS.threshold_kwargs(
            window_size=_cellprofiler_adaptive_window(body_width_px, image.shape),
            smoothing=max(0.0, 0.25 * outgrowth_width_px),
            correction_factor=settings.candidate_threshold_correction_factor,
        ),
    )
    cp_mask = np.asarray(cp_mask_payload.data) > 0
    threshold_support = cp_mask
    cp_mask = settings.for_settings_identify_neurites_cellprofiler(
        enhanced, cp_mask, body_width_px, image, outgrowth_width_px
    )
    outgrowth_mask = cp_mask & local_support
    return NeuriteAdmissionResult(
        outgrowth_mask,
        NeuriteAdmissionPlanes(
            np.asarray(enhanced),
            threshold_support,
            cp_mask,
            response,
            local_support,
            soma_attachment_response,
        ),
        outgrowth_width_px,
    )


def _propagate_secondary_cell_bodies(
    image: np.ndarray,
    primary_labels: ObjectLabelValue,
    *,
    body_width_px: float,
    bright_objects: bool,
) -> tuple[ObjectLabelValue, np.ndarray]:
    """Propagate secondary cell-body labels from primary seeds."""
    *_, unified_payload = _raw_processing_leaf(identify_secondary_objects)(
        _cellprofiler_foreground_image(image, bright_objects=bright_objects),
        primary_labels=primary_labels,
        **_ENGINE_DEFAULTS.secondary_kwargs(
            adaptive_window_size=_cellprofiler_adaptive_window(
                body_width_px,
                image.shape,
            ),
        ),
    )
    return unified_payload, object_label_dense_array(unified_payload, dtype=np.int32)


def _identify_cell_body_growth_regions_cellprofiler(
    image: np.ndarray,
    cell_body_payload: ObjectLabelValue,
    *,
    body_width_px: float,
    bright_objects: bool,
) -> np.ndarray:
    """Return cytoplasmic growth used to qualify nuclear cell-body candidates.

    This body eligibility test does not define neurite repair support.
    """
    _, labels = _propagate_secondary_cell_bodies(
        image,
        cell_body_payload,
        body_width_px=body_width_px,
        bright_objects=bright_objects,
    )
    return labels


def _propagate_neurite_owner_regions(
    admission: NeuriteAdmissionResult,
    cell_body_labels: np.ndarray,
    *,
    minimum_response: float,
) -> np.ndarray:
    """Propagate provisional soma identities through admitted shaft/root support.

    Local response alone admits background corridors that repair deliberately
    excludes. A territory reached through those corridors can cut an admitted
    shaft into labels with no connection to their own soma. Use the original
    admission and its bounded soma attachment contract for propagation too;
    rooted topology remains the stronger nominal ownership evidence.
    """

    response = np.asarray(admission.response, dtype=float)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if not response.shape == bodies.shape == admission.mask.shape:
        raise ValueError(
            "neurite admission and cell_body_labels must have the same shape"
        )
    if not np.isfinite(minimum_response) or minimum_response < 0:
        raise ValueError("minimum_response must be finite and >= 0")
    if not np.any(bodies):
        return np.zeros_like(bodies)
    attachments = admission.soma_attachment_labels(bodies, minimum_response)
    support = admission.mask | (attachments > 0) | (bodies > 0)
    return secondary_propagation_backend().propagate(
        response,
        bodies,
        support,
        _ENGINE_DEFAULTS.secondary_regularization_factor,
    )


def _derive_signal_cell_bodies(
    nuclear_seed_labels: np.ndarray,
    neurite_image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
    maximum_shaft_width_px: float,
) -> np.ndarray:
    """Fill soma signal near its nearest seed; qualify short-axis width afterward.

    A nucleus need not be central in its cytoplasm. The declared growth scale
    bounds distance from nuclear support, not distance from its centroid;
    imposing a centroid circle cuts supported soma lobes into false neurites.
    """

    seeds = np.asarray(nuclear_seed_labels, dtype=np.int32)
    if seeds.shape != neurite_image.shape:
        raise ValueError("nuclear seeds and neurite image must share a shape")
    maximum_width_px = settings.maximum_width_px(coordinate_scale)
    maximum_radius_px = maximum_width_px / 2.0
    minimum_area_px = settings.minimum_area_px(coordinate_scale)
    response = local_background_response(
        neurite_image,
        object_width_px=maximum_width_px,
        bright_objects=bright_objects,
    )
    body_foreground = response >= settings.intensity_above_local_background
    foreground_distance = ndi.distance_transform_edt(body_foreground)
    bodies = np.zeros(seeds.shape, dtype=np.int32)
    connectivity = np.ones((3, 3), dtype=bool)
    maximum_radius_margin = int(np.ceil(maximum_radius_px))
    for seed_region in regionprops(seeds):
        owner = int(seed_region.label)
        minimum_row, minimum_column, maximum_row, maximum_column = seed_region.bbox
        owner_slice = (
            slice(
                max(0, minimum_row - maximum_radius_margin),
                min(seeds.shape[0], maximum_row + maximum_radius_margin),
            ),
            slice(
                max(0, minimum_column - maximum_radius_margin),
                min(seeds.shape[1], maximum_column + maximum_radius_margin),
            ),
        )
        local_seeds = seeds[owner_slice]
        seed = local_seeds == owner
        seed_coordinates = np.argwhere(seed)
        seed_center = seed_coordinates.mean(axis=0)
        seed_centroid = tuple(
            int(np.clip(round(value), 0, seed.shape[axis] - 1))
            for axis, value in enumerate(seed_center)
        )
        local_foreground_width = (
            2.0 * float(foreground_distance[owner_slice][seed_centroid]) - 1.0
        )
        if local_foreground_width > maximum_width_px:
            continue
        distance_to_nearest_seed, nearest_seed_coordinates = ndi.distance_transform_edt(
            local_seeds == 0,
            return_indices=True,
        )
        nearest_seed = local_seeds[tuple(nearest_seed_coordinates)]
        local_body_foreground = body_foreground[owner_slice]
        rows, columns = np.ogrid[: seed.shape[0], : seed.shape[1]]
        distance_from_centroid_squared = (rows - seed_center[0]) ** 2 + (
            columns - seed_center[1]
        ) ** 2
        candidate = (
            (nearest_seed == owner)
            & (distance_to_nearest_seed <= maximum_radius_px)
            & local_body_foreground
        )
        components, component_count = ndi.label(candidate, structure=connectivity)
        if component_count == 0:
            continue
        overlapping_components = np.unique(components[seed])
        overlapping_components = overlapping_components[overlapping_components > 0]
        if not overlapping_components.size:
            continue
        component = min(
            (int(value) for value in overlapping_components),
            key=lambda value: (
                float(np.min(distance_from_centroid_squared[components == value])),
                value,
            ),
        )
        body = settings.separate_terminal_shafts(
            ndi.binary_fill_holes(components == component),
            seed,
            maximum_shaft_width_px,
        )
        if np.count_nonzero(body) < minimum_area_px:
            continue
        local_bodies = bodies[owner_slice]
        local_bodies[body] = owner

    # Hole filling and later seeds can change an admitted region's geometry and
    # response. Qualify the final masks through the same declared body contract
    # as compact and propagated bodies, including the independent lower-size
    # gate. Keep nuclear identities here; the caller owns dense relabelling.
    keep = settings.contract_candidates(bodies, response, coordinate_scale)
    return np.where(keep[bodies], bodies, 0).astype(np.int32, copy=False)

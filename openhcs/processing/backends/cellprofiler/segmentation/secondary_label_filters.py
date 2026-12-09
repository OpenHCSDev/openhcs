from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple, TypeAlias

import numpy as np

from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.util.numba_runtime import njit
from openhcs.interop.cellprofiler.object_label_variants import UneditedLabels
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy


@dataclass(frozen=True)
class SecondaryInputNormalization:
    """Normalize secondary-object image and primary-label inputs."""

    image: np.ndarray
    primary_labels: ObjectLabelValue

    def object_label_request(self) -> SourceImageObjectLabelBuildRequest:
        image = np.asarray(self.image)
        labels = object_label_dense_array(self.primary_labels, dtype=np.int32)
        unedited_labels = np.asarray(
            self.primary_labels.variant_data.labels_for_variant(UneditedLabels),
            dtype=np.int32,
        )
        if image.ndim != 2 or labels.ndim != 2 or unedited_labels.ndim != 2:
            raise ValueError(
                "IdentifySecondaryObjects requires runtime-projected 2-D image and label planes."
            )
        return SourceImageObjectLabelBuildRequest(
            image=image,
            labels=labels,
            variants={UneditedLabels: _secondary_seed_labels(labels, unedited_labels)},
        )


@dataclass(frozen=True)
class SecondaryObjectLabels:
    """CellProfiler object-container label variants for secondary objects."""

    segmented: np.ndarray
    unedited_segmented: np.ndarray
    small_removed_segmented: np.ndarray

    @classmethod
    def from_raw_labels(
        cls,
        labels: np.ndarray,
        *,
        fill_holes: bool,
        discard_edge_objects: bool,
        primary_labels: np.ndarray,
        morphology: MorphologyBackendStrategy,
    ) -> SecondaryObjectLabels:
        small_removed = labels
        if fill_holes and small_removed.max() > 0:
            small_removed = morphology.fill_labeled_holes(
                small_removed,
                mask=small_removed == 0,
            )
        segmented = _filter_labels(small_removed, primary_labels)
        if discard_edge_objects and segmented.max() > 0:
            segmented = _discard_edge_objects(segmented, morphology)
        segmented = segmented.astype(np.int32, copy=False)
        small_removed = small_removed.astype(np.int32, copy=False)
        return cls(
            segmented=segmented,
            unedited_segmented=small_removed,
            small_removed_segmented=small_removed,
        )

    @property
    def object_count(self) -> int:
        if not self.segmented.size:
            return 0
        return int(np.max(self.segmented))


def _secondary_seed_labels(
    final_labels: np.ndarray, unedited_labels: np.ndarray
) -> np.ndarray:
    """Match CellProfiler's secondary-object seed contract.

    CellProfiler seeds secondary segmentation from unedited primary labels, but
    removes rejected non-edge labels. Edge-touching rejected labels remain so
    they can constrain propagated secondary boundaries without becoming accepted
    parent objects.
    """
    labels_in = np.asarray(unedited_labels, dtype=np.int32).copy()
    if labels_in.size == 0 or labels_in.max() <= 0:
        return labels_in
    final = np.asarray(final_labels, dtype=np.int32)
    if final.shape != labels_in.shape:
        raise ValueError(
            "Secondary seed labels must share one explicitly aligned spatial "
            f"domain; got final={final.shape!r}, unedited={labels_in.shape!r}."
        )
    edge_labels = np.unique(
        np.concatenate(
            (labels_in[0, :], labels_in[-1, :], labels_in[:, 0], labels_in[:, -1])
        )
    )
    is_touching_lookup = np.zeros(int(labels_in.max()) + 1, dtype=bool)
    is_touching_lookup[edge_labels.astype(int)] = True
    return _secondary_seed_label_filter_numba(
        np.ascontiguousarray(labels_in, dtype=np.int32),
        np.ascontiguousarray(final, dtype=np.int32),
        is_touching_lookup,
    )


@njit(cache=True)
def _secondary_seed_label_filter_numba(
    unedited_labels: np.ndarray, final_labels: np.ndarray, is_touching_edge: np.ndarray
) -> np.ndarray:
    output = unedited_labels.copy()
    flat_unedited = unedited_labels.ravel()
    flat_final = final_labels.ravel()
    output_flat = output.ravel()
    for index in range(flat_unedited.size):
        unedited_label = int(flat_unedited[index])
        if (
            unedited_label > 0
            and not is_touching_edge[unedited_label]
            and int(flat_final[index]) == 0
        ):
            output_flat[index] = 0
    return output


def _filter_labels(labels_out: np.ndarray, primary_labels: np.ndarray) -> np.ndarray:
    """Keep secondary labels associated with accepted primary labels."""
    max_out = int(np.max(labels_out))
    if max_out <= 0:
        return labels_out.copy()
    if primary_labels.shape != labels_out.shape:
        raise ValueError(
            "Secondary and primary labels must share one explicitly aligned "
            f"spatial domain; got secondary={labels_out.shape!r}, "
            f"primary={primary_labels.shape!r}."
        )
    return _filter_labels_numba(
        np.ascontiguousarray(labels_out, dtype=np.int32),
        np.ascontiguousarray(primary_labels, dtype=np.int32),
        max_out,
    )


@njit(cache=True)
def _filter_labels_numba(
    labels_out: np.ndarray, aligned_primary: np.ndarray, max_out: int
) -> np.ndarray:
    lookup = np.zeros(max_out + 1, dtype=np.int32)
    labels_flat = labels_out.ravel()
    primary_flat = aligned_primary.ravel()
    for index in range(labels_flat.size):
        label = int(labels_flat[index])
        if label <= 0:
            continue
        primary_label = int(primary_flat[index])
        if primary_label > lookup[label]:
            lookup[label] = primary_label
    lookup[0] = 0
    filtered = np.empty(labels_out.shape, dtype=np.int32)
    filtered_flat = filtered.ravel()
    for index in range(labels_flat.size):
        filtered_flat[index] = lookup[int(labels_flat[index])]
    return filtered


def _discard_edge_objects(
    labels: np.ndarray, morphology: MorphologyBackendStrategy
) -> np.ndarray:
    edge_labels = np.unique(
        np.concatenate([labels[0, :], labels[-1, :], labels[:, 0], labels[:, -1]])
    )
    labels_out = labels.copy()
    for edge_label in edge_labels:
        if edge_label > 0:
            labels_out[labels_out == edge_label] = 0
    if labels_out.max() == 0:
        return labels_out
    relabeled, _count = morphology.relabel_sequential(labels_out)
    return relabeled.astype(np.int32, copy=False)


IdentifySecondaryObjectsOutput: TypeAlias = Tuple[
    np.ndarray,
    ColumnarRows,
    DirectedObjectRelationshipPayload,
    ObjectLabelValue,
]


IdentifySecondaryObjectsReplacementPrimaryOutput: TypeAlias = Tuple[
    np.ndarray,
    ColumnarRows,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    ObjectLabelValue,
    ObjectLabelValue,
]


@dataclass(frozen=True)
class IdentifySecondaryObjectsExecution:
    """Typed result shared by the two exact public output ABIs."""

    image: np.ndarray
    measurement_rows: ColumnarRows
    primary_secondary_relationship: DirectedObjectRelationshipPayload
    secondary_output: ObjectLabelValue


def _replacement_primary_output_from_relationship(
    image: np.ndarray,
    primary_labels: ObjectLabelValue,
    primary_secondary_relationship: DirectedObjectRelationshipPayload,
) -> ObjectLabelValue:
    """Return retained primary labels in the secondary object's ID domain."""

    primary_array = object_label_dense_array(primary_labels, dtype=np.int32)
    max_primary_id = int(np.max(primary_array)) if primary_array.size else 0
    secondary_id_by_primary_id = np.zeros(max_primary_id + 1, dtype=np.int32)
    for primary_id, secondary_id in zip(
        primary_secondary_relationship.source_ids,
        primary_secondary_relationship.target_ids,
        strict=True,
    ):
        if primary_id <= 0 or primary_id > max_primary_id or secondary_id <= 0:
            raise ValueError(
                "IdentifySecondaryObjects replacement-primary relationship contains "
                f"an invalid ID pair {(primary_id, secondary_id)!r}."
            )
        previous_secondary_id = int(secondary_id_by_primary_id[primary_id])
        if previous_secondary_id not in (0, secondary_id):
            raise ValueError(
                "IdentifySecondaryObjects replacement-primary relationship maps "
                f"primary object {primary_id} to multiple secondary objects."
            )
        secondary_id_by_primary_id[primary_id] = secondary_id

    replacement_labels = secondary_id_by_primary_id[primary_array]
    variants = primary_labels.variant_data
    declared_ids = tuple(dict.fromkeys(primary_secondary_relationship.target_ids))
    return SourceImageObjectLabelBuildRequest(
        image=image,
        labels=replacement_labels,
        variants=variants.variants,
        declared_object_ids=declared_ids,
        parent_image_source_voxel_spacing=(
            primary_labels.parent_image_source_voxel_spacing
        ),
    ).payload()

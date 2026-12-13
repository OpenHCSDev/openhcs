from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import ObjectRemovalStats
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy


class MaskObjectsOverlapHandling(Enum):
    """CellProfiler MaskObjects overlap handling mode."""

    MASK = "keep_overlapping_region"
    KEEP = "keep"
    REMOVE = "remove"
    REMOVE_PERCENTAGE = "remove_depending_on_overlap"


class MaskObjectsNumberingChoice(Enum):
    """CellProfiler MaskObjects output label numbering mode."""

    RENUMBER = "renumber"
    RETAIN = "retain"


@dataclass(frozen=True, kw_only=True)
class MaskObjectsStats(ObjectRemovalStats):
    """MaskObjects count summary for one runtime plane."""

    remaining_object_count: int


@dataclass(frozen=True)
class MaskObjectsPlaneResult:
    """MaskObjects result for one runtime plane."""

    labels: np.ndarray
    stats: MaskObjectsStats
    relationships: DirectedObjectRelationshipPayload


class MaskObjectsOverlapHandlingStrategy(
    EnumKeyedStrategyMixin[MaskObjectsOverlapHandling], ABC, metaclass=AutoRegisterMeta
):
    """Apply one MaskObjects overlap-handling policy to a label plane."""

    __enum_member_attr__ = "overlap_handling"
    overlap_handling: ClassVar[MaskObjectsOverlapHandling | None] = None

    @classmethod
    def for_choice(
        cls, overlap_handling: MaskObjectsOverlapHandling
    ) -> MaskObjectsOverlapHandlingStrategy:
        return cls.for_enum_member(overlap_handling)

    @abstractmethod
    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        """Return labels after applying the overlap policy."""


class MaskObjectsMaskOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.MASK

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        del label_image, nobjects, overlap_fraction
        return masked_labels * binary_mask.astype(masked_labels.dtype)


class MaskObjectsKeepOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.KEEP

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        del overlap_fraction
        import scipy.ndimage as ndi

        object_indices = np.arange(1, nobjects + 1, dtype=np.int32)
        pixel_counts = np.atleast_1d(
            ndi.sum(binary_mask.astype(np.float64), label_image, object_indices)
        )
        keep = pixel_counts > 0
        keep_lookup = np.concatenate([[False], keep])
        masked_labels[~keep_lookup[label_image]] = 0
        return masked_labels


class MaskObjectsRemoveOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.REMOVE

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        del overlap_fraction
        import scipy.ndimage as ndi

        object_indices = np.arange(1, nobjects + 1, dtype=np.int32)
        pixel_counts = np.atleast_1d(
            ndi.sum(binary_mask.astype(np.float64), label_image, object_indices)
        )
        total_pixels = np.atleast_1d(
            ndi.sum(
                np.ones(label_image.shape, dtype=np.float64),
                label_image,
                object_indices,
            )
        )
        keep = pixel_counts == total_pixels
        keep_lookup = np.concatenate([[False], keep])
        masked_labels[~keep_lookup[label_image]] = 0
        return masked_labels


class MaskObjectsRemovePercentageOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.REMOVE_PERCENTAGE

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        import scipy.ndimage as ndi

        object_indices = np.arange(1, nobjects + 1, dtype=np.int32)
        pixel_counts = np.atleast_1d(
            ndi.sum(binary_mask.astype(np.float64), label_image, object_indices)
        )
        total_pixels = np.atleast_1d(
            ndi.sum(
                np.ones(label_image.shape, dtype=np.float64),
                label_image,
                object_indices,
            )
        )
        with np.errstate(divide="ignore", invalid="ignore"):
            fractions = np.where(total_pixels > 0, pixel_counts / total_pixels, 0)
        keep = fractions >= overlap_fraction
        keep_lookup = np.concatenate([[False], keep])
        masked_labels[~keep_lookup[label_image]] = 0
        return masked_labels


class MaskObjectsNumberingStrategy(
    EnumKeyedStrategyMixin[MaskObjectsNumberingChoice], ABC, metaclass=AutoRegisterMeta
):
    """Apply one MaskObjects label-numbering policy."""

    __enum_member_attr__ = "numbering"
    numbering: ClassVar[MaskObjectsNumberingChoice | None] = None

    @classmethod
    def for_choice(
        cls, numbering: MaskObjectsNumberingChoice
    ) -> MaskObjectsNumberingStrategy:
        return cls.for_enum_member(numbering)

    @abstractmethod
    def apply(
        self, masked_labels: np.ndarray, *, nobjects: int
    ) -> tuple[np.ndarray, int]:
        """Return labels and remaining object count after numbering."""


class MaskObjectsRenumberStrategy(MaskObjectsNumberingStrategy):
    numbering = MaskObjectsNumberingChoice.RENUMBER

    def apply(
        self, masked_labels: np.ndarray, *, nobjects: int
    ) -> tuple[np.ndarray, int]:
        unique_labels = np.unique(masked_labels[masked_labels != 0])
        if len(unique_labels) == 0:
            return (masked_labels, 0)
        indexer = np.zeros(nobjects + 1, dtype=np.int32)
        indexer[unique_labels] = np.arange(1, len(unique_labels) + 1, dtype=np.int32)
        return (indexer[masked_labels], len(unique_labels))


class MaskObjectsRetainNumberingStrategy(MaskObjectsNumberingStrategy):
    numbering = MaskObjectsNumberingChoice.RETAIN

    def apply(
        self, masked_labels: np.ndarray, *, nobjects: int
    ) -> tuple[np.ndarray, int]:
        del nobjects
        return (masked_labels, len(np.unique(masked_labels[masked_labels != 0])))


@dataclass(frozen=True)
class MaskObjectsPlaneOperation:
    """CellProfiler MaskObjects semantics for one aligned object-label plane."""

    overlap_handling: MaskObjectsOverlapHandling
    overlap_fraction: float
    numbering: MaskObjectsNumberingChoice
    invert_mask: bool
    relationship_backend: ObjectRelationshipBackendStrategy

    def apply(
        self, label_image: object, mask: object, *, slice_index: int = 0
    ) -> MaskObjectsPlaneResult:
        (label_image, mask), adapters = SourceSpatialDomainAdapter.aligned_values(
            (label_image, mask)
        )
        label_adapter = adapters[0]
        label_image = np.asarray(label_image, dtype=np.int32)
        mask = np.asarray(mask)
        binary_mask = mask > 0 if mask.max() > 1 else mask.astype(bool)
        if self.invert_mask:
            binary_mask = ~binary_mask
        masked_labels = label_image.copy()
        nobjects = int(np.max(label_image))
        if nobjects == 0:
            return MaskObjectsPlaneResult(
                labels=(
                    label_adapter.extract_source_array(
                        masked_labels,
                        spatial_axes_yx=label_adapter.spatial_axes_yx,
                    )
                ),
                stats=MaskObjectsStats(
                    slice_index=slice_index,
                    original_object_count=0,
                    remaining_object_count=0,
                    objects_removed=0,
                ),
                relationships=DirectedObjectRelationshipPayload(
                    source_ids=(), target_ids=()
                ),
            )
        masked_labels = MaskObjectsOverlapHandlingStrategy.for_choice(
            self.overlap_handling
        ).apply(
            label_image,
            masked_labels,
            binary_mask,
            nobjects=nobjects,
            overlap_fraction=self.overlap_fraction,
        )
        masked_labels, remaining_count = MaskObjectsNumberingStrategy.for_choice(
            self.numbering
        ).apply(masked_labels, nobjects=nobjects)
        return MaskObjectsPlaneResult(
            labels=(
                label_adapter.extract_source_array(
                    masked_labels,
                    spatial_axes_yx=label_adapter.spatial_axes_yx,
                )
            ),
            stats=MaskObjectsStats(
                slice_index=slice_index,
                original_object_count=nobjects,
                remaining_object_count=remaining_count,
                objects_removed=nobjects - remaining_count,
            ),
            relationships=self.relationship_backend.parent_child_payload_from_labels(
                label_image, masked_labels
            ),
        )

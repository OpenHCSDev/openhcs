from __future__ import annotations

from collections.abc import Hashable, Mapping
from dataclasses import dataclass, field, replace
from enum import Enum
from typing import Annotated, ClassVar

import numpy as np
from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.payload_relations import (
    ImageOutputObjectRelation,
    ImageOutputSourceRelation,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_aggregation import DenseObjectLabelAggregation
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_image_values import (
    ImagePayload,
    ImagePayloadSliceProjector,
)
from arraypipe.payload.runtime_plane_projection import RuntimeSliceIndexedValue
from arraypipe.payload.runtime_tabular_values import StoredColumnsMixin

from arraypipe.artifacts.relations import ArtifactSpecRelation
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
    cellprofiler_enum_from_literal,
)
from openhcs.interop.cellprofiler.measurement_scope import CellProfilerMeasurementTargetScope
from openhcs.interop.cellprofiler.parser_models import ModuleSetting
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    RuntimeKwargsRecord,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    BackendProviderSelectionInput,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    ObjectLabelRangeFieldsMixin,
    SourceOutputImageNamesFieldsMixin,
)


@dataclass(frozen=True)
class ColocalizationThresholdMaskGroup(SourceOutputImageNamesFieldsMixin):
    """One saved threshold-mask group from the serialized module settings."""

    threshold_percent: float
    object_name: str | None = None

    def __post_init__(self) -> None:
        for field_name, value in (
            ("source_image_name", self.source_image_name),
            ("output_image_name", self.output_image_name),
        ):
            if not value.strip() or value != value.strip():
                raise ValueError(
                    f"ColocalizationThresholdMaskGroup.{field_name} must be a "
                    "normalized non-empty string."
                )
        if self.object_name is not None and (
            not self.object_name.strip() or self.object_name != self.object_name.strip()
        ):
            raise ValueError(
                "ColocalizationThresholdMaskGroup.object_name must be None or a "
                "normalized non-empty string."
            )

    def uses_objects_setting_value(self) -> str:
        """Return the serialized Yes/No setting for whether this group uses objects."""
        return "No" if self.object_name is None else "Yes"

    def object_setting_records(
        self, setting_name: str
    ) -> tuple[ModuleSetting, ...]:
        """Return the serialized object-name setting when this group uses objects."""
        return (
            ()
            if self.object_name is None
            else (ModuleSetting(setting_name, self.object_name),)
        )

    def for_group_active_artifact_bindings(self) -> bool:
        """Handle group presence for MeasureColocalizationModule.active_artifact_bindings."""
        return self.object_name is not None

    @classmethod
    def coerce_tuple(cls, raw: object) -> tuple[ColocalizationThresholdMaskGroup, ...]:
        """Validate a sequence of serialized threshold-mask groups."""
        if not isinstance(raw, (tuple, list)) or any(
            not isinstance(group, cls) for group in raw
        ):
            raise TypeError(
                "MeasureColocalization threshold_mask_groups must contain only "
                "ColocalizationThresholdMaskGroup values."
            )
        return tuple(raw)

    def for_group_artifact_output_relations(self, artifact_inputs: ArtifactSpecCollection, object_relation: tuple[ArtifactSpecRelation, ...]):
        """Handle group presence for MeasureColocalizationModule.artifact_output_relations."""
        if self.object_name is not None:
            object_source = artifact_inputs.require_by_name_and_artifact_type(self.object_name, ObjectLabelsArtifactType)
            return (ColocalizationThresholdMaskObjectRelation(source=object_source.ref()),)
        return object_relation


ColocalizationThresholdMaskGroupsInput = Annotated[
    tuple[ColocalizationThresholdMaskGroup, ...],
    (
        "Ordered retained-mask declarations; each names the source image, output "
        "image, threshold percentage, and optional object-label domain."
    ),
]


@dataclass(frozen=True)
class ColocalizationThresholdMaskSourceRelation(ImageOutputSourceRelation):
    """Declare the exact source image and threshold for a saved mask."""

    relation_key: ClassVar[str] = "colocalization_threshold_mask_source"

    threshold_percent: float


class ColocalizationThresholdMaskObjectRelation(ImageOutputObjectRelation):
    """Declare the optional object-label domain used to threshold one mask."""

    relation_key: ClassVar[str] = "colocalization_threshold_mask_object"


@dataclass(slots=True)
class _ThresholdMaskRelationCollector:
    sources: list[ColocalizationThresholdMaskSourceRelation] = field(default_factory=list)
    objects: list[ColocalizationThresholdMaskObjectRelation] = field(default_factory=list)


@dataclass(frozen=True)
class ColocalizationThresholdMaskRuntimeOutput(RuntimeSliceIndexedValue):
    """Runtime mask request in compiled image-output order."""

    group: ColocalizationThresholdMaskGroup
    source_channel_index: int
    object_labels: ObjectLabelValue | None = None

    def project_runtime_slice(
        self, slice_index: int
    ) -> ColocalizationThresholdMaskRuntimeOutput:
        """Project the optional object-label domain through its declared axis."""
        if self.object_labels is None:
            return self
        return replace(
            self, object_labels=self.object_labels.for_runtime_slice(slice_index)
        )

    def for_request_colocalization_threshold_mask(self, threshold_fraction, output, valid_mask, pixels) -> None:
        """Handle request presence for _colocalization_threshold_mask."""
        if self.object_labels is None:
            threshold = threshold_fraction * float(np.max(pixels[valid_mask]))
            output[valid_mask] = pixels[valid_mask] > threshold
        else:
            labels = object_label_dense_array(self.object_labels, dtype=np.int32)
            if labels.shape != pixels.shape:
                raise ValueError(f'MeasureColocalization saved-mask object labels must match the source image plane: {labels.shape!r} != {pixels.shape!r}.')
            for object_id in np.unique(labels[valid_mask & (labels > 0)]):
                object_mask = valid_mask & (labels == object_id)
                threshold = threshold_fraction * float(np.max(pixels[object_mask]))
                output[object_mask] = pixels[object_mask] >= threshold


class _ColocalizationThresholdMaskOutputsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound threshold-mask requests from exact output relations."""

    parameter_name = "threshold_mask_outputs"
    annotation_type = tuple[ColocalizationThresholdMaskRuntimeOutput, ...]
    parameter_default = ()


def _measure_colocalization_scope(
    value: str,
) -> CellProfilerMeasurementTargetScope:
    """Parse CellProfiler's colocalization target-scope literals."""

    return cellprofiler_enum_from_literal(
        CellProfilerMeasurementTargetScope,
        value,
        aliases={
            "across entire image": CellProfilerMeasurementTargetScope.IMAGE,
            "within objects": CellProfilerMeasurementTargetScope.OBJECT,
            "objects": CellProfilerMeasurementTargetScope.OBJECT,
        },
    )


class CostesMethod(CellProfilerLiteralEnumMixin, Enum):
    """Closed Costes thresholding modes shared by settings and execution."""

    FASTER = "faster"
    FAST = "fast"
    ACCURATE = "accurate"


ColocalizationDenseLabelProjectionIdentity = tuple[tuple[str, Hashable], ...]


@dataclass(slots=True)
class ColocalizationMeasurements:
    """Colocalization measurements between two channels."""

    slice_index: int
    correlation: float
    slope: float
    overlap: float
    k1: float
    k2: float
    manders_m1: float
    manders_m2: float
    rwc1: float
    rwc2: float
    costes_m1: float
    costes_m2: float
    costes_threshold_1: float
    costes_threshold_2: float


@dataclass(frozen=True)
class ColocalizationMeasurementOptions:
    """Metric switches shared by image- and object-scoped colocalization."""

    threshold_percent: float
    do_correlation: bool
    do_manders: bool
    do_rwc: bool
    do_overlap: bool
    do_costes: bool
    costes_method: CostesMethod
    scale_max: int
    unit_interval_intensity_scale: int | None = None
    costes_backend_provider: BackendProviderInput = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )

    def __post_init__(self) -> None:
        object.__setattr__(self, "costes_method", CostesMethod(self.costes_method))

    @classmethod
    def from_options(
        cls,
        *,
        threshold_percent: float,
        do_correlation: bool,
        do_manders: bool,
        do_rwc: bool,
        do_overlap: bool,
        do_costes: bool,
        costes_method: CostesMethod,
        scale_max: int,
        unit_interval_intensity_scale: int | None = None,
        costes_backend_provider: BackendProviderInput = (
            DEFAULT_CELLPROFILER_BACKEND_SELECTION
        ),
    ) -> ColocalizationMeasurementOptions:
        """Build colocalization metric switches from module options."""
        return cls(
            threshold_percent=threshold_percent,
            do_correlation=do_correlation,
            do_manders=do_manders,
            do_rwc=do_rwc,
            do_overlap=do_overlap,
            do_costes=do_costes,
            costes_method=costes_method,
            scale_max=scale_max,
            unit_interval_intensity_scale=unit_interval_intensity_scale,
            costes_backend_provider=costes_backend_provider,
        )


@dataclass(frozen=True)
class ColocalizationCostesThresholds:
    """Precomputed Costes thresholds for one resolved image source pair."""

    first: float
    second: float

    @classmethod
    def from_thresholds(
        cls, first: float, second: float
    ) -> ColocalizationCostesThresholds:
        return cls(first=float(first), second=float(second))


@dataclass(frozen=True, kw_only=True)
class ChannelPairFields:
    """Shared ordered channel-index pair for colocalization requests and cache keys."""

    __slots__ = ()

    channel_1: int
    channel_2: int


@dataclass(frozen=True)
class ColocalizationImagePairCacheKey(ChannelPairFields):
    """Batch-local identity for one resolved colocalization image pair."""

    image_payload_id: int
    image_data_id: int


@dataclass(frozen=True)
class ColocalizationObjectLabelCacheKey:
    """Batch-local identity for labels projected into one image-pair mask."""

    label_identity: ColocalizationDenseLabelProjectionIdentity | None
    label_data_id: int
    label_shape: tuple[int, ...]
    label_dtype: str
    pair_valid_mask_id: int
    measurement_shape: tuple[int, ...] | None
    slice_index: int

    @classmethod
    def from_dense_label_payload(
        cls,
        label_payload: object,
        label_array: np.ndarray,
        pair_valid_mask: np.ndarray | None,
        *,
        measurement_shape: tuple[int, ...] | None,
        slice_index: int = 0,
    ) -> ColocalizationObjectLabelCacheKey:
        label_identity = (
            label_payload.object_label_dense_projection_identity()
            if isinstance(label_payload, ObjectLabelValue)
            else None
        )
        return cls(
            label_identity=label_identity,
            label_data_id=0 if label_identity is not None else id(label_array),
            label_shape=tuple(label_array.shape),
            label_dtype=np.dtype(label_array.dtype).str,
            pair_valid_mask_id=id(pair_valid_mask),
            measurement_shape=measurement_shape,
            slice_index=int(slice_index),
        )


@dataclass(frozen=True, kw_only=True)
class ColocalizationCostesParamsMixin:
    """Shared Costes method and histogram scale parameters."""

    method: CostesMethod
    scale_max: int


@dataclass(frozen=True, kw_only=True)
class ColocalizationFullPairPixelsMixin:
    """Shared full-image paired pixel vectors for colocalization."""

    full_first_pixels: np.ndarray
    full_second_pixels: np.ndarray


@dataclass(frozen=True, kw_only=True)
class ColocalizationObjectLabelArraysMixin:
    """Shared dense masked object labels and per-object pixel counts."""

    object_labels: np.ndarray
    object_counts: np.ndarray


@dataclass(frozen=True, kw_only=True)
class ColocalizationCostesThresholdCacheKey(ColocalizationCostesParamsMixin):
    """Exact selected-pixel content and algorithm identity for Costes thresholds."""

    pair_digest: bytes
    backend_provider: BackendProviderSelectionInput


@dataclass(frozen=True, slots=True)
class ColocalizationImageSource:
    """Bind one ImagePayload for pixel extraction, float conversion, and masking."""

    payload: ImagePayload

    @classmethod
    def of(cls, image: object) -> ColocalizationImageSource:
        return cls(ImagePayload.of(image))

    def measurement_pixels(self) -> np.ndarray:
        """Return stacked image pixels for colocalization measurement."""
        return np.asarray(self.payload.stacked_measurement_pixels())

    def cellprofiler_float_pixels(self) -> np.ndarray:
        """Return image pixels in CellProfiler's native float image domain."""
        return np.asarray(self.measurement_pixels(), dtype=np.float32)

    def valid_mask(
        self, image_data: np.ndarray, channel_1: int, channel_2: int
    ) -> np.ndarray | None:
        """Return CellProfiler-style valid pixels for a two-image measurement."""
        first_pixels = image_data[channel_1]
        second_pixels = image_data[channel_2]
        mask = self.payload.mask
        if mask is None:
            if bool(np.all(np.isfinite(first_pixels))) and bool(
                np.all(np.isfinite(second_pixels))
            ):
                return None
            return np.isfinite(first_pixels) & np.isfinite(second_pixels)
        valid = np.isfinite(first_pixels) & np.isfinite(second_pixels)
        metadata = self.payload.metadata
        metadata.plane_axis.require_leading_data(
            "MeasureColocalization masked image pairs require a declared "
            "image plane axis."
        )
        projector = ImagePayloadSliceProjector(
            mask=mask,
            metadata=metadata,
        )
        first_mask = projector.mask_for_slice(first_pixels, channel_1)
        second_mask = projector.mask_for_slice(second_pixels, channel_2)
        if first_mask is None or second_mask is None:
            raise AssertionError(
                "Masked image plane projection must preserve its mask."
            )
        resolved_valid = (
            valid
            & np.asarray(first_mask, dtype=bool)
            & np.asarray(second_mask, dtype=bool)
        )
        if bool(np.all(resolved_valid)):
            return None
        return resolved_valid

    def pair_context(
        self, *, channel_1: int, channel_2: int
    ) -> ColocalizationImagePairContext:
        image_data = self.measurement_pixels()
        image_float = np.asarray(image_data, dtype=np.float32)
        first_image = image_float[channel_1]
        second_image = image_float[channel_2]
        pair_valid_mask = self.valid_mask(image_float, channel_1, channel_2)
        if pair_valid_mask is None:
            full_first_pixels = first_image.ravel()
            full_second_pixels = second_image.ravel()
        else:
            full_first_pixels = first_image[pair_valid_mask]
            full_second_pixels = second_image[pair_valid_mask]
        return ColocalizationImagePairContext(
            image_data=image_data,
            image_float=image_float,
            first_image=first_image,
            second_image=second_image,
            pair_valid_mask=pair_valid_mask,
            full_first_pixels=full_first_pixels,
            full_second_pixels=full_second_pixels,
        )


@dataclass(frozen=True, kw_only=True)
class ColocalizationImagePairContext(ColocalizationFullPairPixelsMixin):
    """Resolved image-pair pixels shared by batched object colocalization calls."""

    image_data: np.ndarray
    image_float: np.ndarray
    first_image: np.ndarray
    second_image: np.ndarray
    pair_valid_mask: np.ndarray | None

    @classmethod
    def from_request(
        cls, image: object, *, channel_1: int, channel_2: int
    ) -> ColocalizationImagePairContext:
        return ColocalizationImageSource.of(image).pair_context(
            channel_1=channel_1, channel_2=channel_2
        )

    @property
    def measurement_shape(self) -> tuple[int, ...]:
        return tuple(self.first_image.shape)

    def intersect_valid_mask(self, object_mask: np.ndarray) -> np.ndarray:
        """Validate shape against this image pair and intersect its valid mask."""
        if self.pair_valid_mask is None:
            return object_mask
        if self.pair_valid_mask.shape != object_mask.shape:
            raise ValueError(
                "MeasureColocalization valid mask and projected labels must share "
                f"a shape; got mask {self.pair_valid_mask.shape!r} and labels "
                f"{object_mask.shape!r}."
            )
        return object_mask & self.pair_valid_mask


@dataclass(frozen=True, kw_only=True)
class ColocalizationObjectLabelContext(
    ObjectLabelRangeFieldsMixin,
    ColocalizationObjectLabelArraysMixin,
):
    """Resolved object-label reductions shared by batched image-pair calls."""

    max_label: int
    object_mask: np.ndarray
    slice_index: int = 0

    @classmethod
    def from_labels(
        cls,
        labels: ObjectLabelValue,
        *,
        image_pair: ColocalizationImagePairContext,
        slice_index: int = 0,
    ) -> ColocalizationObjectLabelContext:
        return cls.from_dense_labels(
            object_label_dense_array(labels, dtype=np.int32),
            image_pair=image_pair,
            slice_index=slice_index,
        )

    @classmethod
    def from_dense_labels(
        cls,
        label_array: np.ndarray,
        *,
        image_pair: ColocalizationImagePairContext,
        slice_index: int = 0,
    ) -> ColocalizationObjectLabelContext:
        """Build reductions from an already-resolved dense label array."""
        label_array = np.asarray(label_array, dtype=np.int32)
        if label_array.ndim != 2:
            raise ValueError(
                "MeasureColocalization object labels must be projected to one "
                f"2-D plane, got shape {label_array.shape!r}."
            )
        measurement_shape = image_pair.measurement_shape
        if tuple(label_array.shape) != measurement_shape:
            raise ValueError(
                "MeasureColocalization projected labels must match the image-pair "
                f"spatial domain; got labels {label_array.shape!r} and image "
                f"{measurement_shape!r}."
            )
        max_label = int(np.max(label_array)) if label_array.size else 0
        label_range = np.arange(1, max_label + 1, dtype=np.int32)
        object_mask = image_pair.intersect_valid_mask(label_array > 0)
        object_labels = label_array[object_mask].astype(np.int32, copy=False)
        aggregation = DenseObjectLabelAggregation(
            labels=object_labels, object_count=max_label
        )
        return cls(
            labels=label_array,
            max_label=max_label,
            label_range=label_range,
            object_mask=object_mask,
            object_labels=object_labels,
            object_counts=aggregation.counts(),
            slice_index=int(slice_index),
        )


@dataclass(frozen=True)
class ImageImageDataMixin(ChannelPairFields):
    """Shared image, image_data, channel_1, channel_2 declarations."""

    image: object
    image_data: np.ndarray


@dataclass(frozen=True)
class ObjectColocalizationRankCacheKey:
    """Batch-local identity for one object-label/channel rank vector."""

    labels_id: int
    image_data_id: int
    channel_index: int
    scale_max: int
    unit_interval_intensity_scale: int | None


@dataclass(frozen=True, kw_only=True)
class SliceIndexColumnsMixin(StoredColumnsMixin):
    """Shared slice_index, _columns, columns declarations."""

    __slots__ = ()

    slice_index: int = 0
    _columns: Mapping[str, np.ndarray] = field(init=False, repr=False, compare=False)


@dataclass(frozen=True)
class _CostesBatchKwargs(RuntimeKwargsRecord):
    costes_method: CostesMethod | str = CostesMethod.FASTER
    do_costes: bool = True
    channel_1: int = 0
    channel_2: int = 1
    scale_max: int | None = None
    costes_backend_provider: BackendProviderInput | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "do_costes", bool(self.do_costes))
        object.__setattr__(self, "channel_1", int(self.channel_1))
        object.__setattr__(self, "channel_2", int(self.channel_2))

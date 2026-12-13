from __future__ import annotations

import hashlib
from dataclasses import dataclass

import numpy as np
from arraypipe.callable.runtime_batch_contracts import RuntimeBatchInvocationRequest
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.image_mask_domain import image_intensity_scale_for_dtype
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_plane_projection import RuntimeSliceInvariantValue

from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_backend import costes_backend
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationCostesParamsMixin,
    ColocalizationCostesThresholdCacheKey,
    ColocalizationCostesThresholds,
    ColocalizationImagePairCacheKey,
    ColocalizationImagePairContext,
    ColocalizationObjectLabelCacheKey,
    ColocalizationObjectLabelContext,
    CostesMethod,
    ImageImageDataMixin,
    _CostesBatchKwargs,
)
from openhcs.processing.backends.cellprofiler.shared._backend import BackendProviderInput


@dataclass(frozen=True, kw_only=True)
class ColocalizationCostesThresholdRequest(
    ImageImageDataMixin,
    ColocalizationCostesParamsMixin,
):
    """Resolved inputs needed to compute one image-pair Costes threshold."""

    backend_provider: BackendProviderInput | None
    image_pair_context: ColocalizationImagePairContext | None = None

    @property
    def cache_key(self) -> ColocalizationCostesThresholdCacheKey:
        """Fingerprint the exact selected pixels reused across object sets."""
        pair = self.image_pair_context
        if pair is None:
            pair = ColocalizationImagePairContext.from_request(
                self.image, channel_1=self.channel_1, channel_2=self.channel_2
            )
        digest = hashlib.blake2b(digest_size=32)
        for pixels in (pair.full_first_pixels, pair.full_second_pixels):
            array = np.ascontiguousarray(pixels)
            digest.update(array.dtype.str.encode("ascii"))
            digest.update(repr(array.shape).encode("ascii"))
            digest.update(array.tobytes())
        return ColocalizationCostesThresholdCacheKey(
            pair_digest=digest.digest(),
            method=self.method,
            scale_max=self.scale_max,
            backend_provider=self.backend_provider,
        )

    @staticmethod
    def inferred_scale_max_for_image_pair(
        image: object,
        image_data: np.ndarray,
        channel_1: int,
        channel_2: int,
    ) -> int:
        """Infer Costes scale from image metadata, with dtype fallback."""
        metadata = image.metadata
        metadata_scales = tuple(
            scale
            for scale in (
                metadata.intensity_scale_for_source_plane(channel_1),
                metadata.intensity_scale_for_source_plane(channel_2),
            )
            if scale is not None and scale > 0
        )
        if metadata_scales:
            return round(max(metadata_scales))
        dtype_scale = image_intensity_scale_for_dtype(np.asarray(image_data).dtype)
        if dtype_scale is not None and dtype_scale > 0:
            return round(dtype_scale)
        return 255

    @classmethod
    def from_batch_request(
        cls,
        request: RuntimeBatchInvocationRequest,
        image_pair_context: ColocalizationImagePairContext | None = None,
    ) -> ColocalizationCostesThresholdRequest | None:
        """Build a Costes request from runtime invocation metadata."""
        kwargs = request.kwargs
        _decoded_kwargs = _CostesBatchKwargs.from_mapping(kwargs)
        if not _decoded_kwargs.do_costes:
            return None
        image_data = (
            image_pair_context.image_data
            if image_pair_context is not None
            else request.image.data
        )
        channel_1 = _decoded_kwargs.channel_1
        channel_2 = _decoded_kwargs.channel_2
        raw_scale_max = kwargs.get("scale_max")
        return cls(
            image=request.image,
            image_data=image_data,
            channel_1=channel_1,
            channel_2=channel_2,
            method=CostesMethod(_decoded_kwargs.costes_method),
            scale_max=(
                int(raw_scale_max)
                if raw_scale_max is not None
                else cls.inferred_scale_max_for_image_pair(
                    request.image, image_data, channel_1, channel_2
                )
            ),
            backend_provider=_decoded_kwargs.costes_backend_provider,
            image_pair_context=image_pair_context,
        )

    def thresholds(self) -> ColocalizationCostesThresholds:
        """Compute Costes thresholds for this resolved image source pair."""
        if self.image_pair_context is None:
            image_pair_context = ColocalizationImagePairContext.from_request(
                self.image, channel_1=self.channel_1, channel_2=self.channel_2
            )
        else:
            image_pair_context = self.image_pair_context
        first_pixels = image_pair_context.full_first_pixels
        second_pixels = image_pair_context.full_second_pixels
        if not first_pixels.size:
            return ColocalizationCostesThresholds.from_thresholds(0.0, 0.0)
        if self.method is CostesMethod.FASTER:
            first, second = costes_backend(
                backend_provider=self.backend_provider
            ).scaled_second_channel_costes(first_pixels, second_pixels, self.scale_max)
        else:
            first, second = costes_backend(
                backend_provider=self.backend_provider
            ).linear_costes(
                first_pixels,
                second_pixels,
                self.scale_max,
                self.method is CostesMethod.FAST,
            )
        return ColocalizationCostesThresholds.from_thresholds(first, second)


class ColocalizationCostesThresholdBatch(RuntimeSliceInvariantValue):
    """Costes threshold cache scoped to one runtime FunctionStep."""

    def __init__(self) -> None:
        self._thresholds: dict[
            ColocalizationCostesThresholdCacheKey, ColocalizationCostesThresholds
        ] = {}
        self._image_pairs: dict[
            ColocalizationImagePairCacheKey, ColocalizationImagePairContext
        ] = {}
        self._label_contexts: dict[
            ColocalizationObjectLabelCacheKey, ColocalizationObjectLabelContext
        ] = {}

    def resolve(
        self, request: ColocalizationCostesThresholdRequest
    ) -> ColocalizationCostesThresholds:
        """Compute once for each exact pixel pair and algorithm selection."""
        key = request.cache_key
        thresholds = self._thresholds.get(key)
        if thresholds is None:
            thresholds = request.thresholds()
            self._thresholds[key] = thresholds
        return thresholds

    def image_pair_context(
        self, request: RuntimeBatchInvocationRequest
    ) -> ColocalizationImagePairContext:
        """Return the batch-local resolved image-pair context."""
        kwargs = request.kwargs
        image_data = ImagePayload.of(request.image).data
        channel_1 = int(kwargs.get("channel_1", 0))
        channel_2 = int(kwargs.get("channel_2", 1))
        key = ColocalizationImagePairCacheKey(
            image_payload_id=id(request.image),
            image_data_id=id(image_data),
            channel_1=channel_1,
            channel_2=channel_2,
        )
        context = self._image_pairs.get(key)
        if context is None:
            context = ColocalizationImagePairContext.from_request(
                request.image, channel_1=channel_1, channel_2=channel_2
            )
            self._image_pairs[key] = context
        return context

    def object_label_context(
        self,
        request: RuntimeBatchInvocationRequest,
        image_pair_context: ColocalizationImagePairContext,
        *,
        slice_index: int = 0,
    ) -> ColocalizationObjectLabelContext:
        """Return the batch-local resolved object-label context."""
        label_payload = request.kwargs["labels"]
        if not isinstance(label_payload, ObjectLabelValue):
            raise TypeError(
                "MeasureColocalization batch labels must be an already-projected "
                f"ObjectLabelValue, got {type(label_payload).__name__}."
            )
        dense_label_array = object_label_dense_array(label_payload, dtype=np.int32)
        label_identity_payload = (
            request.handle_object_label_context(label_payload)
        )
        measurement_shape = tuple(image_pair_context.first_image.shape)
        key = ColocalizationObjectLabelCacheKey.from_dense_label_payload(
            label_identity_payload,
            dense_label_array,
            image_pair_context.pair_valid_mask,
            measurement_shape=measurement_shape,
            slice_index=slice_index,
        )
        context = self._label_contexts.get(key)
        if context is None:
            context = ColocalizationObjectLabelContext.from_dense_labels(
                dense_label_array,
                image_pair=image_pair_context,
                slice_index=slice_index,
            )
            self._label_contexts[key] = context
        return context

    def request_kwargs(
        self, request: RuntimeBatchInvocationRequest
    ) -> dict[str, object]:
        """Prepare batch-local views and retain the step's threshold owner."""
        threshold_batch = request.kwargs.get("costes_threshold_batch")
        if threshold_batch is None:
            threshold_batch = self
        elif not isinstance(threshold_batch, ColocalizationCostesThresholdBatch):
            raise TypeError("Costes threshold batch must be a runtime cache instance.")
        image_pair_context = self.image_pair_context(request)
        object_label_context = self.object_label_context(
            request,
            image_pair_context,
        )
        threshold_request = ColocalizationCostesThresholdRequest.from_batch_request(
            request, image_pair_context
        )
        thresholds = None
        if threshold_request is not None:
            thresholds = threshold_batch.resolve(threshold_request)
        kwargs = {
            **request.kwargs,
            "image_pair_context": image_pair_context,
            "object_label_context": object_label_context,
        }
        if thresholds is not None:
            kwargs["costes_thresholds"] = thresholds
        return kwargs

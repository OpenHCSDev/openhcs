"""CellProfiler image intensity normalization semantics."""

from __future__ import annotations

import numpy as np
import numpy.typing as npt
from arraypipe.payload.runtime_image_values import ImagePayload


def attach_source_image_provenance(
    source_name: str,
    payload: object,
) -> ImagePayload:
    """Attach a derived source-image name onto one CellProfiler image payload."""

    image_payload = ImagePayload.of(payload)
    metadata = image_payload.metadata
    metadata = metadata.with_source_provenance(
        metadata.source_provenance.with_derived_source_image_names((source_name,))
    )
    return metadata.attach_to(image_payload)


def normalize_cellprofiler_image_payload(
    payload: object,
    *,
    dtype: npt.DTypeLike = np.float32,
    channel_index: int = 0,
) -> ImagePayload:
    """Return payload in native CellProfiler's float image intensity domain."""

    return ImagePayload.of(payload).normalize_intensity_payload(
        dtype=np.dtype(dtype), channel_index=channel_index,
    )

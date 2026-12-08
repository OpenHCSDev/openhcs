"""Image mask domain, unit-interval intensity metadata, and unowned value carrier."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np
from arraybridge import MemoryType, detect_memory_type

from openhcs.core.payload.runtime_array_values import (
    RuntimeArrayData,
    array_geometry,
    mask_array,
)
from openhcs.core.payload.runtime_plane_projection import (
    NoPlaneAxis,
    RuntimePlaneAxis,
    RuntimeSliceInvariantValue,
)
from openhcs.core.payload.runtime_slice_memory import stack_runtime_slices


@dataclass(frozen=True)
class ImageUnitIntervalIntensityMetadata:
    """Normalized analytical pixels, with optional exact quantization proof.

    An absent scale means arithmetic changed the quantization, not that current
    pixels reverted to acquisition codes. Absence of this record denotes the
    unnormalized source domain.
    """

    scale: int | None = None
    source_plane_scales: tuple[int | None, ...] = ()

    def scale_for_source_plane(self, plane_index: int) -> int | None:
        """Return one plane's proof, falling back to the scalar proof."""

        plane_scale = _tuple_value(self.source_plane_scales, plane_index)
        return self.scale if plane_scale is None else int(plane_scale)

    def for_source_plane(
        self, plane_index: int
    ) -> ImageUnitIntervalIntensityMetadata:
        """Project this proof to one source plane."""

        return type(self)(scale=self.scale_for_source_plane(plane_index))

    def for_source_planes(
        self,
        plane_indices: tuple[int, ...],
    ) -> ImageUnitIntervalIntensityMetadata:
        """Project per-plane proofs to an ordered source-plane subset."""

        return type(self)(
            scale=self.scale,
            source_plane_scales=_tuple_values_at_indices(
                self.source_plane_scales,
                plane_indices,
            ),
        )

    def without_source_planes(self) -> ImageUnitIntervalIntensityMetadata:
        """Discard per-plane proofs after removing their represented axis."""

        return type(self)(scale=self.scale)


@dataclass(frozen=True)
class UnownedRuntimeValue(RuntimeSliceInvariantValue):
    """A value no runtime family owns (a mapping, a list of rows, a scalar)."""

    value: Any

    @property
    def array_data(self) -> Any:
        return self.value

    def convert_for_invocation(
        self,
        *,
        source_memory_type: str,
        target_memory_type,
        target_device,
    ) -> object:
        del source_memory_type, target_memory_type, target_device
        return self.value


def image_intensity_scale_for_dtype(dtype: Any) -> float | None:
    """Return the conventional full-scale intensity for a pixel dtype."""
    normalized = np.dtype(dtype)
    if np.issubdtype(normalized, np.bool_):
        return 1.0
    if np.issubdtype(normalized, np.integer):
        return float(np.iinfo(normalized).max)
    return None


def _tuple_value(values: tuple[Any, ...], index: int) -> Any | None:
    if 0 <= index < len(values):
        return values[index]
    return None


def _tuple_values_at_indices(
    values: tuple[Any, ...],
    indices: tuple[int, ...],
) -> tuple[Any, ...]:
    """Project optional plane-specific tuple values without inventing records."""
    if not values:
        return ()
    return tuple(_tuple_value(values, index) for index in indices)


@dataclass(frozen=True)
class ImageMaskDomain:
    """Accepted mask shapes for an explicitly declared image data domain.

    A mask may omit every declared non-spatial axis (it then applies to each
    value along them); a source-binding stack may share one mask over the
    axes its spatial domain places.
    """

    data_shape: tuple[int, ...]
    declared_axes: tuple[int, ...] = ()
    plane_axis: type[RuntimePlaneAxis] = NoPlaneAxis
    placement_axes: tuple[int, ...] | None = None

    def __post_init__(self) -> None:
        data_shape = tuple(int(axis_size) for axis_size in self.data_shape)
        object.__setattr__(self, "data_shape", data_shape)
        declared_axes = tuple(sorted(int(axis) for axis in self.declared_axes))
        if any(axis < 0 or axis >= len(data_shape) for axis in declared_axes):
            raise ValueError(
                f"Image mask declared axes {declared_axes!r} are invalid for "
                f"shape {data_shape!r}."
            )
        object.__setattr__(self, "declared_axes", declared_axes)
        placement_axes = self.placement_axes
        if placement_axes is None:
            return
        if len(set(placement_axes)) != len(placement_axes) or any(
            axis < 0 or axis >= len(data_shape) for axis in placement_axes
        ):
            raise ValueError(
                "Image mask placement axes must be distinct data axes; "
                f"got {placement_axes!r} for shape {data_shape!r}."
            )

    def placement_shape(self) -> tuple[int, ...] | None:
        """Return the shared spatial mask shape along declared placement axes, if any."""
        if self.placement_axes is None:
            return None
        return tuple(self.data_shape[axis] for axis in self.placement_axes)

    @staticmethod
    def channel_axis_slice(
        value: Any,
        *,
        channel_axis: int,
        channel_index: int,
    ) -> Any:
        geometry = array_geometry(value)
        normalized_axis = channel_axis % geometry.ndim
        slices = [slice(None)] * geometry.ndim
        slices[normalized_axis] = slice(channel_index, channel_index + 1)
        return value[tuple(slices)]

    @classmethod
    def projected_channel_mask(
        cls,
        mask: Any,
        *,
        source_data: Any,
        channel_data: Any,
        channel_index: int,
        channel_axis: int,
    ) -> Any:
        candidate = mask_array(mask)
        candidate = MemoryType(detect_memory_type(candidate)).library.astype(candidate, bool)
        if candidate.shape != array_geometry(source_data).shape:
            return candidate
        channel_mask = cls.channel_axis_slice(
            candidate,
            channel_axis=channel_axis,
            channel_index=channel_index,
        )
        if array_geometry(channel_mask).shape == array_geometry(channel_data).shape:
            return channel_mask
        squeezed_mask = MemoryType(detect_memory_type(channel_mask)).library.reshape(
            channel_mask,
            tuple(
                size for axis, size in enumerate(channel_mask.shape)
                if axis != channel_axis % len(channel_mask.shape)
            ),
        )
        if array_geometry(squeezed_mask).shape == array_geometry(channel_data).shape:
            return squeezed_mask
        return channel_mask

    @property
    def shared_spatial_mask_shape(self) -> tuple[int, ...] | None:
        """Return a mask domain shared by declared source-binding planes."""
        return self.plane_axis.shared_spatial_mask_shape(self)

    @property
    def undeclared_shape(self) -> tuple[int, ...] | None:
        """Return the data shape without its declared axes, if any are declared."""
        if not self.declared_axes:
            return None
        return tuple(
            axis_size
            for axis, axis_size in enumerate(self.data_shape)
            if axis not in self.declared_axes
        )

    def accepts(self, mask_shape: tuple[int, ...]) -> bool:
        return mask_shape in self.valid_shapes()

    def valid_shapes(self) -> frozenset[tuple[int, ...]]:
        valid = {self.data_shape}
        if self.undeclared_shape is not None:
            valid.add(self.undeclared_shape)
        if self.shared_spatial_mask_shape is not None:
            valid.add(self.shared_spatial_mask_shape)
        return frozenset(valid)

    def default_mask_shape(self) -> tuple[int, ...]:
        """Return the mask shape this declared image domain uses by default."""
        if self.shared_spatial_mask_shape is not None:
            return self.shared_spatial_mask_shape
        if self.undeclared_shape is None:
            return self.data_shape
        return self.undeclared_shape

    def broadcast_to_data(self, mask: Any) -> Any:
        """Broadcast a valid mask across its declared non-spatial axes."""
        candidate = mask_array(mask)
        memory_type = MemoryType(detect_memory_type(candidate))
        candidate = memory_type.library.astype(candidate, bool)
        mask_shape = tuple(candidate.shape)
        if mask_shape == self.data_shape:
            return candidate
        if mask_shape == self.shared_spatial_mask_shape:
            if self.placement_axes is None:
                raise AssertionError("Shared spatial mask axes are missing.")
            broadcast_shape = [1] * len(self.data_shape)
            for mask_axis, data_axis in enumerate(self.placement_axes):
                broadcast_shape[data_axis] = mask_shape[mask_axis]
            return memory_type.library.broadcast_to(
                memory_type.library.reshape(candidate, tuple(broadcast_shape)),
                self.data_shape,
            )
        if self.undeclared_shape is None or mask_shape != self.undeclared_shape:
            raise ValueError(
                f"Mask shape {mask_shape!r} is not valid for image "
                f"shape {self.data_shape!r}."
            )
        broadcast_shape = list(mask_shape)
        for axis in self.declared_axes:
            broadcast_shape.insert(axis, 1)
        return memory_type.library.broadcast_to(
            memory_type.library.reshape(candidate, tuple(broadcast_shape)),
            self.data_shape,
        )


def _stack_image_payload_mask(
    image_payloads: Sequence[Any],
    stack: RuntimeArrayData,
    *,
    output_mask_domain: ImageMaskDomain | None = None,
) -> RuntimeArrayData | None:
    masks = tuple(payload.mask for payload in image_payloads)
    if not any(mask is not None for mask in masks):
        return None
    payloads = tuple(image_payloads)
    stack_shape = tuple(np.shape(stack))
    if stack_shape[:1] != (len(payloads),):
        raise ValueError(
            "Image payload stack mask composition requires output stack "
            f"axis length {len(payloads)}, got stack shape {stack_shape!r}."
        )
    output_slice_domains = tuple(
        stack[slice_index] for slice_index in range(len(payloads))
    )
    resolved_masks = tuple(
        payload.completed_mask_for_slice(slice_domain)
        for payload, slice_domain in zip(
            payloads,
            output_slice_domains,
            strict=True,
        )
    )
    stacked_mask_shape = (len(payloads), *tuple(np.shape(resolved_masks[0])))
    if output_mask_domain is not None and not output_mask_domain.accepts(
        stacked_mask_shape
    ):
        resolved_masks = tuple(
            payload.metadata
            .mask_domain(slice_domain)
            .broadcast_to_data(mask)
            for payload, slice_domain, mask in zip(
                payloads, output_slice_domains, resolved_masks, strict=True
            )
        )
    return stack_runtime_slices(
        resolved_masks,
        detect_memory_type(stack),
        MemoryType(detect_memory_type(stack)).library.device_of(stack),
    )

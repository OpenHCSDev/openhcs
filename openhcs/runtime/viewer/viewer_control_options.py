"""Base payload, state, dimension, and shape projection viewer control options."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import asdict, dataclass
from enum import Enum
from typing import Self, TypeAlias, TypeVar

import numpy as np
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata

ViewerPayloadAxisIndices: TypeAlias = tuple[int, ...] | dict[str, int]


ViewerShapePayloadValueT = TypeVar("ViewerShapePayloadValueT")


class ViewerShapePayloadProjection(str, Enum):
    """Declared shape-payload detail retained by a viewer projection."""

    projected_fields: tuple[ViewerWireField, ...] | None

    FULL = ("full", None)
    SUMMARY = (
        "summary",
        (ViewerWireField.TYPE, ViewerWireField.METADATA),
    )

    def __new__(
        cls,
        value: str,
        projected_fields: tuple[ViewerWireField, ...] | None,
    ) -> ViewerShapePayloadProjection:
        member = str.__new__(cls, value)
        member._value_ = value
        member.projected_fields = projected_fields
        return member

    def selected_items(
        self,
        payload: Mapping[object, ViewerShapePayloadValueT],
    ) -> tuple[tuple[object, ViewerShapePayloadValueT], ...]:
        if self.projected_fields is None:
            return tuple(payload.items())
        return tuple(
            (field.value, payload[field.value])
            for field in self.projected_fields
            if field.value in payload
        )


@dataclass(frozen=True)
class ViewerNativeDimensions:
    """Actual native readback; canvas_size is logical Qt (width, height)."""

    order: tuple[int, ...]
    ndisplay: int
    displayed_axes: tuple[str, ...]
    point: tuple[float, ...]
    camera_angles: tuple[float, float, float]
    canvas_size: tuple[int, int] | None

    def to_wire_mapping(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True, kw_only=True)
class SampleControlFields:
    """Shared route and array-value controls for viewer payload/sample requests."""

    route_key: str | None = None
    include_array_values: bool = False
    max_array_elements: int = 4096


@dataclass(frozen=True, kw_only=True)
class ViewerPayloadControlOptions(SampleControlFields):
    """Caller-declared payload selection and inspection controls."""

    axis_indices: ViewerPayloadAxisIndices | None = None
    array_slices: tuple[tuple[int, int], ...] | None = None
    include_shape_payloads: bool = True
    max_shape_payloads: int = 256

    def sample_axis_indices(
        self,
        data: np.ndarray,
    ) -> tuple[int, ...]:
        """Raw array slices retain their existing trailing-dimension contract."""
        return tuple(range(data.ndim - len(self.array_slices), data.ndim))

    def __post_init__(self) -> None:
        if self.route_key is not None and not self.route_key:
            raise ValueError("Viewer payload route_key must be a non-empty string.")
        if self.axis_indices is not None:
            self._validate_axis_indices(self.axis_indices)
        self._validate_nonnegative_int(
            self.max_array_elements,
            "max_array_elements",
        )
        if self.array_slices is not None:
            self._validate_array_slices(self.array_slices)
        self._validate_nonnegative_int(
            self.max_shape_payloads,
            "max_shape_payloads",
        )

    @classmethod
    def from_overrides(
        cls,
        *,
        route_key: str | None = None,
        axis_indices: tuple[int, ...] | Mapping[str, int] | None = None,
        include_array_values: bool | None = None,
        max_array_elements: int | None = None,
        array_slices: tuple[tuple[int, int], ...] | None = None,
        include_shape_payloads: bool | None = None,
        max_shape_payloads: int | None = None,
    ) -> Self:
        defaults = cls(array_slices=array_slices)
        return cls(
            route_key=route_key,
            axis_indices=(
                dict(axis_indices)
                if isinstance(axis_indices, Mapping)
                else axis_indices
            ),
            include_array_values=(
                defaults.include_array_values
                if include_array_values is None
                else include_array_values
            ),
            max_array_elements=(
                defaults.max_array_elements
                if max_array_elements is None
                else max_array_elements
            ),
            array_slices=array_slices,
            include_shape_payloads=(
                defaults.include_shape_payloads
                if include_shape_payloads is None
                else include_shape_payloads
            ),
            max_shape_payloads=(
                defaults.max_shape_payloads
                if max_shape_payloads is None
                else max_shape_payloads
            ),
        )

    @staticmethod
    def _validate_axis_indices(value: ViewerPayloadAxisIndices) -> None:
        if isinstance(value, tuple):
            for index in value:
                ViewerPayloadControlOptions._validate_nonnegative_int(
                    index,
                    "axis_indices",
                )
            return
        if not isinstance(value, Mapping):
            raise TypeError("Viewer payload axis_indices must be a tuple or mapping.")
        for axis_name, index in value.items():
            if not isinstance(axis_name, str) or not axis_name:
                raise ValueError(
                    "Viewer payload axis_indices keys must be non-empty strings."
                )
            ViewerPayloadControlOptions._validate_nonnegative_int(
                index,
                f"axis_indices[{axis_name!r}]",
            )

    @staticmethod
    def _validate_array_slices(value: tuple[tuple[int, int], ...]) -> None:
        if not isinstance(value, tuple):
            raise TypeError("Viewer payload array_slices must be a tuple.")
        for slice_pair in value:
            if not isinstance(slice_pair, tuple) or len(slice_pair) != 2:
                raise ValueError(
                    "Viewer payload array_slices entries require start and stop."
                )
            start, stop = slice_pair
            ViewerPayloadControlOptions._validate_nonnegative_int(
                start,
                "array_slices start",
            )
            ViewerPayloadControlOptions._validate_nonnegative_int(
                stop,
                "array_slices stop",
            )
            if stop < start:
                raise ValueError(
                    "Viewer payload array_slices stop must not precede start."
                )

    @staticmethod
    def _validate_nonnegative_int(value: object, field_name: str) -> None:
        if isinstance(value, bool) or not isinstance(value, int):
            raise TypeError(f"Viewer payload {field_name} must be an integer.")
        if value < 0:
            raise ValueError(f"Viewer payload {field_name} must be nonnegative.")

    def for_controls_array_value_sample(
        self,
        data: np.ndarray,
        image_metadata: ImagePayloadMetadata | None = None,
        removed_leading_axes: int = 0,
        source_data: np.ndarray | None = None,
    ):
        """Handle controls presence for NapariViewerPayloadProjection.array_value_sample."""
        if self.array_slices is None:
            return (data, {'slice_ranges': tuple(((0, int(axis_size)) for axis_size in data.shape))})
        axes = self._resolve_sample_axis_indices(
            data,
            image_metadata=image_metadata,
            source_data=data if source_data is None else source_data,
            removed_leading_axes=removed_leading_axes,
        )
        if len(self.array_slices) > data.ndim:
            sample = data.reshape((1,))[0:0] if data.ndim == 0 else data[tuple((slice(0, 0) for _ in data.shape))]
            return (sample, {'slice_ranges': (), 'requested_slice_ranges': self.array_slices, 'omitted_reason': 'slice_rank_exceeds_array_rank'})
        bounds_by_axis = dict(zip(axes, self.array_slices, strict=True))
        slices: list[slice] = []
        applied_ranges: list[tuple[int, int]] = []
        for axis_index, axis_size in enumerate(data.shape):
            start, stop = bounds_by_axis.get(axis_index, (0, int(axis_size)))
            bounded_start = min(start, int(axis_size))
            bounded_stop = min(stop, int(axis_size))
            slices.append(slice(bounded_start, bounded_stop))
            applied_ranges.append((bounded_start, bounded_stop))
        return (data[tuple(slices)], {'slice_ranges': tuple(applied_ranges), 'requested_slice_ranges': self.array_slices})

    def _resolve_sample_axis_indices(
        self,
        data: np.ndarray,
        *,
        image_metadata: ImagePayloadMetadata | None = None,
        source_data: np.ndarray,
        removed_leading_axes: int = 0,
    ) -> tuple[int, ...]:
        del image_metadata, source_data, removed_leading_axes
        return self.sample_axis_indices(data)


@dataclass(frozen=True, kw_only=True)
class ViewerStateControlOptions:
    """Formal state-inspection controls shared by agent and viewer runtimes."""

    route_key: str | None = None
    include_component_values: bool = True
    max_component_values_per_layer: int | None = None
    include_payload_summaries: bool = True
    max_payload_summaries_per_layer: int | None = None

    def __post_init__(self) -> None:
        if self.route_key is not None and not self.route_key:
            raise ValueError("Viewer state route_key must be a non-empty string.")
        self._validate_optional_limit(
            self.max_component_values_per_layer,
            "max_component_values_per_layer",
        )
        self._validate_optional_limit(
            self.max_payload_summaries_per_layer,
            "max_payload_summaries_per_layer",
        )

    @classmethod
    def from_overrides(
        cls,
        *,
        route_key: str | None = None,
        include_component_values: bool | None = None,
        max_component_values_per_layer: int | None = None,
        include_payload_summaries: bool | None = None,
        max_payload_summaries_per_layer: int | None = None,
    ) -> Self:
        defaults = cls()
        return cls(
            route_key=route_key,
            include_component_values=(
                defaults.include_component_values
                if include_component_values is None
                else include_component_values
            ),
            max_component_values_per_layer=max_component_values_per_layer,
            include_payload_summaries=(
                defaults.include_payload_summaries
                if include_payload_summaries is None
                else include_payload_summaries
            ),
            max_payload_summaries_per_layer=max_payload_summaries_per_layer,
        )

    @staticmethod
    def _validate_optional_limit(value: object, field_name: str) -> None:
        if value is None:
            return
        if isinstance(value, bool) or not isinstance(value, int):
            raise TypeError(f"Viewer state {field_name} must be an integer.")
        if value < 0:
            raise ValueError(f"Viewer state {field_name} must be nonnegative.")

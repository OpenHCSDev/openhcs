"""Nominal runtime-slice projection contracts."""

from __future__ import annotations
from openhcs.core.payload.runtime_plane_projection import NoPlaneAxis
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from enum import Enum
from typing import Any, TypeAlias, TypeVar

import numpy as np
import numpy.typing as npt
from arraybridge.decorators import DtypeConversionConfig

from openhcs.core.payload.runtime_array_values import RuntimeArrayData, is_array_payload
from openhcs.core.payload.runtime_image_values import RuntimeSliceProjectionDeclarationError


from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection, RuntimeSliceProjectableValue
from openhcs.core.payload.runtime_image_values import as_runtime_value


RuntimeProjectionPrimitive: TypeAlias = str | bytes | int | float | bool | None
RuntimeProjectionMapping: TypeAlias = Mapping[str, "RuntimeProjectionData"]
RuntimeProjectionSequence: TypeAlias = Sequence["RuntimeProjectionData"]
RuntimeProjectionDType: TypeAlias = npt.DTypeLike
RuntimeProjectionData: TypeAlias = (
    RuntimeArrayData
    | RuntimeSliceProjectableValue
    | DtypeConversionConfig
    | RuntimeProjectionPrimitive
    | Enum
    | RuntimeProjectionMapping
    | RuntimeProjectionSequence
)
ProjectionT = TypeVar("ProjectionT", bound=RuntimeProjectionData)


@dataclass(frozen=True)
class RuntimeProjectionPlaneMetadata:
    """Plane identity carried by one runtime-slice-projected payload item."""

    plane_indices: tuple[int, ...]
    plane_shape: tuple[int, ...]
    source_plane_indices: tuple[int, ...] = ()

    def __post_init__(self) -> None:
        if not self.plane_indices:
            raise ValueError(
                "RuntimeProjectionPlaneMetadata.plane_indices cannot be empty."
            )
        if len(self.plane_indices) != len(self.plane_shape):
            raise ValueError(
                "RuntimeProjectionPlaneMetadata plane index rank must match "
                "plane shape rank."
            )
        if any(index < 0 for index in self.plane_indices):
            raise ValueError(
                "RuntimeProjectionPlaneMetadata.plane_indices cannot be negative."
            )
        if any(size <= 0 for size in self.plane_shape):
            raise ValueError(
                "RuntimeProjectionPlaneMetadata.plane_shape values must be positive."
            )
        if any(
            index >= size for index, size in zip(self.plane_indices, self.plane_shape)
        ):
            raise ValueError(
                "RuntimeProjectionPlaneMetadata.plane_indices must be within "
                f"plane_shape, got {self.plane_indices!r} for {self.plane_shape!r}."
            )
        if any(index < 0 for index in self.source_plane_indices):
            raise ValueError(
                "RuntimeProjectionPlaneMetadata.source_plane_indices cannot be negative."
            )

    @property
    def carries_source_plane_identity(self) -> bool:
        """Return whether the projected plane already selected source identity."""
        return bool(self.source_plane_indices)


@dataclass(frozen=True)
class RuntimeProjectedPayloadItem:
    """One runtime payload projected into an execution-addressable value."""

    value: RuntimeProjectionData
    source_description: str
    runtime_plane_metadata: RuntimeProjectionPlaneMetadata | None = None

    @property
    def data(self) -> RuntimeProjectionData:
        return as_runtime_value(self.value).array_data

    @property
    def metadata(self) -> ImagePayloadMetadata:
        """Image metadata of the item; items of non-image kinds carry none."""
        return as_runtime_value(self.value).image_metadata

    @property
    def source_component_metadata(self) -> SourceComponentMetadata | None:
        return self.metadata.source_component_metadata

    def require_source_component_metadata(self) -> SourceComponentMetadata:
        metadata = self.source_component_metadata
        if metadata is None:
            raise ValueError(
                "Runtime payload projection requires source component metadata "
                f"for {self.source_description}."
            )
        return metadata


class RuntimeSliceProjection:
    """Runtime-slice projection at the boundary between owned and foreign values.

    Owned runtime values answer through ``RuntimeSliceProjectableValue``.
    Tuples and lists project item by item; other foreign values (arrays,
    mappings, primitives, enums) carry no runtime-slice axis.
    """

    FOREIGN_VALUE_TYPES: tuple[type, ...] = (
        np.ndarray,
        Mapping,
        str,
        bytes,
        bytearray,
        int,
        float,
        Enum,
        DtypeConversionConfig,
        type(None),
    )

    @classmethod
    def require_foreign_value(cls, value: RuntimeProjectionData) -> None:
        """Reject an owned-looking value that declares no slice behaviour."""
        if isinstance(value, cls.FOREIGN_VALUE_TYPES) or is_array_payload(value):
            return
        raise RuntimeSliceProjectionDeclarationError(
            "Runtime-slice projection has no declaration for "
            f"{type(value).__name__}; owned runtime values must implement "
            "RuntimeSliceProjectableValue."
        )

    @classmethod
    def full_stack_value(cls, value: RuntimeProjectionData) -> RuntimeProjectionData:
        """Materialize declared alignment; preserve opaque whole-stack arguments."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.full_stack_value()
        return value

    @classmethod
    def full_stack_kwargs(
        cls, kwargs: Mapping[str, RuntimeProjectionData]
    ) -> dict[str, RuntimeProjectionData]:
        return {name: cls.full_stack_value(value) for name, value in kwargs.items()}

    @classmethod
    def aligned_value(
        cls,
        value: RuntimeProjectionData,
        resolver,
    ) -> RuntimeProjectionData:
        """Bind one value beside one slice of an aligned image stack."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.aligned_value(resolver)
        if isinstance(value, tuple):
            return tuple(resolver.resolve(item) for item in value)
        return value

    @classmethod
    def declared_plane_axis(cls, value: RuntimeProjectionData) -> type[RuntimePlaneAxis]:
        """Return the leading plane axis a value declares; foreign values declare none."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.declared_plane_axis
        return NoPlaneAxis

    @classmethod
    def alignment_slices(cls, value: RuntimeProjectionData) -> tuple[Any, ...]:
        """Return a value split into the slices of an aligned invocation."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.alignment_slices()
        return (value,)

    @classmethod
    def stored_slices(cls, value: RuntimeProjectionData) -> tuple[Any, ...]:
        """Return the members a value stores separately; a foreign value is one."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.stored_slices()
        return (value,)

    @classmethod
    def unwrap_aligned_runtime_values(
        cls, value: RuntimeProjectionData, artifact_type: Any
    ) -> Any:
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.unwrap_aligned_runtime_values(artifact_type)
        return value

    @classmethod
    def normalize_output_plan_payload(
        cls, value: RuntimeProjectionData, kind: Any, plan: Any, *, axis_id: str
    ) -> Any:
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.normalize_output_plan_payload(kind, plan, axis_id=axis_id)
        return value

    @classmethod
    def bind_compiled_object_label_name(
        cls, value: RuntimeProjectionData, kind: Any, name: str
    ) -> Any:
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.bind_compiled_object_label_name(kind, name)
        return kind._bind_compiled_name(name, value)

    @classmethod
    def require_preserved_context_for_value(
        cls,
        value: RuntimeProjectionData,
    ) -> RuntimePlaneAxisValueProjection:
        payload_projection = cls.preserved_context_for_value(value)
        if payload_projection is None:
            raise ValueError(
                "Runtime-slice image metadata requires a payload with the same "
                "nominal leading axis."
            )
        return payload_projection

    @classmethod
    def contextualized_output(
        cls,
        kind: Any,
        value: RuntimeProjectionData,
        source: object,
        target: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> object:
        """Contextualize a returned value as ``kind``'s output; foreign values are plain."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.contextualized_output(kind, source, target, plane_projection)
        return kind.contextualize_value(source, value, target, plane_projection)

    @classmethod
    def output_slices(cls, value: RuntimeProjectionData) -> tuple[Any, ...]:
        """Return the scalar values one output value publishes."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.output_slices()
        return (value,)

    @classmethod
    def preserved_context_for_value(
        cls,
        value: RuntimeProjectionData,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return the preserved runtime-slice coordinate declared by ``value``."""
        slice_count = cls.slice_count_from_values((value,))
        if slice_count is None:
            return None
        return RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis,
            axis_size=slice_count,
        )

    @classmethod
    def value_for_singleton_slice(
        cls,
        value: RuntimeProjectionData,
        *,
        source_description: str,
    ) -> RuntimeProjectionData:
        """Consume one payload-declared singleton runtime-slice axis."""

        projection = cls.preserved_context_for_value(value)
        if projection is None:
            raise RuntimeSliceProjectionDeclarationError(
                f"{source_description} has no declared runtime-slice axis."
            )
        if projection.axis_size != 1:
            raise ValueError(
                f"{source_description} must declare exactly one runtime slice "
                f"before its axis can be consumed, got {projection.axis_size}."
            )
        return cls.value_for_slice(value, projection.selected_plane(0))

    @classmethod
    def context_for_value(
        cls,
        value: RuntimeProjectionData,
        *,
        slice_index: int,
        slice_count: int | None = None,
    ) -> RuntimePlaneAxisValueProjection | None:
        effective_slice_count = (
            slice_count
            if slice_count is not None
            else cls.slice_count_from_values((value,))
        )
        if effective_slice_count is None:
            return None
        return RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=slice_index,
            axis_size=effective_slice_count,
        )

    @classmethod
    def value_for_slice(
        cls,
        value: RuntimeProjectionData,
        context: RuntimePlaneAxisValueProjection,
    ) -> RuntimeProjectionData:
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.value_for_slice(context)
        if isinstance(value, (tuple, list)):
            projected = [cls.value_for_slice(item, context) for item in value]
            return tuple(projected) if isinstance(value, tuple) else projected
        cls.require_foreign_value(value)
        return value

    @classmethod
    def identity_projected_value(
        cls,
        value: RuntimeProjectionData,
        context: RuntimePlaneAxisValueProjection,
    ) -> RuntimeProjectionData:
        """Project execution-slice identity recursively through nested outputs."""
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.identity_projected_value(context)
        if not isinstance(value, (tuple, list)):
            cls.require_foreign_value(value)
            return value
        projected_items = tuple(
            cls.identity_projected_value(item, context) for item in value
        )
        if all(
            projected_item is item
            for projected_item, item in zip(projected_items, value, strict=True)
        ):
            return value
        if isinstance(value, tuple):
            return projected_items
        return list(projected_items)

    @classmethod
    def object_label_endpoint(
        cls,
        value: RuntimeProjectionData,
        *,
        context: RuntimePlaneAxisValueProjection | None = None,
    ) -> RuntimeProjectionData:
        """Resolve one object-label endpoint through runtime-slice semantics."""
        if context is None:
            return value
        return cls.value_for_slice(value, context)

    @classmethod
    def kwargs_for_slice(
        cls,
        kwargs: Mapping[str, RuntimeProjectionData],
        context: RuntimePlaneAxisValueProjection,
    ) -> dict[str, RuntimeProjectionData]:
        return {
            name: cls.value_for_slice(value, context) for name, value in kwargs.items()
        }

    @classmethod
    def slice_count_from_kwargs(
        cls,
        kwargs: Mapping[str, RuntimeProjectionData],
    ) -> int | None:
        return cls.slice_count_from_values(kwargs.values())

    @classmethod
    def slice_count_for_value(cls, value: RuntimeProjectionData) -> int | None:
        if isinstance(value, RuntimeSliceProjectableValue):
            return value.runtime_slice_count()
        if isinstance(value, (tuple, list)):
            return cls.slice_count_from_values(value)
        cls.require_foreign_value(value)
        return None

    @classmethod
    def slice_count_from_values(
        cls,
        values: Iterable[RuntimeProjectionData],
    ) -> int | None:
        declared_slice_counts = {
            count
            for value in values
            for count in (cls.slice_count_for_value(value),)
            if count is not None
        }
        return cls.single_slice_count(
            declared_slice_counts,
            source_description="declared runtime-slice values",
        )

    @staticmethod
    def single_slice_count(
        slice_counts: set[int],
        *,
        source_description: str,
    ) -> int | None:
        if not slice_counts:
            return None
        if len(slice_counts) > 1:
            raise ValueError(
                f"Conflicting runtime slice counts from {source_description}."
            )
        return next(iter(slice_counts))



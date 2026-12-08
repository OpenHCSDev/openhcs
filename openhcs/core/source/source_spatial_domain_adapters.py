"""Source spatial-domain payload adapters and placed value carriers."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, ClassVar

import numpy as np

from openhcs.core.source.common_runtime_value import CommonRuntimeValue
from openhcs.core.source.source_spatial_domain import FillValue, SourceSpatialDomain


@dataclass(frozen=True, slots=True)
class SourceSpatialPayloadDomain:
    """Native payload placement identity inside an optional source XY domain."""

    origin_yx: tuple[int, int]
    spatial_shape_yx: tuple[int, int]
    source_shape_yx: tuple[int, int] | None


class SpatiallyPlacedValue(ABC):
    """A runtime value that knows its placement in a source spatial domain."""

    @abstractmethod
    def spatial_adapter(
        self,
        *,
        source_shape_override_yx: tuple[int, int] | None = None,
    ) -> SourceSpatialDomainAdapter:
        """Return the adapter that places this value in its source domain."""


class SourceSpatialDomainAdapter(ABC):
    """Adapter for dense XY payloads that carry source-domain coordinates."""

    _bare_array_member: ClassVar[type[SourceSpatialDomainAdapter] | None] = None

    @staticmethod
    def require_plane_stacks(
        stacks: Sequence[np.ndarray],
        slice_count: int,
        *,
        context: str,
    ) -> None:
        """Validate that aligned dense stacks each have 3D shape matching ``slice_count``."""
        if any(stack.ndim != 3 or stack.shape[0] != slice_count for stack in stacks):
            shapes = " and ".join(repr(stack.shape) for stack in stacks)
            raise ValueError(
                f"{context} require dense stacks "
                f"with exactly {slice_count} declared planes; got {shapes}."
            )

    def __init_subclass__(
        cls,
        *,
        bare_array_adapter: bool = False,
        **kwargs: object,
    ) -> None:
        super().__init_subclass__(**kwargs)
        if bare_array_adapter:
            existing = SourceSpatialDomainAdapter._bare_array_member
            if existing is not None and existing is not cls:
                raise TypeError(
                    "Multiple SourceSpatialDomainAdapter subclasses declare "
                    f"bare_array_adapter=True: {existing.__qualname__}, {cls.__qualname__}."
                )
            SourceSpatialDomainAdapter._bare_array_member = cls

    @classmethod
    def for_value(
        cls,
        value: object,
        *,
        source_shape_override_yx: tuple[int, int] | None = None,
    ) -> SourceSpatialDomainAdapter | None:
        """Return the placement adapter of a placed value or a bare NumPy array."""
        if isinstance(value, np.ndarray):
            return cls.bare_array_member().for_array(
                value, source_shape_override_yx=source_shape_override_yx
            )
        if not isinstance(value, SpatiallyPlacedValue):
            return None
        return value.spatial_adapter(source_shape_override_yx=source_shape_override_yx)

    @classmethod
    def bare_array_member(cls) -> type[SourceSpatialDomainAdapter]:
        """Return the family member declaring ``adapts_bare_arrays``."""
        member = SourceSpatialDomainAdapter._bare_array_member
        if member is None:
            raise LookupError(
                "No SourceSpatialDomainAdapter subclass declares adapts_bare_arrays."
            )
        return member

    @property
    @abstractmethod
    def array(self) -> Any: ...

    @property
    @abstractmethod
    def domain(self) -> SourceSpatialDomain: ...

    @property
    @abstractmethod
    def spatial_axes_yx(self) -> tuple[int, int]:
        """Return the payload axes declared to carry Y/X coordinates."""

    @abstractmethod
    def value_in_payload_domain(
        self,
        target: SourceSpatialDomainAdapter,
    ) -> Any:
        """Project this value into ``target`` while preserving its carrier type."""

    @property
    def spatial_shape_yx(self) -> tuple[int, int]:
        """Return the payload's native XY shape before source-domain expansion."""
        array = np.asarray(self.array)
        y_axis, x_axis = self.spatial_axes_yx
        return int(array.shape[y_axis]), int(array.shape[x_axis])

    @property
    def payload_domain(self) -> SourceSpatialPayloadDomain:
        """Return this payload's native placement identity."""
        return SourceSpatialPayloadDomain(
            origin_yx=self.domain.origin_yx or (0, 0),
            spatial_shape_yx=self.spatial_shape_yx,
            source_shape_yx=self.domain.source_shape_yx,
        )

    @classmethod
    def common_payload_domain(
        cls,
        adapters: tuple[SourceSpatialDomainAdapter, ...],
    ) -> SourceSpatialPayloadDomain | None:
        """Return the shared native payload domain, if every adapter agrees."""
        return CommonRuntimeValue.from_values(
            adapter.payload_domain for adapter in adapters
        ).single

    @classmethod
    def common_source_shape_yx(
        cls,
        adapters: tuple[SourceSpatialDomainAdapter, ...],
    ) -> tuple[int, int] | None:
        """Return the shared source XY shape, if every declared source agrees."""
        return CommonRuntimeValue.from_values(
            (adapter.domain.source_shape_yx for adapter in adapters),
            ignore_none=True,
        ).single

    @classmethod
    def common_source_domain(
        cls,
        adapters: tuple[SourceSpatialDomainAdapter, ...],
        *,
        value_name: str,
        fill_value: FillValue = 0,
    ) -> SourceSpatialDomain | None:
        """Return the shared source-image domain declared by these adapters."""
        source_shape = cls.common_source_shape_yx(adapters)
        if source_shape is None:
            return None
        return (
            SourceSpatialDomain.common_from_domains(
                (adapter.domain for adapter in adapters),
                fill_value=fill_value,
                value_name=value_name,
            )
            .with_origin_yx(None)
            .with_source_shape_yx(source_shape)
        )

    @classmethod
    def requires_source_domain_alignment(
        cls,
        adapters: tuple[SourceSpatialDomainAdapter, ...],
    ) -> bool:
        """Return whether payloads must be expanded before joint execution."""
        source_shape = cls.common_source_shape_yx(adapters)
        if source_shape is None:
            return False
        common_payload_domain = cls.common_payload_domain(adapters)
        return True if common_payload_domain is None else False

    def materialize(self) -> Any:
        """Return the payload array in source-image XY coordinates."""
        return self.domain.materialize(
            self.array,
            spatial_axes_yx=self.spatial_axes_yx,
        )

    @classmethod
    def aligned_values(
        cls,
        values: tuple[Any, ...],
    ) -> tuple[tuple[Any, ...], tuple[SourceSpatialDomainAdapter, ...]]:
        """Materialize nominal values into one exact source-spatial geometry."""

        adapters: list[SourceSpatialDomainAdapter] = []
        for value in values:
            adapter = cls.for_value(value)
            if adapter is None:
                raise TypeError(
                    "Source-spatial alignment requires a registered nominal adapter "
                    f"for {type(value).__name__}."
                )
            adapters.append(adapter)
        resolved_adapters = tuple(adapters)
        declared_source_shapes = SourceSpatialDomain.require_uniform_declared_shapes(
            tuple(adapter.domain for adapter in resolved_adapters)
        )
        if declared_source_shapes:
            source_shape = cls.common_source_shape_yx(resolved_adapters)
            if source_shape is None:
                raise ValueError(
                    "Source-spatial alignment requires one compatible declared "
                    "source shape for every value."
                )
        arrays = tuple(
            np.asarray(adapter.materialize()) for adapter in resolved_adapters
        )
        shapes = tuple(array.shape for array in arrays)
        if shapes and any(shape != shapes[0] for shape in shapes[1:]):
            raise ValueError(
                "Source-spatial values must share a common geometry after alignment; "
                f"got {shapes!r}."
            )
        return arrays, resolved_adapters

    def extract_source_array(
        self,
        value: Any,
        *,
        spatial_axes_yx: tuple[int, int],
    ) -> Any:
        """Project a source-domain dense array into this payload's native domain."""

        array = np.asarray(value)
        payload_domain = self.payload_domain
        source_shape_yx = payload_domain.source_shape_yx
        if source_shape_yx is None:
            return value
        y_axis, x_axis = spatial_axes_yx
        spatial_shape_yx = int(array.shape[y_axis]), int(array.shape[x_axis])
        if spatial_shape_yx != tuple(source_shape_yx):
            return value
        if spatial_shape_yx == payload_domain.spatial_shape_yx:
            return value
        origin_y, origin_x = payload_domain.origin_yx
        height, width = payload_domain.spatial_shape_yx
        slices = [slice(None)] * array.ndim
        slices[y_axis] = slice(origin_y, origin_y + height)
        slices[x_axis] = slice(origin_x, origin_x + width)
        return array[tuple(slices)]

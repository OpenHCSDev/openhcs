"""Spatial domains of tensor payloads: rank, axis names, planar placement.

``SourceSpatialDomain`` members form a family keyed by spatial rank. Each
member names its spatial axes; payload axis specs, masks, object-label
adapters, location features and sparse label columns take spatial names and
positions from it. Planar placement (``origin_yx``, ``source_shape_yx``)
locates a crop inside its source image and exists for ranks two and up.
"""
from __future__ import annotations


from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, fields, replace
from typing import Any, ClassVar, Generic, Self, TypeVar

from openhcs.core.source.common_runtime_value import CommonRuntimeValue

from metaclass_registry import AutoRegisterMeta, RegistryFamily
import numpy as np

from zmqruntime.viewer_protocol import (
    ViewerSourceSpatialDomainPayload,
    ViewerWireField,
    ViewerWireMapping,
    ViewerWireValue,
)

from python_introspect import to_jsonable
from openhcs.core.util.jsonable import MappingJsonable
from openhcs.core.axes.axis_declarations import AxisFamily

SourceSpatialAliasValueT = TypeVar("SourceSpatialAliasValueT")

# The scalar written outside a crop. numpy casts it to the array's dtype, and the
# domain is stored as JSON, so it is a Python number or a mask's ``False``.
FillValue = bool | int | float


def _spatial_shape_pair(value: Sequence[int], field_name: str) -> tuple[int, int]:
    """Return the leading Y/X dimensions from a spatial shape value."""
    if len(value) < 2:
        raise ValueError(f"{field_name} must have at least two spatial dimensions.")
    return int(value[0]), int(value[1])


@dataclass(frozen=True, slots=True)
class SpatialShapeYX:
    """Nominal two-dimensional spatial shape in row/column order."""

    height: int
    width: int

    @classmethod
    def from_sequence(
        cls,
        value: Sequence[int],
        *,
        field_name: str,
    ) -> SpatialShapeYX:
        height, width = _spatial_shape_pair(value, field_name)
        return cls(height=height, width=width)

    @classmethod
    def optional_from_mapping(
        cls,
        data: Mapping[str, Any],
        field_name: str,
    ) -> SpatialShapeYX | None:
        if field_name not in data or data[field_name] is None:
            return None
        return cls.from_sequence(data[field_name], field_name=field_name)

    def as_tuple(self) -> tuple[int, int]:
        return self.height, self.width


class ImageShapeYxPresence(ABC):
    """Presence family for image_shape_yx in SourceSpatialDomain.with_native_image_context."""

    @abstractmethod
    def for_image_shape_yx_with_native_image_context(self, candidate, owner: SourceSpatialDomain, native_domain: SourceSpatialDomain):
        """Apply image_shape_yx presence in SourceSpatialDomain.with_native_image_context."""
        ...

    @classmethod
    def from_optional(cls, value: tuple[int, int] | None) -> ImageShapeYxPresence:
        return AbsentImageShapeYxPresence() if value is None else HeldImageShapeYxPresence(value)


@dataclass(frozen=True)
class AbsentImageShapeYxPresence(ImageShapeYxPresence):
    """Absent `ImageShapeYxPresence` carrying no value."""

    def for_image_shape_yx_with_native_image_context(self, candidate, owner: SourceSpatialDomain, native_domain: SourceSpatialDomain):
        return candidate


@dataclass(frozen=True)
class HeldImageShapeYxPresence(ImageShapeYxPresence):
    """Held `ImageShapeYxPresence` carrying its present value."""

    value: tuple[int, int]

    def for_image_shape_yx_with_native_image_context(self, candidate, owner: SourceSpatialDomain, native_domain: SourceSpatialDomain):
        try:
            candidate.require_image_window(self.value)
        except ValueError:
            return native_domain.with_missing_from(owner)
        return candidate


@dataclass(frozen=True, slots=True)
class SourceSpatialDomain(MappingJsonable, metaclass=AutoRegisterMeta):
    """Dense XY placement contract for a source-image coordinate domain.

    Args:
        origin_yx: Optional crop origin in source pixel row/column coordinates.
            Together with source_shape_yx, places the current array inside the
            full source domain; this is not a physical calibration or scale.
        source_shape_yx: Optional full source height/width in pixels, independent
            of the current crop dimensions. Complete placement must contain the
            crop at origin_yx.
        fill_value: Value used outside the crop when materializing the full
            dense source domain. It does not change pixels inside the crop.
        value_name: Descriptive payload name used in placement validation errors.
    """

    origin_yx: tuple[int, int] | None = None
    source_shape_yx: tuple[int, int] | None = None
    fill_value: FillValue = 0
    value_name: str = "Dense array"

    __registry_family__ = RegistryFamily("spatial_rank")
    spatial_rank: ClassVar[int] = 2
    axis_names: ClassVar[tuple[str, ...]] = ("y", "x")

    @classmethod
    def require_uniform_declared_shapes(
        cls, domains: Sequence[SourceSpatialDomain]
    ) -> tuple[tuple[int, int], ...]:
        """Validate all domains uniformly declare or omit source shapes and return declared ones."""
        declared = tuple(
            domain.source_shape_yx
            for domain in domains
            if domain.source_shape_yx is not None
        )
        if declared and len(declared) != len(domains):
            raise ValueError(
                "Source-spatial alignment requires every value to declare a source "
                "domain or no value to declare one."
            )
        return declared

    def is_full_source_window(self, shape_yx: tuple[int, ...]) -> bool:
        """Return whether ``shape_yx`` covers the uncropped source domain at origin (0, 0)."""
        return self.origin_yx == (0, 0) and tuple(shape_yx) == self.source_shape_yx

    def with_undeclared_shape_from(
        self, local_shape_yx: Callable[[], tuple[int, int] | None]
    ) -> SourceSpatialDomain:
        """Declare the source shape from the array when none is declared.

        ``local_shape_yx`` is called only when this domain declares no shape.
        """
        if self.source_shape_yx is not None:
            return self
        shape_yx = local_shape_yx()
        if shape_yx is None:
            return self
        return SourceSpatialDomain(
            origin_yx=self.origin_yx if self.origin_yx is not None else (0, 0),
            source_shape_yx=shape_yx,
            fill_value=self.fill_value,
            value_name=self.value_name,
        )

    @classmethod
    def for_rank(cls, spatial_rank: int) -> type[SourceSpatialDomain]:
        """Return the declared spatial domain of one rank."""
        owner = cls.__registry__.get(spatial_rank)
        if owner is None:
            raise ValueError(f"Unsupported source spatial rank {spatial_rank!r}.")
        return owner

    @classmethod
    def from_mapping(cls, values: Mapping[str, Any]) -> SourceSpatialDomain:
        """Decode the declared spatial domain, retaining its intrinsic rank."""
        payload = dict(values)
        dimensions = payload.pop("spatial_dimensions")
        return cls.for_rank(dimensions)(**payload).normalized()

    def to_mapping(self) -> dict[str, Any]:
        """Serialize placement fields with the nominal spatial declaration."""
        return {
            **{
                item.name: to_jsonable(getattr(self, item.name))
                for item in fields(self)
            },
            "spatial_dimensions": self.spatial_rank,
        }

    def for_intrinsic_plane(self) -> SourceSpatialDomain:
        """An ordinary source plane retains its XY placement owner."""
        return self

    def with_source_cohort(
        self,
        domain: SourceSpatialDomain,
        *,
        depth: int,
    ) -> SourceSpatialDomain:
        """Ordinary source stacks retain their existing spatial domain."""
        return domain

    def intrinsic_plane_count(
        self,
        shape: Sequence[int],
        fallback: int,
    ) -> int:
        """Return the execution plane count independently of storage layout."""
        return fallback

    def persists_whole_image(self) -> bool:
        """An ordinary XY domain does not consume a runtime-slice axis."""
        return False

    @property
    def has_values(self) -> bool:
        """Return whether this domain carries source-image placement metadata."""
        return self.origin_yx is not None or self.source_shape_yx is not None

    def preserve_or_clear_metadata(
        self,
        metadata: Any,
        *,
        same_spatial_domain: bool,
    ) -> Any:
        """Clear derived spatial domain when shapes diverged and no domain is declared."""
        if (
            not same_spatial_domain
            and self.origin_yx is None
            and self.source_shape_yx is None
        ):
            return metadata.without_spatial_domain()
        return metadata

    def materialize_if_declared(
        self,
        data: Any,
        *,
        spatial_axes_yx: tuple[int, int],
    ) -> Any:
        """Materialize ``data`` into this domain when domain values are declared."""
        if self.origin_yx is None and self.source_shape_yx is None:
            return data
        return self.materialize(data, spatial_axes_yx=spatial_axes_yx)

    @classmethod
    def from_viewer_wire_mapping(
        cls,
        payload: ViewerWireMapping,
        *,
        source_label: str,
        fill_value: FillValue = 0,
        value_name: str = "Dense array",
    ) -> SourceSpatialDomain:
        """Build a source-spatial domain from viewer-wire metadata."""
        source_payload = ViewerSourceSpatialDomainPayload.from_wire_mapping(
            payload,
            source_label=source_label,
        )
        return cls(
            origin_yx=source_payload.origin_yx,
            source_shape_yx=source_payload.source_shape_yx,
            fill_value=fill_value,
            value_name=value_name,
        )

    def to_viewer_wire_mapping(self) -> dict[str, ViewerWireValue]:
        """Return viewer-wire metadata for this source-spatial domain."""
        return ViewerSourceSpatialDomainPayload(
            origin_yx=self.origin_yx,
            source_shape_yx=self.source_shape_yx,
        ).to_wire_mapping()

    def with_missing_from(self, fallback: SourceSpatialDomain) -> Self:
        """Fill missing spatial placement values from another source domain."""
        owner = fallback if fallback.spatial_rank > self.spatial_rank else self
        return replace(
            owner,
            origin_yx=(
                self.origin_yx if self.origin_yx is not None else fallback.origin_yx
            ),
            source_shape_yx=(
                self.source_shape_yx
                if self.source_shape_yx is not None
                else fallback.source_shape_yx
            ),
            fill_value=self.fill_value,
            value_name=self.value_name,
        )

    def require_image_window(self, image_shape_yx: Sequence[int]) -> None:
        """Validate the same crop bounds used by dense source materialization."""
        if self.origin_yx is None or self.source_shape_yx is None:
            return
        source_y, source_x = self._shape_yx(self.source_shape_yx, "source_shape_yx")
        origin_y, origin_x = self._shape_yx(self.origin_yx, "origin_yx")
        if min(source_y, source_x, origin_y, origin_x) < 0:
            raise ValueError(
                f"{self.value_name} spatial domains require non-negative source shape "
                f"and origin; got source={self.source_shape_yx!r}, origin={self.origin_yx!r}."
            )
        height, width = self._shape_yx(image_shape_yx, "image_shape_yx")
        if origin_y + height > source_y or origin_x + width > source_x:
            raise ValueError(
                f"{self.value_name} crop exceeds its declared source domain; got array "
                f"{tuple(image_shape_yx)!r}, source={self.source_shape_yx!r}, origin={self.origin_yx!r}."
            )

    def with_native_image_context(
        self,
        native_domain: SourceSpatialDomain,
        *,
        image_shape_yx: ImageShapeYxPresence,
    ) -> Self:
        """Retain compatible authored crops, otherwise use validated native pixels."""
        candidate = self.with_missing_from(native_domain)
        return image_shape_yx.for_image_shape_yx_with_native_image_context(candidate, self, native_domain)

    @classmethod
    def common_from_domains(
        cls,
        domains: Iterable[SourceSpatialDomain],
        *,
        expand_varying_domains: bool = False,
        fill_value: FillValue = 0,
        value_name: str = "Dense array",
    ) -> SourceSpatialDomain:
        """Return the shared source-spatial domain represented by many values."""
        domains_tuple = tuple(domains)
        if not domains_tuple:
            return cls(fill_value=fill_value, value_name=value_name)
        owner = type(domains_tuple[0])
        if (
            cls is SourceSpatialDomain
            and owner is not cls
            and all(type(domain) is owner for domain in domains_tuple)
        ):
            return owner.common_from_domains(
                domains_tuple,
                expand_varying_domains=expand_varying_domains,
                fill_value=fill_value,
                value_name=value_name,
            )

        source_shape = CommonRuntimeValue.from_values(
            domain.source_shape_yx for domain in domains_tuple
        ).single
        if expand_varying_domains and cls.domains_have_varying_complete_placement(
            domains_tuple
        ):
            return cls(
                origin_yx=None,
                source_shape_yx=source_shape,
                fill_value=fill_value,
                value_name=value_name,
            )

        return cls(
            origin_yx=CommonRuntimeValue.from_values(
                domain.origin_yx for domain in domains_tuple
            ).single,
            source_shape_yx=source_shape,
            fill_value=fill_value,
            value_name=value_name,
        )

    @staticmethod
    def domains_have_varying_complete_placement(
        domains: tuple[SourceSpatialDomain, ...],
    ) -> bool:
        if len(domains) <= 1:
            return False
        identities = tuple(
            (domain.origin_yx, domain.source_shape_yx) for domain in domains
        )
        if any(origin is None or shape is None for origin, shape in identities):
            return False
        return len(set(identities)) > 1

    def with_origin_yx(self, origin_yx: tuple[int, int] | None) -> Self:
        """Return this domain with a replacement source-image origin."""
        return replace(self, origin_yx=origin_yx)

    def with_source_shape_yx(
        self,
        source_shape_yx: tuple[int, int] | None,
    ) -> Self:
        """Return this domain with a replacement full source-image shape."""
        return replace(self, source_shape_yx=source_shape_yx)

    def with_value_name(self, value_name: str) -> Self:
        """Return this domain with a consumer-specific value label."""
        return replace(self, value_name=value_name)

    def with_fill_value(self, fill_value: FillValue) -> Self:
        """Return this domain with a replacement dense materialization fill."""
        return replace(self, fill_value=fill_value)

    def normalized(self) -> Self:
        """Return this domain with its placement values as int tuples."""
        origin_yx = (
            None
            if self.origin_yx is None
            else self._shape_yx(self.origin_yx, "spatial_origin_yx")
        )
        source_shape_yx = (
            None
            if self.source_shape_yx is None
            else self._shape_yx(
                self.source_shape_yx,
                "source_spatial_shape_yx",
            )
        )
        return replace(
            self,
            origin_yx=origin_yx,
            source_shape_yx=source_shape_yx,
        )

    def physical_border_edges_for_shape(
        self,
        image_shape_yx: Sequence[int],
    ) -> tuple[bool, bool, bool, bool]:
        """Return which local image edges coincide with the full source image."""
        if self.origin_yx is None or self.source_shape_yx is None:
            return True, True, True, True

        height, width = self._shape_yx(image_shape_yx, "image_shape_yx")
        origin_y, origin_x = self.origin_yx
        source_height, source_width = self.source_shape_yx
        return (
            origin_y <= 0,
            origin_y + height >= source_height,
            origin_x <= 0,
            origin_x + width >= source_width,
        )

    def with_spatial_crop(
        self,
        *,
        input_shape_yx: Sequence[int],
        output_shape_yx: Sequence[int],
        offset_yx: tuple[int, int],
    ) -> Self:
        """Return this source domain projected through one spatial crop."""
        input_shape = self._shape_yx(input_shape_yx, "input_shape_yx")
        self._shape_yx(output_shape_yx, "output_shape_yx")
        parent_origin = self.origin_yx if self.origin_yx is not None else (0, 0)
        source_shape = (
            self.source_shape_yx if self.source_shape_yx is not None else input_shape
        )
        return replace(
            self,
            origin_yx=(
                int(parent_origin[0]) + int(offset_yx[0]),
                int(parent_origin[1]) + int(offset_yx[1]),
            ),
            source_shape_yx=source_shape,
        )

    def with_spatial_resize(
        self,
        output_shape_yx: Sequence[int],
    ) -> Self:
        """Return the local coordinate domain established by a spatial resize."""

        output_shape = self._shape_yx(output_shape_yx, "output_shape_yx")
        return replace(
            self,
            origin_yx=(0, 0),
            source_shape_yx=output_shape,
        )

    def as_materialized_source_domain(
        self,
        target_domain: SourceSpatialDomain,
    ) -> Self:
        """Return this domain after its value is expanded to source-image XY."""
        source_shape = self.source_shape_yx or target_domain.source_shape_yx
        if source_shape is None:
            raise ValueError(
                f"{self.value_name} source-domain materialization requires shape."
            )
        return replace(
            self,
            origin_yx=(0, 0),
            source_shape_yx=source_shape,
        )

    @staticmethod
    def _shape_yx(value: Sequence[int], field_name: str) -> tuple[int, int]:
        return _spatial_shape_pair(value, field_name)

    def materialize(
        self,
        value: Any,
        *,
        spatial_axes_yx: tuple[int, int],
    ) -> Any:
        """Place an array-like value into this source spatial domain."""
        return dense_array_in_source_spatial_domain(
            value,
            spatial_axes_yx=spatial_axes_yx,
            spatial_origin_yx=self.origin_yx,
            source_spatial_shape_yx=self.source_shape_yx,
            fill_value=self.fill_value,
            value_name=self.value_name,
        )

    def for_domain_admitted_plane(self):
        """Handle domain presence for NapariFeatureMeasurementControlAction._admitted_plane."""
        return self.origin_yx if self.origin_yx is not None else (0, 0)


@dataclass(frozen=True, slots=True)
class VolumeSourceSpatialDomain(SourceSpatialDomain):
    """Intrinsic Z/Y/X image placement, independent of runtime slice transport.

    Args:
        source_depth: Optional positive depth of the intrinsic source
            volume in Z planes; it is independent of current resampled pixels.
        origin_z: Optional nonnegative source-plane offset of the volume. Zero
            places its first plane at the start of the source Z domain.
    """

    spatial_rank: ClassVar[int] = 3
    axis_names: ClassVar[tuple[str, ...]] = ("z", "y", "x")
    source_depth: int | None = None
    origin_z: int | None = 0

    @property
    def has_values(self) -> bool:
        """The intrinsic Z dimension remains semantic without XY placement."""
        return True

    def normalized(self) -> Self:
        domain = super(VolumeSourceSpatialDomain, self).normalized()
        return domain.for_domain_normalized()

    def with_source_cohort(
        self,
        domain: SourceSpatialDomain,
        *,
        depth: int,
    ) -> VolumeSourceSpatialDomain:
        if domain.spatial_rank >= self.spatial_rank:
            return domain
        return replace(
            self,
            origin_yx=domain.origin_yx,
            source_shape_yx=domain.source_shape_yx,
            fill_value=domain.fill_value,
            value_name=domain.value_name,
            source_depth=depth,
        ).normalized()

    def intrinsic_plane_count(self, shape: Sequence[int], fallback: int) -> int:
        if len(shape) < self.spatial_rank or shape[0] <= 0:
            raise ValueError("An intrinsic volume must retain its Z pixel axis.")
        return int(shape[0])

    def persists_whole_image(self) -> bool:
        return True

    def for_intrinsic_plane(self) -> SourceSpatialDomain:
        """Explicit Z selection consumes the intrinsic volume dimension."""
        return SourceSpatialDomain(
            origin_yx=self.origin_yx,
            source_shape_yx=self.source_shape_yx,
            fill_value=self.fill_value,
            value_name=self.value_name,
        )

    def require_image_window(self, image_shape_yx: Sequence[int]) -> None:
        # Source depth describes source placement, independently of current
        # resampled pixels. XY placement retains its existing crop validation.
        shape = tuple(image_shape_yx)
        planar_rank = SourceSpatialDomain.spatial_rank
        super(VolumeSourceSpatialDomain, self).require_image_window(shape[-planar_rank:])

    @classmethod
    def common_from_domains(
        cls,
        domains: Iterable[SourceSpatialDomain],
        **kwargs: Any,
    ) -> VolumeSourceSpatialDomain:
        values = tuple(domains)
        domain = super(VolumeSourceSpatialDomain, cls).common_from_domains(
            values, **kwargs
        )
        return replace(
            domain,
            source_depth=CommonRuntimeValue.from_values(
                value.source_depth for value in values
            ).single,
            origin_z=CommonRuntimeValue.from_values(
                value.origin_z for value in values
            ).single,
        )

    def for_domain_normalized(self):
        """Handle domain presence for VolumeSourceSpatialDomain.normalized."""
        if self.source_depth is not None and self.source_depth <= 0:
            raise ValueError('Intrinsic source volume depth must be positive.')
        if self.origin_z is not None and self.origin_z < 0:
            raise ValueError('Intrinsic source volume origin must be nonnegative.')
        return self


class UnplacedSpatialDomainMixin:
    """A spatial domain below rank two: it names its axes and has no planar placement."""

    __slots__ = ()

    def normalized(self) -> Self:
        if self.origin_yx is not None or self.source_shape_yx is not None:
            raise ValueError(
                f"A rank-{self.spatial_rank} spatial domain has no planar placement."
            )
        return self


@dataclass(frozen=True, slots=True)
class PointSourceSpatialDomain(UnplacedSpatialDomainMixin, SourceSpatialDomain):
    """No spatial axes: the payload's values are not located in space."""

    spatial_rank: ClassVar[int] = 0
    axis_names: ClassVar[tuple[str, ...]] = ()


@dataclass(frozen=True, slots=True)
class LineSourceSpatialDomain(UnplacedSpatialDomainMixin, SourceSpatialDomain):
    """One spatial axis."""

    spatial_rank: ClassVar[int] = 1
    axis_names: ClassVar[tuple[str, ...]] = ("x",)


def payload_spatial_domain() -> SourceSpatialDomain:
    """Return the spatial domain the active family declares for undeclared payloads."""

    return SourceSpatialDomain.for_rank(AxisFamily.active().payload_spatial_rank)()


@dataclass(frozen=True, slots=True)
class SourceSpatialDomainAlias(Generic[SourceSpatialAliasValueT]):
    """Descriptor for scalar aliases backed by a source-spatial domain."""

    getter: Callable[[SourceSpatialDomain], SourceSpatialAliasValueT]
    setter: Callable[
        [SourceSpatialDomain, SourceSpatialAliasValueT],
        SourceSpatialDomain,
    ]

    def __get__(
        self,
        instance: SourceSpatialDomainFields | None,
        _owner: type[SourceSpatialDomainFields],
    ) -> SourceSpatialAliasValueT | Self:
        if instance is None:
            return self
        return self.getter(instance.source_spatial_domain)

    def __set__(
        self,
        instance: SourceSpatialDomainFields,
        value: SourceSpatialAliasValueT,
    ) -> None:
        instance.source_spatial_domain = self.setter(
            instance.source_spatial_domain,
            value,
        )


@dataclass(kw_only=True)
class SourceSpatialDomainFields:
    """Source-image spatial domain carried by runtime payload metadata."""

    source_spatial_domain: SourceSpatialDomain = field(
        default_factory=payload_spatial_domain,
        metadata={ViewerWireField.IMAGE_METADATA: True},
    )

    def normalize_source_spatial_domain_fields(self) -> None:
        self.source_spatial_domain = self.source_spatial_domain.normalized()


SourceSpatialDomainFields.spatial_origin_yx = SourceSpatialDomainAlias(
    lambda domain: domain.origin_yx,
    SourceSpatialDomain.with_origin_yx,
)
SourceSpatialDomainFields.source_spatial_shape_yx = SourceSpatialDomainAlias(
    lambda domain: domain.source_shape_yx,
    SourceSpatialDomain.with_source_shape_yx,
)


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
        value: Any,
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
        if common_payload_domain is not None:
            return False
        return True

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
        import numpy as np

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


def dense_array_in_source_spatial_domain(
    value: Any,
    *,
    spatial_axes_yx: tuple[int, int],
    spatial_origin_yx: tuple[int, int] | None,
    source_spatial_shape_yx: tuple[int, int] | None,
    fill_value: FillValue = 0,
    value_name: str = "Dense array",
) -> Any:
    """Place a dense XY array payload into its declared source XY domain."""
    import numpy as np

    label_array = np.asarray(value)
    origin = spatial_origin_yx
    source_shape = source_spatial_shape_yx
    if origin is None or source_shape is None:
        return label_array

    source_y, source_x = (int(source_shape[0]), int(source_shape[1]))
    origin_y, origin_x = (int(origin[0]), int(origin[1]))
    if label_array.ndim < SourceSpatialDomain.spatial_rank:
        raise ValueError(
            f"{value_name} spatial domains require at least 2D arrays; got "
            f"shape {label_array.shape!r}."
        )
    y_axis, x_axis = (int(axis) for axis in spatial_axes_yx)
    if (
        y_axis == x_axis
        or y_axis < 0
        or x_axis < 0
        or y_axis >= label_array.ndim
        or x_axis >= label_array.ndim
    ):
        raise ValueError(
            f"{value_name} spatial axes {spatial_axes_yx!r} are invalid for "
            f"shape {label_array.shape!r}."
        )
    payload_y = int(label_array.shape[y_axis])
    payload_x = int(label_array.shape[x_axis])
    SourceSpatialDomain(
        origin_yx=origin,
        source_shape_yx=source_shape,
        fill_value=fill_value,
        value_name=value_name,
    ).require_image_window((payload_y, payload_x))
    if (payload_y, payload_x) == (source_y, source_x) and origin == (0, 0):
        return label_array

    expanded_shape = list(label_array.shape)
    expanded_shape[y_axis] = source_y
    expanded_shape[x_axis] = source_x
    expanded = np.full(expanded_shape, fill_value, dtype=label_array.dtype)
    target_slices = [slice(None)] * label_array.ndim
    target_slices[y_axis] = slice(origin_y, origin_y + payload_y)
    target_slices[x_axis] = slice(origin_x, origin_x + payload_x)
    expanded[tuple(target_slices)] = label_array
    return expanded

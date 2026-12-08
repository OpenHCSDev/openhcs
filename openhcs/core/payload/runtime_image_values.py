"""Nominal runtime image payload values and metadata."""

from __future__ import annotations
from openhcs._presence import OptionalPresence
from openhcs.core.axes.alias_property import AliasProperty
from openhcs.core.payload.plane_provenance import PlaneMetadata
from openhcs.core.payload.runtime_plane_projection import NoPlaneAxis, ProjectorPresence
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis

from abc import ABC, abstractmethod
from collections.abc import (
    Callable,
    Hashable,
    Iterable,
    Sequence,
)
from dataclasses import dataclass, field, fields, replace
from typing import Any, TypeVar

import numpy as np
from arraybridge import ArrayGeometry, MemoryType, detect_memory_type
from arraybridge.devices import Device
from python_introspect import dataclass_from_mapping, to_jsonable
from zmqruntime.viewer_protocol import (
    ViewerWireField,
    ViewerWireMapping,
    ViewerWirePayload,
)
from collections.abc import Mapping

from openhcs.core.payload.payload_axes import PayloadAxes, RuntimePlaneAxisSpec, SpatialAxisSpec, UndeclaredAxisSpec
from openhcs.core.payload.runtime_array_values import DataBackedRuntimeArrayPayload, RuntimeArrayPayload, array_geometry, is_array_payload, mask_array, runtime_array_operand
from openhcs.core.payload.runtime_plane_projection import (
    DebugValueFactProvider,
    RuntimePlaneAxis,
    RuntimePlaneAxisProjector,
    RuntimePlaneAxisValueProjection,
    RuntimePlaneProjection,
    RuntimeSliceInvariantValue,
    RuntimeSliceProjectableValue,
)
from openhcs.core.source.source_image_provenance import SourceImageProvenance, SourceImageProvenanceFields, SourcePlaneIndexedProvenanceExpansion
from openhcs.core.source.source_metadata import (
    MetadataPresence5,
    SourceVoxelSpacing,
    SourceVoxelSpacingFields,
)
from openhcs.core.source.source_spatial_domain import (
    FillValue,
    SourceSpatialDomain,
    SourceSpatialDomainAdapter,
    SourceSpatialDomainFields,
    SpatiallyPlacedValue,
)


from openhcs.core.source.source_spatial_domain import (
    _spatial_shape_pair as _source_spatial_shape_pair,
)
from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.memory import stack_runtime_slices
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from typing import ClassVar




class RuntimeSliceProjectionDeclarationError(ValueError):
    """Raised when runtime-slice behavior has no complete nominal declaration."""


PhysicalBorderEdgesYX = tuple[bool, bool, bool, bool] | None

OBJECT_LABEL_SOURCE_SPATIAL_VALUE_NAME = "Object-label"

MetadataValueT = TypeVar("MetadataValueT")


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


class PlaneIndexPresence(ABC):
    """Presence family for plane_index in ImagePayloadIntensityFields.project_intensity_proof."""

    @abstractmethod
    def for_plane_index_project_intensity_proof(self, owner: ImagePayloadIntensityFields) -> ImageUnitIntervalIntensityMetadata | None:
        """Apply plane_index presence in ImagePayloadIntensityFields.project_intensity_proof."""
        ...

    @classmethod
    def from_optional(cls, value: int | None) -> PlaneIndexPresence:
        return AbsentPlaneIndexPresence() if value is None else HeldPlaneIndexPresence(value)


@dataclass(frozen=True)
class AbsentPlaneIndexPresence(PlaneIndexPresence):
    """Absent `PlaneIndexPresence` carrying no value."""

    def for_plane_index_project_intensity_proof(self, owner: ImagePayloadIntensityFields) -> ImageUnitIntervalIntensityMetadata | None:
        return owner.unit_interval_intensity.without_source_planes()


@dataclass(frozen=True)
class HeldPlaneIndexPresence(PlaneIndexPresence):
    """Held `PlaneIndexPresence` carrying its present value."""

    value: int

    def for_plane_index_project_intensity_proof(self, owner: ImagePayloadIntensityFields) -> ImageUnitIntervalIntensityMetadata | None:
        return owner.unit_interval_intensity.for_source_plane(self.value)


@dataclass
class ImagePayloadIntensityFields(ABC):
    """Current pixel intensity semantics, independent of provenance and placement.

    The composed metadata owner supplies payload construction and field
    replacement; this capability owns scale/quantization and
    their numerical interpretation. Dataclass fields remain the single stored
    declarations the metadata codecs read.
    """

    intensity_scale: float | None = None
    source_dtype: str | None = None
    unit_interval_intensity: ImageUnitIntervalIntensityMetadata | None = None
    source_plane_intensity_scales: tuple[float | None, ...] = ()
    source_plane_dtypes: tuple[str | None, ...] = ()

    @abstractmethod
    def replace_fields(self, **changes: Any) -> ImagePayloadMetadata: ...

    @abstractmethod
    def payload_with(self, data: Any, mask: Any | None = None) -> Any: ...

    @property
    @abstractmethod
    def has_leading_intensity_axis(self) -> bool: ...

    @abstractmethod
    def require_leading_intensity_axis(self) -> None:
        """Require the declared plane layout before applying per-plane scales."""

    @property
    def has_normalized_intensity(self) -> bool:
        """Current pixels have left the raw acquisition-code domain."""
        return self.unit_interval_intensity is not None

    @property
    def unit_interval_intensity_scale(self) -> int | None:
        """Return the authored scalar unit-interval quantization proof."""
        if self.unit_interval_intensity is None:
            return None
        return self.unit_interval_intensity.scale

    @property
    def source_plane_unit_interval_intensity_scales(self) -> tuple[int | None, ...]:
        """Return authored per-plane unit-interval quantization proofs."""
        if self.unit_interval_intensity is None:
            return ()
        return self.unit_interval_intensity.source_plane_scales

    def intensity_scale_for_source_plane(self, plane_index: int) -> float | None:
        """Return the best available intensity scale for one source plane."""
        plane_scale = _tuple_value(self.source_plane_intensity_scales, plane_index)
        return self.intensity_scale if plane_scale is None else plane_scale

    def unit_interval_intensity_scale_for_source_plane(self, plane_index: int) -> int | None:
        """Return the scale proving current pixels are exact integer/scale values."""
        if self.unit_interval_intensity is None:
            return None
        return self.unit_interval_intensity.scale_for_source_plane(plane_index)

    def project_intensity_proof(self, plane_index: PlaneIndexPresence) -> ImageUnitIntervalIntensityMetadata | None:
        """Select a plane's proof, or retain only the proof for the whole image."""
        if self.unit_interval_intensity is None:
            return None
        return plane_index.for_plane_index_project_intensity_proof(self)

    def common_unit_interval_intensity_scale(self) -> int | None:
        """Return the common unit-interval quantization proof for this payload."""
        if self.source_plane_unit_interval_intensity_scales:
            present = tuple(
                scale
                for plane_index in range(len(self.source_plane_unit_interval_intensity_scales))
                for scale in (self.unit_interval_intensity_scale_for_source_plane(plane_index),)
            )
            if any(scale is None for scale in present):
                return None
            first = present[0]
            if all(scale == first for scale in present):
                return first
            return None
        return self.unit_interval_intensity_scale

    def with_unit_interval_intensity_scale(self, scale: int | None) -> ImagePayloadMetadata:
        """Return metadata with the current unit-interval pixel proof updated."""
        return self.replace_fields(
            unit_interval_intensity=ImageUnitIntervalIntensityMetadata(scale=scale)
        )

    def without_unit_interval_intensity_scale(self) -> ImagePayloadMetadata:
        """Invalidate quantization without changing the current intensity domain."""
        return self.replace_fields(
            unit_interval_intensity=(
                ImageUnitIntervalIntensityMetadata() if self.has_normalized_intensity
                else None
            )
        )

    def with_current_intensity_from(
        self, source: ImagePayloadIntensityFields, *, plane_index: int | None = None,
    ) -> ImagePayloadMetadata:
        """Retarget acquisition context onto an independently owned pixel buffer."""
        return self.replace_fields(
            unit_interval_intensity=(
                source.unit_interval_intensity if plane_index is None
                else source.project_intensity_proof(PlaneIndexPresence.from_optional(plane_index))
            )
        )

    @staticmethod
    def normalization_dtype(source_dtype: Any, dtype: Any) -> np.dtype | None:
        """Return the target dtype of a real-valued intensity conversion, or None."""
        target_dtype = np.dtype(np.float32 if dtype is None else dtype)
        if not (
            np.issubdtype(source_dtype, np.number)
            or np.issubdtype(source_dtype, np.bool_)
        ) or np.issubdtype(source_dtype, np.complexfloating):
            return None
        return target_dtype

    def normalize_intensity_payload(
        self, payload: Any, *, dtype: Any = None, channel_index: int = 0,
    ) -> Any:
        """Normalize the declared current domain, independently of storage dtype."""
        array = payload.data
        memory_type = MemoryType(detect_memory_type(array))
        target_dtype = self.normalization_dtype(
            memory_type.library.dtype_name(array.dtype), dtype,
        )
        if target_dtype is None:
            return payload
        if self.has_normalized_intensity:
            return self.payload_with(
                memory_type.library.astype(array, target_dtype), payload.mask,
            )
        if self.has_leading_intensity_axis and self.source_plane_intensity_scales:
            if len(self.source_plane_intensity_scales) != len(array):
                raise ValueError(
                    "Image intensity scales must match the declared leading plane axis."
                )
            self.require_leading_intensity_axis()
            source_dtype = np.dtype(memory_type.library.dtype_name(array.dtype))
            scale_proofs = tuple(
                self.normalization_scale(
                    source_dtype, self.intensity_scale_for_source_plane(index),
                )
                for index in range(len(array))
            )
            metadata = self.replace_fields(
                unit_interval_intensity=ImageUnitIntervalIntensityMetadata(
                    source_plane_scales=tuple(proof for _, proof in scale_proofs),
                ),
            )
            return metadata.payload_with(
                memory_type.library.normalize_planes(
                    array, target_dtype, tuple(scale for scale, _ in scale_proofs),
                ),
                payload.mask,
            )
        normalized, proof_scale = self.normalized_intensity_array(
            array, target_dtype=target_dtype,
            scale=self.intensity_scale_for_source_plane(channel_index),
        )
        return self.with_unit_interval_intensity_scale(proof_scale).payload_with(
            normalized, payload.mask,
        )

    @staticmethod
    def normalization_scale(
        source_dtype: np.dtype, scale: float | None,
    ) -> tuple[float | None, int | None]:
        """Return the current-domain divisor and its integer acquisition proof."""
        if scale is None:
            # A promoted float uses its declared source scale, never a range guess.
            scale = image_intensity_scale_for_dtype(source_dtype)
        if scale is None:
            return None, None
        if not np.isfinite(scale) or scale <= 0:
            raise ValueError("Source intensity scale must be finite and positive.")
        proof_scale = (
            int(scale)
            if np.issubdtype(source_dtype, np.integer) and float(scale).is_integer()
            else None
        )
        return scale, proof_scale

    @staticmethod
    def normalized_intensity_array(
        array: Any, *, target_dtype: np.dtype, scale: float | None,
    ) -> tuple[Any, int | None]:
        """Apply one numerical recipe without projecting image source identity."""
        memory_type = MemoryType(detect_memory_type(array))
        source_dtype = np.dtype(memory_type.library.dtype_name(array.dtype))
        scale, proof_scale = ImagePayloadIntensityFields.normalization_scale(
            source_dtype, scale,
        )
        normalized = memory_type.library.astype(array, target_dtype)
        if scale is not None:
            normalized = normalized / float(scale)
        return normalized, proof_scale

    @classmethod
    def intensity_coherent_payloads(cls, payloads: Sequence[Any]) -> tuple[Any, ...]:
        """Reconcile raw/normalized members before a dense buffer erases dtype."""
        metadata = tuple(payload.metadata for payload in payloads)
        normalized = tuple(record.has_normalized_intensity for record in metadata)
        if not any(normalized) or all(normalized):
            return tuple(payloads)
        return tuple(
            record.normalize_intensity_payload(payload)
            for record, payload in zip(metadata, payloads, strict=True)
        )


class ImagePayloadAxisFields(ABC):
    """Declared dimensions shared by image metadata capabilities.

    Concrete metadata stores the declarations (``axes``, ``plane_axis`` and the
    spatial domain). This capability resolves them against concrete pixels:
    which index carries a role, which indices are spatial, and how a
    declaration moves when a leading axis is added or removed.
    """

    @property
    @abstractmethod
    def axes(self) -> PayloadAxes: ...

    @property
    @abstractmethod
    def plane_axis(self) -> type[RuntimePlaneAxis]: ...

    @property
    @abstractmethod
    def source_spatial_domain(self) -> SourceSpatialDomain: ...

    def require_scalar_source_plane(self) -> None:
        """Require source metadata for one scalar grayscale image plane."""
        self.plane_axis.require_unstacked(
            "Exported source planes require scalar image metadata."
        )
        if self.axes.has_values:
            raise ValueError("Exported Z planes cannot carry declared non-spatial axes.")

    def require_leading_plane_axis(self, message: str) -> None:
        """Require axis presence before later ordered projection validation."""
        self.plane_axis.require_leading_data(message)

    def axis_position(self, role: type[AxisRole]) -> int | None:
        """Return the declared rank-relative position of the axis carrying ``role``."""
        return self.axes.position_of(role)

    def axis_index(self, role: type[AxisRole], data: Any) -> int | None:
        """Return the index of the axis carrying ``role`` in ``data``."""
        return self.axes.index_of(role, array_geometry(data).ndim)

    def with_axis(self, spec: AxisSpec, position: int) -> ImagePayloadMetadata:
        """Return metadata that declares ``spec`` at ``position``."""
        return self.replace_fields(axes=self.axes.with_axis(spec, position))

    def without_axis(self, role: type[AxisRole]) -> ImagePayloadMetadata:
        """Return metadata after an operation removes the axis carrying ``role``."""
        return self.replace_fields(axes=self.axes.without_role(role))

    def undeclared_axes(self, data: Any) -> tuple[int, ...]:
        """Return pixel axes that no explicit axis declaration claims."""
        ndim = array_geometry(data).ndim
        declared = self.axes.indices(ndim)
        return tuple(axis for axis in range(ndim) if axis not in declared)

    def spatial_axes(self, data: Any) -> tuple[int, ...]:
        """Project the declared spatial domain onto current pixels.

        Source cohorts can add leading tile, time or binding axes without
        adding a physical dimension, and declared axes are never spatial. The
        spatial axes are the trailing undeclared axes, as many as the spatial
        domain's rank.
        """
        candidate_axes = self.undeclared_axes(data)
        spatial_rank = self.source_spatial_domain.spatial_rank
        if len(candidate_axes) < spatial_rank:
            raise ValueError(
                f"Declared spatial rank {spatial_rank} exceeds payload rank "
                f"{array_geometry(data).ndim} after excluding its declared axes."
            )
        return candidate_axes[len(candidate_axes) - spatial_rank:]

    def spatial_axes_yx(self, data: Any) -> tuple[int, int] | None:
        """Return the axes that carry the spatial domain's planar Y/X placement."""
        if self.source_spatial_domain.spatial_rank < 2:
            return None
        candidate_axes = self.undeclared_axes(data)
        if len(candidate_axes) < 2:
            return None
        return candidate_axes[-2], candidate_axes[-1]

    def payload_axes(self, data: Any) -> tuple[AxisSpec, ...]:
        """Return one declared dimension per axis of ``data``."""
        ndim = array_geometry(data).ndim
        resolved: dict[int, AxisSpec] = dict(self.axes.indices(ndim))
        def _attach_leading_plane(leading_axis: type[RuntimePlaneAxis]) -> None:
            if 0 in resolved:
                raise ValueError("Image metadata declares its leading plane axis twice.")
            resolved[0] = RuntimePlaneAxisSpec(leading_axis.name)

        self.plane_axis.when_leading(_attach_leading_plane)
        candidates = tuple(axis for axis in range(ndim) if axis not in resolved)
        names = self.source_spatial_domain.axis_names
        spatial = candidates[len(candidates) - len(names):] if names else ()
        if len(spatial) == len(names):
            for axis, name in zip(spatial, names, strict=True):
                resolved[axis] = SpatialAxisSpec(name)
        return tuple(resolved.get(axis, UndeclaredAxisSpec()) for axis in range(ndim))

    def declares_colour_samples_plane(self, data: Any) -> bool:
        """Return whether this payload declares one colour-sampled image plane."""
        return self.axis_index(ColourAxis, data) is not None and self.plane_axis.choose_by_leading(
            leading=False, unstacked=True
        )

    def declares_colour_samples_stack(self, data: Any) -> bool:
        """Return whether this payload declares a plane stack of colour-sampled images."""
        return self.axis_index(ColourAxis, data) is not None and self.plane_axis.choose_by_leading(
            leading=True, unstacked=False
        )

    def spatial_shape_yx(self, data: Any) -> tuple[int, int] | None:
        """Return the planar Y/X shape from the declared spatial axes."""
        axes = self.spatial_axes_yx(data)
        if axes is None:
            return None
        shape = array_geometry(data).shape
        return shape[axes[0]], shape[axes[1]]

    @property
    def has_leading_intensity_axis(self) -> bool:
        """Bind intensity projection to the existing image-axis declaration."""
        return self.plane_axis.choose_by_leading(leading=True, unstacked=False)

    def require_leading_intensity_axis(self) -> None:
        """Keep numerical normalization inside the existing image-axis domain."""
        self.require_leading_plane_axis(
            "Leading intensity normalization requires a declared plane axis."
        )
        self.axes.after_leading_axis_removed()


class SourcePlaneIndicesPresence(ABC):
    """Presence family for source_plane_indices in ImagePayloadMetadata.for_grouped_source_plane_projection."""

    @abstractmethod
    def for_source_plane_indices_for_grouped_source_plane_projection(
        self,
        runtime_plane_index: int,
        metadata: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        """Apply source_plane_indices presence in ImagePayloadMetadata.for_grouped_source_plane_projection."""
        ...

    @classmethod
    def from_optional(cls, value: tuple[int, ...] | None) -> SourcePlaneIndicesPresence:
        return AbsentSourcePlaneIndicesPresence() if value is None else HeldSourcePlaneIndicesPresence(value)


@dataclass(frozen=True)
class AbsentSourcePlaneIndicesPresence(SourcePlaneIndicesPresence):
    """Absent `SourcePlaneIndicesPresence` carrying no value."""

    def for_source_plane_indices_for_grouped_source_plane_projection(
        self,
        runtime_plane_index: int,
        metadata: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        return metadata.for_source_plane(runtime_plane_index)


@dataclass(frozen=True)
class HeldSourcePlaneIndicesPresence(SourcePlaneIndicesPresence):
    """Held `SourcePlaneIndicesPresence` carrying its present value."""

    value: tuple[int, ...]

    def for_source_plane_indices_for_grouped_source_plane_projection(
        self,
        runtime_plane_index: int,
        metadata: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        if len(self.value) == 1:
            return metadata.for_source_plane(self.value[0])
        if not self.value:
            if metadata.has_plane_specific_values:
                raise ValueError(f'Cannot assign one image metadata record to a runtime plane that represents multiple source planes: {self.value!r}.')
            return metadata
        return metadata.for_source_planes(self.value)


@dataclass(slots=True)
class ImagePayloadMetadata(
    SourceImageProvenanceFields,
    ImagePayloadAxisFields,
    ImagePayloadIntensityFields,
    SourceSpatialDomainFields,
    SourceVoxelSpacingFields,
    PlaneMetadata,
):
    """Generic source-image metadata that should travel with runtime pixels."""

    physical_border_edges_yx: PhysicalBorderEdgesYX = None
    mask_defines_border: bool | None = None
    axes: PayloadAxes = field(
        default_factory=PayloadAxes, metadata={ViewerWireField.IMAGE_METADATA: True}
    )
    plane_axis: type[RuntimePlaneAxis] = field(
        default=NoPlaneAxis, metadata={ViewerWireField.IMAGE_METADATA: True}
    )

    @classmethod
    def viewer_field_names(cls) -> frozenset[str]:
        """Derive the viewer projection from its actual metadata declarations."""
        return frozenset(
            member.name
            for member in fields(cls)
            if member.metadata.get(ViewerWireField.IMAGE_METADATA, False)
        )

    def require_source_image_pixels(self, data: Any) -> None:
        """Validate decoded pixels against declared XY placement and dtype."""
        self.source_spatial_domain.require_image_window(data.shape)
        if self.source_dtype is not None and np.dtype(self.source_dtype) != data.dtype:
            raise ValueError(
                "Exported image pixels conflict with their declared dtype."
            )

    def singleton_plane_projection(self) -> RuntimePlaneAxisValueProjection | None:
        """Select a declared leading axis only with one exact runtime source plane."""
        plane_count = self.source_provenance.source_plane_count
        if plane_count != 1:
            return None
        return self.plane_axis.when_leading(
            lambda leading_axis: RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=leading_axis,
                axis_size=plane_count,
                plane_index=0,
                source_aliases=self.source_image_names,
            )
        )

    def to_viewer_image_metadata(self) -> ViewerWireMapping:
        return ViewerWirePayload.mapping(
            {
                name: to_jsonable(getattr(self, name))
                for name in self.viewer_field_names()
            },
            context="viewer image metadata",
        )

    @classmethod
    def from_viewer_image_metadata(
        cls, values: Mapping[str, object]
    ) -> ImagePayloadMetadata:
        """Decode only declaration-owned viewer fields, never hidden source records."""
        if not isinstance(values, Mapping):
            raise TypeError("Viewer image metadata requires a mapping.")
        extras = set(values) - cls.viewer_field_names()
        if extras:
            raise ValueError(f"Undeclared viewer metadata fields: {sorted(extras)!r}.")
        return cls.from_mapping(values)

    @classmethod
    def from_mapping(cls, values: Mapping[str, object]) -> ImagePayloadMetadata:
        """Restore all declared metadata fields through their field codecs."""
        decoded = dict(values)
        if "source_provenance" in decoded:
            decoded["source_provenance"] = SourceImageProvenance.from_mapping(
                decoded["source_provenance"]
            )
        if "source_spatial_domain" in decoded:
            decoded["source_spatial_domain"] = SourceSpatialDomain.from_mapping(
                decoded["source_spatial_domain"]
            )
        if "axes" in decoded:
            decoded["axes"] = PayloadAxes.from_mapping(decoded["axes"])
        return dataclass_from_mapping(cls, decoded)

    def retained_plane_component_values(
        self,
    ) -> dict[str, tuple[SourceMetadataScalar, ...]]:
        """Derive varying source coordinates of the retained nominal plane axis.

        Source provenance can also describe contributors after a projection.
        Only a retained plane-axis declaration makes those coordinates a pixel
        axis; artifact storage/grouping axes do not declare that image domain.
        """

        return self.plane_axis.when_leading(
            lambda _axis: self.source_provenance.varying_plane_component_values(
                AxisFamily.active().axes
            )
        ) or {}

    @classmethod
    def for_array(
        cls,
        array: Any,
        *,
        source_path: str | None = None,
    ) -> ImagePayloadMetadata:
        """Build metadata from an image array's source dtype."""
        import numpy as np

        dtype = np.asarray(array).dtype
        return cls(
            intensity_scale=image_intensity_scale_for_dtype(dtype),
            source_dtype=str(dtype),
            source_path=source_path,
        )

    @classmethod
    def for_array_payload(
        cls,
        array: Any,
        *,
        source_path: str | None = None,
    ) -> ImagePayloadMetadata:
        """Build source metadata from an arraybridge-detectable payload."""
        memory_type = detect_memory_type(array)
        dtype = array.dtype
        if memory_type == MemoryType.NUMPY.value:
            intensity_scale = image_intensity_scale_for_dtype(dtype)
        else:
            intensity_scale = None
        return cls(
            intensity_scale=intensity_scale,
            source_dtype=str(dtype),
            source_path=source_path,
        )

    def __post_init__(self, *source_provenance_values: object) -> None:
        self.absorb_explicit_source_provenance(source_provenance_values)
        self.normalize_metadata_fields()

    def normalize_metadata_fields(self) -> None:
        """Normalize this metadata's typed fields in their constructor effect order."""
        self.source_voxel_spacing = self.source_voxel_spacing.with_missing_from(
            SourceVoxelSpacing.from_source_metadata(MetadataPresence5.from_optional(self.source_component_metadata))
        )
        self.normalize_source_provenance_fields()
        self.normalize_source_spatial_domain_fields()
        self.normalize_source_voxel_spacing_fields()
        self.plane_axis = RuntimePlaneAxis.require_member(self.plane_axis)

    @property
    def has_values(self) -> bool:
        """Return whether this metadata carries any semantic image facts."""
        return any(
            (
                self.intensity_scale is not None,
                self.source_dtype is not None,
                self.source_path is not None,
                self.source_component_metadata is not None,
                self.unit_interval_intensity is not None,
                bool(self.source_plane_intensity_scales),
                bool(self.source_plane_dtypes),
                self.source_image_provenance_planes.has_values,
                self.source_spatial_domain.has_values,
                self.source_voxel_spacing.has_values,
                self.physical_border_edges_yx is not None,
                self.mask_defines_border is not None,
                bool(self.source_image_names),
                self.axes.has_values,
                self.plane_axis.choose_by_leading(leading=True, unstacked=False),
            )
        )

    def attach_to(self, payload: ImagePayload) -> ImagePayload:
        """Attach this metadata to image pixels, wrapping bare pixels once."""
        return ImagePayload.of(payload).with_metadata(self)

    def attach_source_context_to(self, payload: ImagePayload) -> ImagePayload:
        """Attach source context while retaining the payload's declared array axes."""

        return self.replace_fields(
            axes=payload.metadata.axes,
            plane_axis=payload.metadata.plane_axis,
        ).attach_to(payload)

    def derive_payload(
        self,
        source_payload: ImagePayload,
        data: ImagePayload,
        *,
        plane_projection: RuntimePlaneAxisValueProjection | None = None,
    ) -> ImagePayload:
        """Project this source metadata and mask onto derived image data."""
        source_shape_yx = self.spatial_shape_yx(source_payload)
        output_metadata = data.metadata
        output_shape_yx = output_metadata.spatial_shape_yx(data)
        same_spatial_domain = (
            source_shape_yx is not None
            and output_shape_yx is not None
            and source_shape_yx == output_shape_yx
        )
        metadata = output_metadata.source_spatial_domain.preserve_or_clear_metadata(
            self._derived_metadata(data, plane_projection),
            same_spatial_domain=same_spatial_domain,
        )
        output_mask = data.mask
        if output_mask is None and same_spatial_domain:
            output_mask = project_image_mask_to_data_domain(
                source_payload.mask,
                data.data,
                metadata=metadata,
            )
        return metadata.payload_with(data.data, output_mask)

    def _derived_metadata(
        self,
        data: ImagePayload,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> ImagePayloadMetadata:
        output_metadata = data.metadata.with_indexed_source_plane_provenance(None)
        source_metadata = self.with_indexed_source_plane_provenance(None)
        output_metadata_is_authoritative = output_metadata.has_values
        declared_output_axis = (
            output_metadata.plane_axis
            if output_metadata_is_authoritative
            else source_metadata.plane_axis
        )
        if plane_projection is None:
            declared_axis = declared_output_axis.when_leading(
                lambda axis: axis
            ) or source_metadata.plane_axis.when_leading(lambda axis: axis)
            if declared_axis is not None:
                raise ValueError(
                    "Derived image payload carries a declared plane axis but the "
                    "invocation supplied no plane projection: "
                    f"{declared_axis.name!r}."
                )
        if plane_projection is not None:
            source_metadata, output_metadata = (
                plane_projection.validate_derived_image_metadata(
                    source_metadata=source_metadata,
                    output_metadata=output_metadata,
                    declared_output_axis=declared_output_axis,
                    data=data,
                )
            )
        # Read current source fields before deriving the output. This private
        # snapshot owns its stripped axes; no intermediate image is published.
        source_context = source_metadata.replace_fields(plane_axis=NoPlaneAxis)
        data.strip_source_axes_if_not_inherited(source_context)
        # Take current output calibration and geometry before replacing stale
        # source identity. These fields belong to the returned pixel domain.
        metadata = output_metadata.with_source_spatial_context_from(source_context)
        if source_metadata.source_provenance.has_values:
            # The source owns derived-image provenance. Do not merge every
            # output plane into a value that this source identity supersedes.
            source_provenance = (
                source_metadata.source_provenance.with_derived_source_image_names(
                    output_metadata.source_image_names
                    or source_metadata.source_image_names
                )
            )
        else:
            source_provenance = metadata.source_provenance.with_missing_from(
                source_context.source_provenance
            )
        return metadata.replace_fields(
            source_provenance=source_provenance,
            axes=(
                metadata.axes if metadata.axes.has_values else source_context.axes
            ),
            plane_axis=declared_output_axis,
            **metadata._missing_intensity_fields(source_metadata),
        )

    def project_channel_payload(
        self,
        source_payload: ImagePayload,
        source_data: Any,
        channel_index: int,
        *,
        channel_data: Any | None = None,
        channel_axis: int = 0,
    ) -> ImagePayload:
        """Project one channel while preserving metadata and mask semantics."""
        if channel_data is None:
            channel_data = ImageMaskDomain.channel_axis_slice(
                source_data,
                channel_axis=channel_axis,
                channel_index=channel_index,
            )
        colour_axis = self.axis_index(ColourAxis, source_data)
        projected_axis = channel_axis % array_geometry(source_data).ndim
        metadata = (
            self.for_source_plane(channel_index)
            if self.has_plane_specific_values
            else self
        )
        if colour_axis == projected_axis:
            metadata = metadata.without_axis(ColourAxis)
        mask = source_payload.mask
        if mask is not None:
            mask = ImageMaskDomain.projected_channel_mask(
                mask,
                source_data=source_data,
                channel_data=channel_data,
                channel_index=channel_index,
                channel_axis=channel_axis,
            )
        return metadata.payload_with(channel_data, mask)

    def has_complete_source_identity(
        self,
        payload: ImagePayload,
        plane_projection: RuntimePlaneAxisValueProjection | None = None,
    ) -> bool:
        """Validate source identity against declared runtime-plane semantics."""
        planes = self.source_image_provenance_planes
        if (
            plane_projection is not None
            and plane_projection.requires_multi_plane_source_identity(self.plane_axis)
        ):
            return False
        if plane_projection is not None:
            def _validate_leading(leading_axis: type[RuntimePlaneAxis]) -> bool:
                if leading_axis is not plane_projection.axis:
                    raise ValueError(
                        "Image payload plane declaration conflicts with the execution "
                        f"projection: {leading_axis!r} != {plane_projection.axis!r}."
                    )
                plane_projection.validate_shape(
                    payload.geometry.shape,
                    value_name="Source-identified image payload",
                )
                return planes.count == plane_projection.axis_size

            leading_ok = self.plane_axis.when_leading(_validate_leading)
            if leading_ok is False:
                return False
        if planes.has_values:
            return all(plane.addressable for plane in planes.planes)
        return self.source_provenance.source_identity.addressable

    @classmethod
    def compose(
        cls,
        payloads: Sequence[ImagePayload],
        *,
        mode: type[RuntimePlaneAxis] = RuntimeSlicePlaneAxis,
        source_metadata: Sequence[ImagePayloadMetadata] | None = None,
    ) -> ImagePayloadMetadata:
        """Compose metadata for payloads assembled on a new leading axis."""
        return _ImagePayloadMetadataComposer(
            payloads=tuple(payloads),
            mode=mode,
            source_metadata_override=source_metadata,
            metadata_type=cls,
        ).compose()


    def mask_domain(self, data: Any) -> ImageMaskDomain:
        """Return the mask domain declared for this payload."""
        spatial_axes_yx = (
            self.spatial_axes_yx(data)
            if self.source_spatial_domain.source_shape_yx is not None
            else None
        )
        shape = array_geometry(data).shape
        return ImageMaskDomain(
            shape,
            tuple(sorted(self.axes.indices(len(shape)))),
            self.plane_axis,
            spatial_axes_yx,
        )

    def persists_whole_image(self) -> bool:
        """Keep intrinsic pixels whole, excluding a distinct image-binding axis."""
        return (
            self.source_spatial_domain.persists_whole_image()
            and self.plane_axis.keeps_image_whole
        )

    def for_leading_source_plane(self, plane_index: int) -> ImagePayloadMetadata:
        """Project metadata after explicitly removing its leading plane axis."""
        return LeadingSourcePlaneMetadataProjection(self, plane_index).project()

    def without_leading_plane_axis(
        self, *, projection: ImageMetadataProjection | None = None
    ) -> ImagePayloadMetadata:
        """Remove an axis through the projection's declared result ownership."""
        self.require_leading_plane_axis(
            "Image metadata has no leading plane axis to remove."
        )
        axes = self.axes.after_leading_axis_removed()
        if projection is None:
            projection = LeadingPlaneAxisMetadataProjection(self)
        projected = projection.project_source_provenance(
            self, self.source_provenance.with_runtime_planes_as_contributors()
        )
        self.plane_axis.for_one_plane_per_runtime_slice_without_leading_plane_axis(projected)
        projected.plane_axis = NoPlaneAxis
        projected.axes = axes
        projected.source_plane_intensity_scales = ()
        projected.source_plane_dtypes = ()
        projected.unit_interval_intensity = self.project_intensity_proof(AbsentPlaneIndexPresence())
        projected.normalize_metadata_fields()
        return projected

    def collapse_leading_plane_axis(self) -> ImagePayloadMetadata:
        """Return scalar metadata after reducing every plane of the leading axis."""

        collapsed = self.without_leading_plane_axis()
        return collapsed.with_source_provenance(
            collapsed.source_provenance.with_common_scalar_identity_from_planes()
        )

    @property
    def has_plane_specific_values(self) -> bool:
        """Return whether selecting a payload plane can change metadata."""
        return any(
            (
                bool(self.source_plane_intensity_scales),
                bool(self.source_plane_dtypes),
                bool(self.source_plane_unit_interval_intensity_scales),
                self.source_provenance.source_plane_count > 0,
                len(self.source_image_names) > 1,
            )
        )

    @property
    def source_image_paths(self) -> tuple[str, ...]:
        """Return paths from exact source identities represented by this payload."""
        return tuple(
            dict.fromkeys(_item for identity in self.source_provenance.represented_source_identities for _item in identity.for_identity_source_image_paths())
        )

    @property
    def source_plane_metadata_count(self) -> int:
        """Return the cardinality represented by plane-specific metadata."""
        return max(
            1,
            self.source_provenance.source_plane_count,
            len(self.source_plane_intensity_scales),
            len(self.source_plane_dtypes),
            len(self.source_plane_unit_interval_intensity_scales),
        )

    def source_metadata_by_payload(self) -> tuple[ImagePayloadMetadata, ...]:
        """Return one scalar metadata record per represented source plane."""
        if (
            self.source_plane_metadata_count == 1
            and not self.source_provenance.source_plane_count
        ):
            return (self,)
        return tuple(
            self.for_source_plane(plane_index)
            for plane_index in range(self.source_plane_metadata_count)
        )

    def payload_with(self, data: Any, mask: Any | None = None) -> ImagePayload:
        """Return the image payload that carries this metadata and mask on ``data``."""
        if mask is not None:
            return MaskedImagePayload(data=data, mask=mask, metadata=self)
        if self.has_values:
            return ImageMetadataPayload(data=data, metadata=self)
        return PlainImagePayload(data)

    def for_source_plane(self, plane_index: int) -> ImagePayloadMetadata:
        """Return metadata for one source plane sliced from a stacked payload."""
        return SourcePlaneImageMetadataProjection(self, plane_index).project()

    def for_source_planes(
        self,
        plane_indices: Sequence[int],
    ) -> ImagePayloadMetadata:
        """Return metadata projected to an ordered group of source planes."""
        normalized_indices = tuple(int(index) for index in plane_indices)
        if not normalized_indices:
            raise ValueError("Source-plane metadata projection cannot be empty.")
        if not self.has_plane_specific_values:
            return self
        invalid_indices = tuple(
            index
            for index in normalized_indices
            if index < 0 or index >= self.source_plane_metadata_count
        )
        if invalid_indices:
            raise IndexError(
                "Source-plane metadata projection indices must be within "
                f"0..{self.source_plane_metadata_count - 1}; got "
                f"{invalid_indices!r}."
            )
        if len(normalized_indices) == 1:
            return self.for_source_plane(normalized_indices[0])
        return self.with_source_provenance(
            self.source_provenance.for_source_planes(normalized_indices)
        ).replace_fields(
            source_plane_intensity_scales=_tuple_values_at_indices(
                self.source_plane_intensity_scales,
                normalized_indices,
            ),
            source_plane_dtypes=_tuple_values_at_indices(
                self.source_plane_dtypes,
                normalized_indices,
            ),
            unit_interval_intensity=(
                None
                if self.unit_interval_intensity is None
                else self.unit_interval_intensity.for_source_planes(normalized_indices)
            ),
        )

    def project_declared_source_image(
        self,
        payload: ImagePayload,
        source_image_name: str,
    ) -> ImagePayload:
        """Project pixels and metadata to one exact declared source image."""

        source_plane_selection = self.source_provenance.source_plane_selection(
            source_image_name
        )
        if source_plane_selection is None:
            raise ValueError(
                f"Image metadata does not represent declared source image "
                f"{source_image_name!r}; represented names are "
                f"{self.source_provenance.represented_source_image_names!r}, "
                "with provenance planes "
                f"{self.source_image_provenance_planes.identity!r}."
            )
        return self.project_source_planes(payload, source_plane_selection)

    def project_source_planes(
        self,
        payload: ImagePayload,
        source_plane_selection: tuple[int, ...],
    ) -> ImagePayload:
        """Project selected provenance planes through their declared pixel axis."""
        if not source_plane_selection:
            return self.attach_to(payload)
        complete_source_axis = tuple(range(self.source_provenance.source_plane_count))
        def _project_unstacked(_axis: type[RuntimePlaneAxis]) -> ImagePayload:
            if source_plane_selection == complete_source_axis:
                return self.attach_to(payload)
            channel_axis = self.axis_index(ColourAxis, payload)
            if channel_axis is not None:
                if len(source_plane_selection) != 1:
                    raise ValueError(
                        "Declared source-image channel projection requires exactly "
                        f"one channel; got source planes {source_plane_selection!r} "
                        "for the requested source selection."
                    )
                return self.project_channel_payload(
                    payload,
                    payload.data,
                    source_plane_selection[0],
                    channel_axis=channel_axis,
                )
            raise ValueError(
                "Declared source-image payload projection requires a declared "
                "plane or channel axis."
            )

        unstacked_result = self.plane_axis.when_unstacked(_project_unstacked)
        if unstacked_result is not None:
            return unstacked_result
        axis_projection = RuntimePlaneAxisValueProjection.preserve(
            axis=self.plane_axis,
            axis_size=self.source_provenance.source_plane_count,
            source_aliases=self.source_image_names,
        )
        axis_projection.validate_shape(
            payload.geometry.shape,
            value_name="Declared source-image payload",
        )
        if source_plane_selection == complete_source_axis:
            return self.attach_to(payload)

        projected_planes = tuple(
            payload.value_for_slice(axis_projection.selected_plane(plane_index))
            for plane_index in source_plane_selection
        )
        if len(projected_planes) == 1:
            return projected_planes[0]
        from openhcs.core.payload.aligned_image_payload import stack_image_payloads

        return stack_image_payloads(
            projected_planes,
            metadata_mode=self.plane_axis,
        )

    def with_indexed_source_plane_provenance(
        self,
        expected_plane_count: int | None,
    ) -> ImagePayloadMetadata:
        """Expand scalar source-plane metadata into per-plane provenance."""
        source_provenance = SourcePlaneIndexedProvenanceExpansion(
            self.source_provenance,
            expected_plane_count=expected_plane_count,
        ).expanded()
        if (
            source_provenance is self.source_provenance
            or source_provenance == self.source_provenance
        ):
            return self
        return self.with_source_provenance(source_provenance)

    def for_grouped_source_plane_projection(
        self,
        *,
        source_plane_indices: SourcePlaneIndicesPresence,
        runtime_plane_index: int,
        runtime_plane_count: int | None = None,
    ) -> ImagePayloadMetadata:
        """Return metadata for a runtime plane that may group source planes."""
        metadata = self.with_indexed_source_plane_provenance(runtime_plane_count)
        return source_plane_indices.for_source_plane_indices_for_grouped_source_plane_projection(runtime_plane_index, metadata)


    def without_spatial_domain(self) -> ImagePayloadMetadata:
        """Return metadata with invalidated source-spatial placement removed."""
        return self.replace_fields(
            source_spatial_domain=SourceSpatialDomain(),
            source_voxel_spacing=self.source_voxel_spacing,
            physical_border_edges_yx=None,
            mask_defines_border=None,
        )

    def object_label_source_spatial_domain(self) -> SourceSpatialDomain:
        """Return this metadata's object-label source-image coordinate domain."""
        return self.source_spatial_domain.with_value_name(
            OBJECT_LABEL_SOURCE_SPATIAL_VALUE_NAME,
        )

    def _source_spatial_context_fields(
        self,
        source: ImagePayloadMetadata,
    ) -> dict[str, Any]:
        spatial_domain = self.source_spatial_domain.with_missing_from(
            source.source_spatial_domain
        )
        return {
            "source_spatial_domain": spatial_domain,
            "source_voxel_spacing": self.source_voxel_spacing.with_missing_from(
                source.source_voxel_spacing
            ),
            "physical_border_edges_yx": (
                self.physical_border_edges_yx
                if self.physical_border_edges_yx is not None
                else source.physical_border_edges_yx
            ),
            "mask_defines_border": (
                self.mask_defines_border
                if self.mask_defines_border is not None
                else source.mask_defines_border
            ),
        }

    def with_source_spatial_context_from(
        self,
        source: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        """Fill missing source-image geometry without changing provenance."""
        return self.replace_fields(**self._source_spatial_context_fields(source))

    def with_source_context_from(
        self,
        source: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        """Fill missing source-image identity and spatial context from a source."""
        fallback_provenance = source.source_provenance
        # Scalar context cannot collapse coordinates that vary across this
        # payload's represented source planes, including runtime stacks.
        varying = self.source_provenance.varying_plane_component_values(
            AxisFamily.active().axes
        )
        fallback_scalar = fallback_provenance.source_component_metadata
        if varying and fallback_scalar is not None:
            # A source without scalar component metadata keeps declaring none.
            fallback_provenance = fallback_provenance.with_source_component_metadata(
                {
                    key: value
                    for key, value in fallback_scalar.items()
                    if key not in varying
                }
            )
        source_provenance = self.source_provenance.with_missing_from(
            fallback_provenance
        )
        axes = self.axes if self.axes.has_values else source.axes
        plane_axis = self.plane_axis.combine_plane_axis(source.plane_axis)
        return self.replace_fields(
            source_provenance=source_provenance,
            **self._source_spatial_context_fields(source),
            axes=axes,
            plane_axis=plane_axis,
        )

    def _missing_intensity_fields(
        self,
        source: ImagePayloadMetadata,
    ) -> dict[str, Any]:
        return {
            field_info.name: getattr(self, field_info.name) or getattr(source, field_info.name)
            for field_info in fields(ImagePayloadIntensityFields)
        }

    def with_missing_intensity_from(
        self,
        source: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        """Fill missing pixel-type and intensity metadata from a source payload."""
        return self.replace_fields(**self._missing_intensity_fields(source))

    def with_source_provenance(
        self,
        source_provenance: SourceImageProvenance,
    ) -> ImagePayloadMetadata:
        """Return metadata with source-image provenance replaced atomically."""
        return self.replace_fields(source_provenance=source_provenance)

    def with_source_component_metadata(
        self,
        source_component_metadata: SourceComponentMetadata | None,
    ) -> ImagePayloadMetadata:
        """Return metadata with only scalar source component metadata changed."""
        return self.with_source_provenance(
            self.source_provenance.with_source_component_metadata(
                source_component_metadata
            )
        )

    def physical_border_edges_for_shape(
        self,
        image_shape_yx: Sequence[int],
    ) -> tuple[bool, bool, bool, bool]:
        """Return which local image edges are true source-image edges.

        Edge tuple order is ``(top, bottom, left, right)``. Missing spatial
        metadata means the current image is treated as the full physical image,
        preserving historical behavior for plain arrays.
        """
        if self.physical_border_edges_yx is not None:
            return tuple(bool(edge) for edge in self.physical_border_edges_yx)
        return self.source_spatial_domain.physical_border_edges_for_shape(
            image_shape_yx
        )

    def with_spatial_crop(
        self,
        *,
        input_shape_yx: Sequence[int],
        output_shape_yx: Sequence[int],
        offset_yx: tuple[int, int],
        physical_border_edges_yx: PhysicalBorderEdgesYX = None,
    ) -> ImagePayloadMetadata:
        """Return metadata for a crop of this image payload."""
        output_shape = _source_spatial_shape_pair(output_shape_yx, "output_shape_yx")
        spatial_domain = self.source_spatial_domain.with_spatial_crop(
            input_shape_yx=input_shape_yx,
            output_shape_yx=output_shape_yx,
            offset_yx=offset_yx,
        )
        if physical_border_edges_yx is None:
            physical_border_edges_yx = spatial_domain.physical_border_edges_for_shape(
                output_shape
            )
        return self.replace_fields(
            source_spatial_domain=spatial_domain,
            physical_border_edges_yx=tuple(
                bool(edge) for edge in physical_border_edges_yx
            ),
        )

    def with_spatial_resize(
        self,
        output_shape_yx: Sequence[int],
    ) -> ImagePayloadMetadata:
        """Return metadata in the local coordinate domain created by a resize."""

        return self.replace_fields(
            source_spatial_domain=self.source_spatial_domain.with_spatial_resize(
                output_shape_yx
            ),
            physical_border_edges_yx=(True, True, True, True),
            mask_defines_border=None,
        )

    def with_materialized_source_domain(
        self,
        target_domain: SourceSpatialDomain,
    ) -> ImagePayloadMetadata:
        """Return metadata after pixels are expanded to source-image XY."""
        return self.replace_fields(
            source_spatial_domain=(
                self.source_spatial_domain.as_materialized_source_domain(target_domain)
            ),
            physical_border_edges_yx=(True, True, True, True),
        )

    def for_metadata_composed_unit_interval_intensity(self) -> bool:
        """Handle metadata presence for _ImagePayloadMetadataComposer.composed_unit_interval_intensity."""
        return self.unit_interval_intensity is not None


class ImagePayload(RuntimeArrayPayload, RuntimeSliceProjectableValue, SpatiallyPlacedValue, DebugValueFactProvider):
    """A tensor payload: pixels with their metadata, mask and declared axes.

    Every image value inside the runtime is an ``ImagePayload``. A bare array
    becomes one exactly once, through :meth:`of`, where it enters: a processing
    function's primary argument, a function's return value, a file loader.
    """

    @property
    @abstractmethod
    def data(self) -> Any:
        """Return concrete pixels in the payload's declared image domain."""

    @property
    @abstractmethod
    def metadata(self) -> ImagePayloadMetadata:
        """Return the image metadata attached to this payload."""

    @property
    def image_metadata(self) -> ImagePayloadMetadata:
        return self.metadata

    @property
    def array_data(self) -> Any:
        return self.data

    @property
    def mask(self) -> Any | None:
        """Return the validity mask this payload carries, if any."""
        return None

    @property
    def geometry(self) -> ArrayGeometry:
        """Inspect the image domain; structured payloads derive it from slices."""
        return ArrayGeometry.require_from_value(self.data, value_name="Image payload")

    @property
    def memory_type(self) -> str:
        """Return the actual pixel placement; structured payloads may derive it."""
        return detect_memory_type(self.data)

    @property
    def axes(self) -> tuple[AxisSpec, ...]:
        """Return one declared dimension per pixel axis."""
        return self.metadata.payload_axes(self)

    def strip_source_axes_if_not_inherited(self, source_context: ImagePayloadMetadata) -> None:
        """Clear source axes when this payload does not inherit them."""
        source_context.axes = PayloadAxes()

    @property
    def declared_plane_axis(self) -> type[RuntimePlaneAxis]:
        return self.metadata.plane_axis

    @property
    def invocation_plane_axis(self) -> type[RuntimePlaneAxis]:
        """Return the plane axis a callable invocation iterates over."""
        return self.metadata.plane_axis

    def debug_value_facts(
        self,
        plane_projector: RuntimePlaneAxisProjector | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        array_facts, _ = self.debug_array_facts()
        facts = list(array_facts)
        projection: RuntimePlaneAxisValueProjection | None = None
        metadata = self.metadata
        if metadata.has_values:
            facts.extend(
                (
                    f"source_dtype={metadata.source_dtype!r}",
                    f"axes={metadata.axes!r}",
                    f"source_plane_count={metadata.source_provenance.source_plane_count}",
                    f"source_image_name_count={len(metadata.source_image_names)}",
                )
            )
        def _leading_debug_facts(leading_axis: type[RuntimePlaneAxis]) -> int:
            nonlocal projection
            payload_shape = tuple(int(axis_size) for axis_size in self.shape)
            if plane_projector is not None and (
                leading_axis.for_one_plane_per_runtime_slice_debug_value_facts(plane_projector)
            ):
                projection = RuntimePlaneAxisValueProjection.from_projector(
                    ProjectorPresence.from_optional(plane_projector),
                    leading_axis,
                    metadata.source_image_names,
                )
            if projection is None:
                facts.append(f"plane_axis={leading_axis.name!r}")
            return payload_shape[0]

        declared_cardinality = metadata.plane_axis.when_leading(_leading_debug_facts)
        facts.extend(
            (
                f"declared_plane_axis={metadata.plane_axis.name!r}",
                f"declared_cardinality={declared_cardinality}",
            )
        )
        return facts, projection

    def copied(self, *, memory_type: str, device: Device) -> ImagePayload:
        """Copy pixels, mask and metadata into an independent buffer."""
        copied_data = stack_runtime_slices((self.data,), memory_type, device)[0]
        mask = self.mask
        copied_mask = (
            None if mask is None
            else stack_runtime_slices((mask,), memory_type, device)[0]
        )
        return self.metadata.replace_fields().payload_with(copied_data, copied_mask)

    @classmethod
    def of(cls, value: Any) -> ImagePayload:
        """Return ``value`` as an image payload, wrapping a bare array once."""
        if isinstance(value, ImagePayload):
            return value
        if isinstance(value, RuntimeSliceProjectableValue):
            raise TypeError(
                f"{type(value).__name__} is a runtime value, not an image payload."
            )
        return PlainImagePayload(value)

    def spatial_adapter(
        self,
        *,
        source_shape_override_yx: tuple[int, int] | None = None,
    ) -> Any:
        """Place this payload in the source domain its metadata declares."""

        del source_shape_override_yx
        return ImagePayloadSourceSpatialDomainAdapter.for_payload(self)

    def with_metadata(self, metadata: ImagePayloadMetadata) -> ImagePayload:
        """Attach ``metadata`` to this payload's existing pixels and mask."""
        return metadata.payload_with(self.data, self.mask)

    def with_pixels(
        self,
        data: Any,
        *,
        mask: Any | None = None,
        metadata: ImagePayloadMetadata | None = None,
    ) -> ImagePayload:
        """Replace pixels, keeping this payload's mask and metadata unless given."""
        resolved_metadata = self.metadata if metadata is None else metadata
        resolved_mask = project_image_mask_to_data_domain(
            self.mask if mask is None else mask,
            data,
            metadata=resolved_metadata,
        )
        return resolved_metadata.payload_with(data, resolved_mask)

    def wrap_raw_output(self, raw_data: object) -> object:
        if self.mask is None and not self.metadata.has_values:
            return raw_data
        return self.with_pixels(raw_data)

    def mask_for_data(self, data: Any, *, mask: Any | None = None) -> Any | None:
        """Return this payload's mask, or ``mask``, broadcast onto ``data``."""
        source_mask = self.mask if mask is None else mask
        projected_mask = project_image_mask_to_data_domain(
            source_mask, data, metadata=self.metadata,
        )
        if projected_mask is None:
            return None
        return self.metadata.mask_domain(data).broadcast_to_data(projected_mask)

    def slice_payload(
        self,
        data: Any,
        plane_index: int,
        *,
        plane_axis: type[RuntimePlaneAxis] = NoPlaneAxis,
    ) -> ImagePayload:
        """Attach one source plane of this payload's context to slice pixels."""
        metadata = self.metadata

        def _align_leading(leading_axis: type[RuntimePlaneAxis]) -> ImagePayloadMetadata:
            metadata.plane_axis.require_matching_if_leading(
                leading_axis,
                "Image slice projection axis conflicts with payload metadata: "
                f"{leading_axis.name!r} != {metadata.plane_axis.name!r}.",
            )
            if metadata.plane_axis is not leading_axis:
                return metadata.replace_fields(plane_axis=leading_axis)
            return metadata

        aligned_metadata = plane_axis.when_leading(_align_leading)
        if aligned_metadata is not None:
            metadata = aligned_metadata
        return ImagePayloadSliceProjector(
            mask=self.mask,
            metadata=metadata,
        ).payload_for_slice(data, plane_index)

    def intensity_scale(self, *, channel_index: int = 0) -> float | None:
        """Return the best semantic intensity scale for these pixels."""
        metadata_scale = self.metadata.intensity_scale_for_source_plane(channel_index)
        if metadata_scale is not None and metadata_scale > 0:
            return float(metadata_scale)
        return image_intensity_scale_for_dtype(self.dtype)

    def normalize_intensity_payload(
        self, *, dtype: Any = None, channel_index: int = 0,
    ) -> ImagePayload:
        """Normalize through the metadata-owned numerical policy."""
        return self.metadata.normalize_intensity_payload(
            self, dtype=dtype, channel_index=channel_index,
        )

    def project_declared_source(self, source_image_name: str) -> ImagePayload:
        """Return the pixels of one declared source image this payload represents."""
        return self.metadata.project_declared_source_image(self, source_image_name)

    # -- main-flow outputs ------------------------------------------------------

    @property
    def declares_whole_image_output(self) -> bool:
        """Whether a main-flow output publishes this payload as one whole image."""
        return (
            self.metadata.plane_axis.choose_by_leading(leading=False, unstacked=True)
            or self.metadata.persists_whole_image()
        )

    def keeps_whole_as_single_member(
        self, *, declared_plane_axis: type[RuntimePlaneAxis],
    ) -> bool:
        """Whether this payload, alone in a cohort, is passed on without a new leading axis.

        Only a member that already spans the cohort axis stays whole: a
        persisted whole image (volume), or a member saved with its declared
        plane axis. A member that declares no plane axis is composed on the
        runtime-slice axis exactly as it is in a cohort of several, so the
        rank a callable receives never depends on how many files matched.
        """
        return self.metadata.persists_whole_image() or (
            declared_plane_axis.choose_by_leading(
                leading=declared_plane_axis is self.metadata.plane_axis,
                unstacked=False,
            )
        )

    def attach_main_output_contexts(
        self,
        projected: tuple[tuple[Any, Any], ...],
        scope: Any,
        matching_files: Sequence[str],
    ) -> tuple[tuple[Any, Any], ...]:
        """Pair projected main-output slices with step/producer output contexts."""
        return scope.attach_default_main_output_contexts(projected, matching_files)

    def resolve_passed_through_records(
        self,
        scope: Any,
        matching_files: Sequence[str],
        num_outputs: int,
    ) -> tuple[Any, ...] | None:
        """Return producer output records when main-flow outputs pass through unchanged."""
        return scope.default_passed_through_records(matching_files, num_outputs)

    def qualify_output_identity(
        self,
        output_identity: Any,
        output_context: Any,
        passthrough_identity: Any,
    ) -> Any:
        """Apply any filename qualifier owned by this output or passthrough producer."""
        del output_identity, output_context
        return passthrough_identity

    def plane_axis_for_output_context(self, context: Any) -> type[RuntimePlaneAxis]:
        """Return the plane axis one published output slice was taken along."""
        del context
        return self.metadata.plane_axis

    def main_output_slices(
        self, unstack: Callable[[Any], tuple[Any, ...]],
    ) -> tuple[tuple[ImagePayload, Any], ...]:
        """Split a main-flow output into published slices, each with its context.

        ``unstack`` splits raw pixels along the leading axis in the plan's
        output memory domain; it is used when no runtime-slice axis is declared.
        A context of None lets the runtime derive it from the step's outputs.
        """
        from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection

        projection = RuntimeSliceProjection.preserved_context_for_value(self)
        if projection is not None:
            return tuple(
                (self.value_for_slice(projection.selected_plane(index)), None)
                for index in range(projection.axis_size)
            )

        return tuple(
            (payload, None)
            for payload in unstack_image_payload_context(
                self,
                unstack(self.data),
                default_plane_axis=RuntimeSlicePlaneAxis,
            )
        )

    def output_stack_copy(
        self,
        projected_outputs: Sequence[tuple[Any, Any]],
        *,
        memory_type: str,
        device: Device,
    ) -> ImagePayload | None:
        """Return an independent buffer for the published output stack."""
        del projected_outputs
        if self.declares_whole_image_output:
            return self.copied(memory_type=memory_type, device=device)
        return self

    # -- derived image outputs ------------------------------------------------

    def contextualized_output(
        self,
        kind: Any,
        source: object,
        target: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> object:
        return kind.contextualize_image(source, self, target, plane_projection)

    def owns_complete_source_context(
        self, plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> bool:
        """Whether this returned output keeps, or fully declares, its source context."""
        return self.metadata.has_complete_source_identity(
            self, plane_projection,
        )

    def fill_source_context_from(self, source: ImagePayload) -> ImagePayload:
        """Fill missing source context on this output from ``source``."""
        return source.fill_output_source_context(self)

    def contextualize_from_source(
        self,
        source: ImagePayload,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> ImagePayload:
        """Attach ``source``'s image context to this derived output."""
        return source.metadata.derive_payload(
            source, self, plane_projection=plane_projection,
        )

    def with_undeclared_plane_axis(
        self, plane_projection: RuntimePlaneAxisValueProjection,
    ) -> ImagePayload:
        """Declare ``plane_projection``'s axis when this dense stack carries it undeclared."""
        metadata = self.metadata
        if (
            self.declared_plane_axis.choose_by_leading(leading=False, unstacked=True)
            and metadata.source_provenance.source_plane_count == plane_projection.axis_size
            and plane_projection.dense_shape_carries_axis(self.geometry.shape)
        ):
            return metadata.replace_fields(plane_axis=plane_projection.axis).attach_to(self)
        return self

    def requires_output_plane_contextualization(
        self,
        output: ImagePayload,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> bool:
        """Whether an output derived from this source must bind an undeclared axis."""
        del output, plane_projection
        return False

    def fill_output_source_context(self, output: ImagePayload) -> ImagePayload:
        """Fill an output's missing source context from this source."""
        output_metadata = output.metadata
        contextualized = output_metadata.with_source_context_from(
            self.metadata
        ).attach_source_context_to(output)
        if contextualized.metadata == output_metadata:
            return output
        return contextualized

    def contextualize_image_output(
        self,
        output: ImagePayload,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> ImagePayload:
        """Attach this source's image context to an output derived from it."""
        return output.contextualize_from_source(self, plane_projection)

    def object_label_output(
        self,
        source: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> Any:
        """Build object labels from these dense label pixels in ``source``'s domain."""
        from openhcs.core.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest

        return SourceImageObjectLabelBuildRequest(
            image=source,
            labels=self.data,
            plane_projection=plane_projection,
        ).payload()

    def alignment_slices(self) -> tuple[Any, ...]:
        """Return this payload split along its declared runtime-slice axis."""
        slice_count = self.runtime_slice_count()
        if slice_count is None:
            return (self,)
        projection = RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis, axis_size=slice_count,
        )
        return tuple(
            self.value_for_slice(projection.selected_plane(index))
            for index in range(slice_count)
        )

    # -- RuntimeSliceProjectableValue -------------------------------------

    def runtime_slice_count(self) -> int | None:
        return self.metadata.plane_axis.for_one_plane_per_runtime_slice_runtime_slice_count_3(self)

    def _leading_plane_count(self) -> int:
        geometry = self.geometry
        if geometry.ndim <= AxisFamily.active().payload_spatial_rank:
            raise RuntimeSliceProjectionDeclarationError(
                "Runtime-slice image payload must expose its declared plane axis "
                f"as the leading dimension, got shape {geometry.shape!r}."
            )
        return geometry.shape[0]

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> Any:
        if self.metadata.plane_axis is not context.axis:
            return self
        shape = self.geometry.shape
        context.validate_shape(shape, value_name="Image payload")
        plane_index = context.require_plane_index()
        context.validate_plane_index(plane_index, shape)
        return self.slice_payload(
            self.data[plane_index], plane_index, plane_axis=context.axis,
        )

    def aligned_value(self, resolver: Any) -> Any:
        return resolver.resolve_source_spatial_value(self)

    def measurement_source_spatial_adapter(self) -> SourceSpatialDomainAdapter | None:
        """Return the nominal source-domain adapter for a measurement image."""
        return SourceSpatialDomainAdapter.for_value(self)

    def source_projected_for_measurement(
        self,
        projection: RuntimePlaneAxisValueProjection,
    ) -> ImagePayload:
        """Project this payload's source planes for measurement alignment."""
        return self.value_for_slice(
            replace(
                projection,
                source_aliases=self.metadata.source_image_names,
            )
        )

    def projected_for_measurement_label_plane(
        self,
        projection: RuntimePlaneAxisValueProjection,
    ) -> ImagePayload | None:
        """Project this image onto the label plane axis when it shares that axis."""
        if self.metadata.plane_axis is not projection.axis:
            return None
        return self.source_projected_for_measurement(projection)

    def validate_slice_aligned_measurement_labels(self, labels: object) -> object:
        """Reject slice-aligned labels unless this image is an aligned stack."""
        del labels
        raise ValueError(
            "Runtime-slice-aligned labels require an AlignedImageStack "
            "measurement image."
        )

    def align_measurement_labels(
        self,
        labels: object,
        *,
        label_payload: object = None,
    ) -> object:
        """Project object labels into this measurement image's spatial domain."""
        del label_payload
        image_domain_adapter = self.measurement_source_spatial_adapter()
        if image_domain_adapter is None:
            return labels
        label_domain_adapter = SourceSpatialDomainAdapter.for_value(
            labels,
            source_shape_override_yx=image_domain_adapter.domain.source_shape_yx,
        )
        if label_domain_adapter is None:
            return labels
        return label_domain_adapter.value_in_payload_domain(image_domain_adapter)

    def object_label_measurement_reference(
        self,
        label_payload: object,
        request: object,
        adapter_fn: Callable[[ImagePayload], SourceSpatialDomainAdapter | None],
    ) -> ImagePayload:
        """Return the reference image selected by the object-label domain."""
        domain = label_payload.object_label_domain()
        return domain.scope.for_ids_per_plane_object_label_reference_image(
            label_payload,
            request,
            adapter_fn,
        )

    is_aligned_image_stack: ClassVar[bool] = False

    def validate_measurement_alignment(
        self,
        labels: object,
        *,
        label_payload: object,
        validate_dense_pair: Callable[..., None],
    ) -> None:
        """Validate shape agreement between this image and aligned object labels."""
        validate_dense_pair(self, labels, label_payload=label_payload)

    def dense_label_array(self) -> Any:
        """Return dense pixel/label array data owned by this payload."""
        return self.data

    def source_payload_for_label_projection(
        self,
        source_payload: Any,
        *,
        raw_labels: Any,
        dense_array_fn: Callable[[Any], Any],
    ) -> Any:
        """Return the label payload carrier updated with ``raw_labels`` when non-nominal."""
        if raw_labels is not dense_array_fn(source_payload):
            return source_payload.with_measurement_labels(raw_labels)
        return source_payload

    def projected_label_output(
        self,
        projected_payload: Any,
        *,
        dense_array_fn: Callable[[Any], Any],
    ) -> Any:
        """Return dense or nominal projected labels matching this receiver's kind."""
        return dense_array_fn(projected_payload)

    def variant_data_for_source_context(
        self,
        source_payload: Any,
        request_labels: Any,
        raw_labels: Any,
        replacement_fn: Callable[[Any, Any], Any],
    ) -> Any:
        """Resolve label variant data for measurement source-context attachment."""
        if raw_labels is request_labels:
            return source_payload.variant_data
        return replacement_fn(source_payload, raw_labels)

    def object_label_semantic_identity_items(self) -> tuple[tuple[str, Hashable], ...]:
        """Return semantic identity items when this payload is an ObjectLabelValue."""
        return ()

    def object_measurement_batch_group_key(
        self,
        object_spec: Any,
    ) -> tuple[Hashable, ...] | None:
        """Return an object-measurement batch key only for explicit ObjectLabelValues."""
        del object_spec
        return None

    def prepare_batch_object_intensity_labels(
        self,
        *,
        image_data: Any,
        slice_index: int | None,
        factory: Callable[..., Any],
    ) -> Any:
        """Prepare batch-shared intensity labels when this payload is an ObjectLabelValue."""
        del image_data, slice_index, factory
        return None

    def prepared_measurement_row_identity(self, identity_value: Any) -> Any:
        """Return ``identity_value`` only when this source is an ObjectLabelValue."""
        del identity_value
        return None

    def object_label_parent_voxel_spacing(self) -> SourceVoxelSpacing:
        """Return parent-image voxel spacing declared by an ObjectLabelValue."""
        return SourceVoxelSpacing()

    def object_label_runtime_slice_plane_count(self) -> int | None:
        """Return declared plane count when this payload is an ObjectLabelValue."""
        return None

    def overlay_objects_execution_mode(self, default: Any, full_stack: Any) -> Any:
        """Return execution mode requested by object-label domain scope."""
        del full_stack
        return default

    def restore_masked_planes(self, masked_planes: tuple[Any, ...]) -> Any:
        """Restore masked image planes through this payload's declared owner."""
        if len(masked_planes) == 1:
            return masked_planes[0]
        raise ValueError(
            "Multiple masked image planes require an AlignedImageStack owner; "
            f"got {len(masked_planes)} unowned planes."
        )

    def stacked_measurement_pixels(self) -> Any:
        """Return measurement pixel data stacked across slices when aligned."""
        return self.data

    def project_main_flow_input(
        self,
        spec: Any,
        *,
        primary_image_inputs: tuple[Any, ...],
    ) -> Any:
        """Project one exact callable input from this main-flow image payload."""
        metadata = self.metadata
        if (
            len(primary_image_inputs) == 1
            and primary_image_inputs[0] == spec
            and metadata.source_provenance.source_plane_count == 0
        ):
            return self
        return metadata.project_declared_source_image(self, spec.name)

    def project_stack_broadcast_source(
        self,
        source_ref: Any,
        *,
        module_name: str,
    ) -> Any:
        """Resolve one stack-broadcast source from this main-flow image payload."""
        del module_name
        return self.metadata.project_declared_source_image(self, source_ref.name)

    def parameter_edge_values(self, edge_count: int) -> tuple[Any, ...] | None:
        """Return per-edge input values when matching ``edge_count``."""
        return (self,) if edge_count == 1 else None

    def primary_input_payload_for_edge(
        self,
        spec_ref: Any,
        *,
        edge_count: int,
    ) -> Any:
        """Return the primary input payload bound to ``spec_ref``."""
        del spec_ref
        return self if edge_count == 1 else None

    def validate_measurement_plane_projection(
        self,
        plane_projection: RuntimePlaneAxisValueProjection,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Validate measurement plane projection against this payload's plane axis."""
        image_plane_axis = self.metadata.plane_axis
        if image_plane_axis.choose_by_leading(leading=False, unstacked=True):
            return None
        if image_plane_axis is not plane_projection.axis:
            raise ValueError(
                "Aligned measurement image plane axis conflicts with its "
                f"execution projection: {image_plane_axis.name!r} != "
                f"{plane_projection.axis.name!r}."
            )
        plane_projection.validate_shape(
            self.geometry.shape,
            value_name="Aligned measurement image",
        )
        return plane_projection

    def retained_primary_input_payloads(
        self,
        payloads: tuple[Any, ...],
    ) -> tuple[Any, ...]:
        """Return primary input payloads to retain when dense composition discarded contexts."""
        if len(payloads) == 1 and self is payloads[0]:
            return ()
        return tuple(payloads)

    def merge_named_image_outputs(
        self,
        replacement: Any,
        outputs: Any,
    ) -> Any:
        """Merge named image outputs when this carrier owns aligned slice contexts."""
        del outputs
        return replacement

    def merge_into_aligned_stack(
        self,
        current_image: Any,
        outputs: Any,
    ) -> Any:
        """Merge this replacement payload into an existing aligned stack."""
        del current_image, outputs
        return self

    def canonical_return_output_slices(
        self,
        *,
        canonical_specs: tuple[Any, ...],
        function_name: str,
        plane_projection: OptionalPresence[RuntimePlaneAxisValueProjection],
        slice_value_for_plane: Callable[[Any, RuntimePlaneAxisValueProjection], Any],
    ) -> tuple[Any, ...] | None:
        """Extract canonical return output slices, or None if already contextualized."""
        def _missing_projection() -> RuntimePlaneAxisValueProjection:
            raise RuntimeSliceProjectionDeclarationError(
                f"{function_name} declares {len(canonical_specs)} canonical "
                "outputs but returned a non-aligned payload without a "
                "compiled plane projection."
            )

        resolved_projection = plane_projection.or_else(_missing_projection)
        resolved_projection.require_complete_axis(
            message=(
                f"{function_name} declares {len(canonical_specs)} canonical "
                "outputs after the compiled plane projection already selected "
                "plane {plane_index}."
            ),
            error=RuntimeSliceProjectionDeclarationError,
        )
        if resolved_projection.axis_size != len(canonical_specs):
            raise ValueError(
                f"{function_name} declares {len(canonical_specs)} canonical "
                "outputs but its compiled plane projection declares "
                f"{resolved_projection.axis_size} value(s)."
            )
        output_axis = self.metadata.plane_axis
        if output_axis is not resolved_projection.axis:
            raise RuntimeSliceProjectionDeclarationError(
                f"{function_name} declares {len(canonical_specs)} canonical "
                "outputs but its returned payload does not declare the "
                f"compiled {resolved_projection.axis.name!r} plane axis; got "
                f"{output_axis!r}."
            )
        return tuple(
            slice_value_for_plane(
                self,
                resolved_projection.selected_plane(output_index),
            )
            for output_index in range(resolved_projection.axis_size)
        )


@dataclass(frozen=True)
class ImagePayloadSourceSpatialDomainAdapter(SourceSpatialDomainAdapter):
    """Source-domain adapter for image payload data and masks."""

    value: Any
    source_domain: SourceSpatialDomain
    domain = AliasProperty[SourceSpatialDomain]("source_domain")

    @property
    def array(self) -> Any:
        return self.value.data

    @property
    def metadata(self) -> ImagePayloadMetadata:
        """Return the image metadata that declares this value's axes."""
        return self.value.metadata

    @classmethod
    def for_payload(cls, value: ImagePayload) -> ImagePayloadSourceSpatialDomainAdapter:
        """Place an image payload in the source domain its metadata declares."""
        return cls(
            value,
            cls.domain_from_metadata(
                value.metadata,
                value_name="Image payload",
            ),
        )

    @classmethod
    def domain_from_metadata(
        cls,
        metadata: ImagePayloadMetadata,
        *,
        fill_value: FillValue = 0,
        source_domain: SourceSpatialDomain | None = None,
        value_name: str,
    ) -> SourceSpatialDomain:
        domain = metadata.source_spatial_domain
        if source_domain is not None:
            domain = domain.with_missing_from(source_domain)
        return (
            domain.with_missing_from(SourceSpatialDomain(origin_yx=(0, 0)))
            .with_fill_value(fill_value)
            .with_value_name(value_name)
        )

    @property
    def spatial_axes_yx(self) -> tuple[int, int]:
        axes = self.metadata.spatial_axes_yx(self.value)
        if axes is None:
            raise ValueError(
                "Source-spatial image payload metadata does not declare two "
                f"spatial axes for shape {tuple(np.shape(self.array))!r}."
            )
        return axes

    @property
    def spatial_shape_yx(self) -> tuple[int, int]:
        shape = self.metadata.spatial_shape_yx(self.value)
        if shape is None:
            raise ValueError(
                "Source-spatial image payloads require at least two dimensions, "
                f"got shape {tuple(np.shape(self.array))!r}."
            )
        return shape

    @classmethod
    def payloads_aligned_to_common_source_domain(
        cls,
        payloads: tuple[RuntimeArrayData, ...],
    ) -> tuple[RuntimeArrayData, ...]:
        adapters = cls.source_domain_adapters(payloads)
        source_domain = SourceSpatialDomainAdapter.common_source_domain(
            adapters,
            value_name="Image bundle source image",
        )
        if (
            source_domain is None
            or not SourceSpatialDomainAdapter.requires_source_domain_alignment(adapters)
        ):
            return payloads
        return tuple(
            cls.payload_in_source_domain(payload, source_domain) for payload in payloads
        )

    @classmethod
    def source_domain_adapters(
        cls,
        payloads: tuple[RuntimeArrayData, ...],
    ) -> tuple[ImagePayloadSourceSpatialDomainAdapter, ...]:
        adapters: list[ImagePayloadSourceSpatialDomainAdapter] = []
        for payload in payloads:
            adapter = SourceSpatialDomainAdapter.for_value(payload)
            if not isinstance(adapter, cls):
                raise TypeError(
                    "Image bundle alignment requires image payload adapters."
                )
            adapters.append(adapter)
        return tuple(adapters)

    @classmethod
    def payload_in_source_domain(
        cls,
        payload: RuntimeArrayData,
        source_domain: SourceSpatialDomain,
    ) -> RuntimeArrayData:
        metadata = payload.metadata
        source_extent = source_domain.with_origin_yx(None)
        source_metadata = metadata.with_materialized_source_domain(source_extent)
        data = cls(
            payload,
            cls.domain_from_metadata(
                metadata,
                source_domain=source_extent,
                value_name="Image payload",
            ),
        ).materialize()
        return source_metadata.payload_with(
            data,
            cls.mask_in_source_domain(payload, metadata, source_extent),
        )

    @classmethod
    def mask_in_source_domain(
        cls,
        payload: RuntimeArrayData,
        metadata: ImagePayloadMetadata,
        source_domain: SourceSpatialDomain,
    ) -> RuntimeArrayData | None:
        mask = payload.mask
        if mask is None:
            return None
        return BareArraySourceSpatialDomainAdapter(
            mask,
            cls.domain_from_metadata(
                metadata,
                fill_value=False,
                source_domain=source_domain,
                value_name="Image mask",
            ),
        ).materialize()

    def value_in_payload_domain(
        self,
        target: SourceSpatialDomainAdapter,
    ) -> RuntimeArrayData:
        """Project this image payload into another declared payload domain."""
        materialized = self.payload_in_source_domain(self.value, target.domain)
        target_domain = replace(
            self.domain,
            origin_yx=target.payload_domain.origin_yx,
            source_shape_yx=target.payload_domain.source_shape_yx,
        )
        metadata = replace(
            materialized.metadata,
            source_spatial_domain=target_domain,
            physical_border_edges_yx=target_domain.physical_border_edges_for_shape(
                target.payload_domain.spatial_shape_yx
            ),
        )
        materialized_mask = materialized.mask
        return materialized.with_pixels(target.extract_source_array(
                materialized.data,
                spatial_axes_yx=self.spatial_axes_yx,
            ),
            mask=(
                None
                if materialized_mask is None
                else target.extract_source_array(
                    materialized_mask,
                    spatial_axes_yx=self.spatial_axes_yx,
                )
            ),
            metadata=metadata,)


class BareArraySourceSpatialDomainAdapter(
    ImagePayloadSourceSpatialDomainAdapter,
    bare_array_adapter=True,
):
    """Source-domain adapter for bare pixels, which declare no placement."""

    @classmethod
    def for_array(
        cls,
        value: Any,
        *,
        source_shape_override_yx: tuple[int, int] | None = None,
    ) -> BareArraySourceSpatialDomainAdapter:
        return cls(
            value,
            SourceSpatialDomain(
                origin_yx=(0, 0),
                source_shape_yx=source_shape_override_yx,
                fill_value=0,
                value_name="NumPy image payload",
            ),
        )

    @property
    def array(self) -> Any:
        return self.value

    @property
    def metadata(self) -> ImagePayloadMetadata:
        """Bare arrays declare nothing; the active family's defaults apply."""
        return ImagePayloadMetadata()

    def value_in_payload_domain(
        self,
        target: SourceSpatialDomainAdapter,
    ) -> Any:
        """Project a raw array without introducing a nominal payload carrier."""
        return target.extract_source_array(
            self.materialize(),
            spatial_axes_yx=self.spatial_axes_yx,
        )


def owned_runtime_value(value: Any) -> Any:
    """Return a function's returned value with a bare array wrapped once.

    Owned values (every ``RuntimeSliceProjectableValue``) and foreign
    non-array values (mappings, rows) are returned unchanged; a bare array
    becomes a ``PlainImagePayload``.
    """
    if isinstance(value, RuntimeSliceProjectableValue) or not is_array_payload(value):
        return value
    return PlainImagePayload(value)


@dataclass(frozen=True)
class UnownedRuntimeValue(RuntimeSliceInvariantValue):
    """A value no runtime family owns (a mapping, a list of rows, a scalar)."""

    value: Any

    @property
    def array_data(self) -> Any:
        return self.value


def as_runtime_value(value: Any) -> RuntimeSliceProjectableValue:
    """Return any value as a member of the runtime-value family.

    Layers that hold values of every artifact kind call this once and then ask
    the member (``image_metadata``, ``array_data``).
    """
    value = owned_runtime_value(value)
    if isinstance(value, RuntimeSliceProjectableValue):
        return value
    return UnownedRuntimeValue(value)


@dataclass(frozen=True, slots=True)
class PlainImagePayload(DataBackedRuntimeArrayPayload, ImagePayload):
    """Pixels that carry no metadata and no mask."""

    data: Any

    def __post_init__(self) -> None:
        if isinstance(self.data, RuntimeArrayPayload) or not is_array_payload(self.data):
            raise TypeError(
                "PlainImagePayload wraps bare array pixels, got "
                f"{type(self.data).__name__}."
            )

    @property
    def metadata(self) -> ImagePayloadMetadata:
        return ImagePayloadMetadata()

    def strip_source_axes_if_not_inherited(self, source_context: ImagePayloadMetadata) -> None:
        pass

    @property
    def declares_whole_image_output(self) -> bool:
        """An undeclared main-flow output stacks runtime slices on its leading axis."""
        return False

    def plane_axis_for_output_context(self, context: Any) -> type[RuntimePlaneAxis]:
        del context
        return RuntimeSlicePlaneAxis

    def with_data(self, data: Any) -> PlainImagePayload:
        return type(self)(data)

    def spatial_adapter(
        self,
        *,
        source_shape_override_yx: tuple[int, int] | None = None,
    ) -> Any:
        """Bare pixels sit at the origin of the source domain a caller supplies."""

        return BareArraySourceSpatialDomainAdapter.for_array(
            self.data, source_shape_override_yx=source_shape_override_yx,
        )

    def aligned_value(self, resolver: Any) -> Any:
        """Bare pixels declare no source domain to project into."""
        del resolver
        return self


@dataclass(frozen=True, slots=True)
class ImageMetadataPayload(DataBackedRuntimeArrayPayload, ImagePayload):
    """Image data plus metadata, without requiring a validity mask."""

    data: Any
    metadata: ImagePayloadMetadata

    def __post_init__(self) -> None:
        if (
            ArrayGeometry.require_from_value(
                self.data,
                value_name="ImageMetadataPayload.data",
            ).ndim
            == 0
        ):
            raise TypeError(
                "ImageMetadataPayload.data requires array-like image data, "
                f"got {type(self.data).__name__}."
            )
        if not self.metadata.has_values:
            raise ValueError("ImageMetadataPayload.metadata cannot be empty.")

    def with_data(
        self,
        data: Any,
        *,
        metadata: ImagePayloadMetadata | None = None,
    ) -> ImageMetadataPayload:
        """Return the same metadata attached to replacement data."""
        return type(self)(
            data=data,
            metadata=self.metadata if metadata is None else metadata,
        )


@dataclass(frozen=True, slots=True)
class MaskedImagePayload(DataBackedRuntimeArrayPayload, ImagePayload):
    """Image data plus an authoritative per-pixel validity mask."""

    data: Any
    mask: Any
    metadata: ImagePayloadMetadata = field(default_factory=ImagePayloadMetadata)

    def __post_init__(self) -> None:
        data_geometry = ArrayGeometry.require_from_value(
            self.data,
            value_name="MaskedImagePayload.data",
        )
        if data_geometry.ndim == 0:
            raise TypeError(
                "MaskedImagePayload.data requires array-like image data, "
                f"got {type(self.data).__name__}."
            )
        mask_shape = ArrayGeometry.require_from_value(
            self.mask,
            value_name="MaskedImagePayload.mask",
        ).shape
        if not mask_shape:
            raise TypeError(
                "MaskedImagePayload.mask requires array-like mask data, "
                f"got {type(self.mask).__name__}."
            )
        data_shape = data_geometry.shape
        if not self.metadata.mask_domain(self.data).accepts(mask_shape):
            raise ValueError(
                "MaskedImagePayload.mask shape must match the image spatial "
                f"domain; got mask {mask_shape!r} for image {data_shape!r}."
            )

    def with_data(self, data: Any, mask: Any | None = None) -> MaskedImagePayload:
        """Return the same semantic image mask attached to replacement data."""
        return type(self)(
            data=data,
            mask=self.mask if mask is None else mask,
            metadata=self.metadata,
        )


def project_image_mask_to_data_domain(
    mask: Any,
    data: Any,
    *,
    metadata: ImagePayloadMetadata | None = None,
) -> Any | None:
    """Validate a mask against the image domain that ``metadata`` declares.

    Without ``metadata`` the domain is the one ``data`` itself declares.
    """
    if mask is None:
        return None
    if metadata is None:
        metadata = as_runtime_value(data).image_metadata
    data_array = runtime_array_operand(data)
    candidate = mask_array(mask)
    target = MemoryType(detect_memory_type(data_array))
    candidate = MemoryType(detect_memory_type(candidate)).library.convert_to(
        candidate, target.library, target.library.device_of(data_array),
    )
    candidate = target.library.astype(candidate, bool)
    mask_shape = tuple(candidate.shape)
    mask_domain = metadata.mask_domain(data)
    if mask_domain.accepts(mask_shape):
        return candidate
    raise ValueError(
        f"Mask shape {mask_shape!r} does not match declared image mask domain "
        f"{tuple(sorted(mask_domain.valid_shapes()))!r}."
    )


@dataclass(frozen=True)
class ImageMetadataProjection(ABC):
    """Construct one metadata result from nominal source and axis transformations."""

    metadata: ImagePayloadMetadata

    def project(self) -> ImagePayloadMetadata:
        return self.project_axis_metadata(self.project_source_metadata())

    @abstractmethod
    def project_source_metadata(self) -> ImagePayloadMetadata:
        """Select source metadata with this projection's declared ownership."""

    def project_axis_metadata(
        self, metadata: ImagePayloadMetadata
    ) -> ImagePayloadMetadata:
        """Retain declared axes unless a nominal axis capability transforms them."""
        return metadata

    @abstractmethod
    def project_source_provenance(
        self, metadata: ImagePayloadMetadata, provenance: SourceImageProvenance
    ) -> ImagePayloadMetadata:
        """Apply provenance using the result ownership established by source selection."""


@dataclass(frozen=True)
class SourcePlaneImageMetadataProjection(ImageMetadataProjection):
    """Select scalar source-image facts without removing an array axis."""

    plane_index: int

    def project_source_metadata(self) -> ImagePayloadMetadata:
        provenance = self.metadata.source_provenance.for_source_plane(self.plane_index)
        return self.metadata.replace_fields(
            intensity_scale=self.metadata.intensity_scale_for_source_plane(
                self.plane_index
            ),
            source_dtype=_tuple_value(
                self.metadata.source_plane_dtypes, self.plane_index
            )
            or self.metadata.source_dtype,
            source_provenance=provenance,
            unit_interval_intensity=self.metadata.project_intensity_proof(
                PlaneIndexPresence.from_optional(self.plane_index)
            ),
            source_plane_intensity_scales=(),
            source_plane_dtypes=(),
        )

    def project_source_provenance(
        self, metadata: ImagePayloadMetadata, provenance: SourceImageProvenance
    ) -> ImagePayloadMetadata:
        """Normalize the independently owned result created by source selection."""
        metadata.source_provenance = provenance
        metadata.normalize_metadata_fields()
        return metadata


class LeadingPlaneAxisMetadataProjection(ImageMetadataProjection):
    """Remove a declared leading axis while preserving its source contributors."""

    def project_source_metadata(self) -> ImagePayloadMetadata:
        return self.metadata

    def project_axis_metadata(
        self, metadata: ImagePayloadMetadata
    ) -> ImagePayloadMetadata:
        return metadata.without_leading_plane_axis(projection=self)

    def project_source_provenance(
        self, metadata: ImagePayloadMetadata, provenance: SourceImageProvenance
    ) -> ImagePayloadMetadata:
        """Create the standalone result after its axis guards and source derivation."""
        return metadata.replace_fields(source_provenance=provenance)


class LeadingSourcePlaneMetadataProjection(
    SourcePlaneImageMetadataProjection,
    LeadingPlaneAxisMetadataProjection,
):
    """Remove the leading axis of independently owned selected-source metadata."""

    def project_source_metadata(self) -> ImagePayloadMetadata:
        self.metadata.require_leading_plane_axis(
            "Leading source-plane projection requires a declared plane axis."
        )
        return super().project_source_metadata()


@dataclass(frozen=True)
class ImagePayloadSliceProjector:
    """Project payload context from a parent image into one child image slice."""

    mask: RuntimeArrayData | None
    metadata: ImagePayloadMetadata

    def payloads_for_slices(
        self,
        slices: Sequence[RuntimeArrayData],
    ) -> list[RuntimeArrayData]:
        """Project each child once, keeping strict batch-mask cardinality."""
        def _unstacked_payloads(_axis: type[RuntimePlaneAxis]) -> list[RuntimeArrayData]:
            if len(slices) != 1:
                raise ValueError(
                    "Image payload produced multiple slices without a declared "
                    "plane axis."
                )
            return [self.metadata.payload_with(slices[0], self.mask)]

        unstacked_payloads = self.metadata.plane_axis.when_unstacked(_unstacked_payloads)
        if unstacked_payloads is not None:
            return unstacked_payloads
        metadata = self.metadata.with_indexed_source_plane_provenance(len(slices))
        masks = self._masks_for_slices(slices) if self.mask is not None else None
        payloads: list[RuntimeArrayData] = []
        for index, slice_data in enumerate(slices):
            slice_metadata = metadata.for_leading_source_plane(index)
            mask = None if masks is None else masks[index]
            if mask is not None and not slice_metadata.mask_domain(slice_data).accepts(
                tuple(np.shape(mask))
            ):
                raise ValueError(
                    "Image payload mask shape must match the selected slice "
                    f"domain; got {tuple(np.shape(mask))!r} for "
                    f"{tuple(np.shape(slice_data))!r}."
                )
            payloads.append(slice_metadata.payload_with(slice_data, mask))
        return payloads

    def _masks_for_slices(
        self,
        slices: Sequence[RuntimeArrayData],
    ) -> tuple[RuntimeArrayData, ...]:
        """Select batch masks only after checking exact leading cardinality."""
        if self.mask is None:
            raise ValueError("Masked slice projection requires a mask payload.")
        mask_array = np.asarray(self.mask, dtype=bool)
        if mask_array.ndim == 0 or mask_array.shape[0] != len(slices):
            raise ValueError(
                "Image payload mask cardinality must exactly match the declared "
                f"plane axis: {mask_array.shape!r} for {len(slices)} slice(s)."
            )
        return tuple(mask_array[index] for index in range(len(slices)))

    def payload_for_slice(
        self,
        data_slice: RuntimeArrayData,
        index: int,
    ) -> RuntimeArrayData:
        """Project one metadata snapshot for both child pixels and mask."""
        metadata = self.metadata.for_leading_source_plane(index)
        mask = self._mask_for_projected_slice(data_slice, index, metadata)
        return metadata.payload_with(data_slice, mask)

    def mask_for_slice(
        self,
        data_slice: RuntimeArrayData,
        index: int,
    ) -> RuntimeArrayData | None:
        """Project a standalone mask through the same scalar slice policy."""
        if self.mask is None:
            return None
        metadata = self.metadata.for_leading_source_plane(index)
        return self._mask_for_projected_slice(data_slice, index, metadata)

    def _mask_for_projected_slice(
        self,
        data_slice: RuntimeArrayData,
        plane_index: int,
        slice_metadata: ImagePayloadMetadata,
    ) -> RuntimeArrayData | None:
        if self.mask is None:
            return None
        mask_array = np.asarray(self.mask)
        candidate = self.metadata.plane_axis.for_one_plane_per_source_binding_mask_for_projected_slice(plane_index, mask_array, data_slice, slice_metadata)
        if slice_metadata.mask_domain(data_slice).accepts(
            array_geometry(candidate).shape
        ):
            return candidate
        raise ValueError(
            "Image payload mask cannot be projected into slice domain; "
            f"got mask {mask_array.shape!r} for slice "
            f"{array_geometry(data_slice).shape!r}."
        )


def unstack_image_payload_context(
    payload: Any,
    slices: Sequence[Any],
    *,
    default_plane_axis: type[RuntimePlaneAxis] = NoPlaneAxis,
) -> list[Any]:
    """Attach one source plane of payload context to each unstacked image slice."""
    mask = payload.mask
    metadata = payload.metadata
    if mask is None and not metadata.has_values:
        return [metadata.payload_with(image_slice) for image_slice in slices]
    if (
        metadata.plane_axis.choose_by_leading(leading=False, unstacked=True)
        and default_plane_axis.choose_by_leading(leading=True, unstacked=False)
    ):
        metadata = replace(metadata, plane_axis=default_plane_axis)
    projector = ImagePayloadSliceProjector(mask=mask, metadata=metadata)
    return projector.payloads_for_slices(slices)


@dataclass(slots=True)
class _ImagePayloadMetadataComposer:
    """Stateful implementation for composing image metadata on a leading axis."""

    payloads: tuple[ImagePayload, ...]
    mode: type[RuntimePlaneAxis] = RuntimeSlicePlaneAxis
    source_metadata_override: Sequence[ImagePayloadMetadata] | None = None
    metadata_type: type[ImagePayloadMetadata] = ImagePayloadMetadata

    def __post_init__(self) -> None:
        self.payloads = tuple(self.payloads)
        if not self.payloads:
            raise ValueError("Image metadata composition payloads cannot be empty.")
        if self.source_metadata_override is None:
            return
        self.source_metadata_override = tuple(self.source_metadata_override)
        if len(self.source_metadata_override) != len(self.payloads):
            raise ValueError(
                "Image metadata composition source metadata must match payload count."
            )

    @property
    def source_metadata(self) -> tuple[ImagePayloadMetadata, ...]:
        if self.source_metadata_override is None:
            return tuple(payload.metadata for payload in self.payloads)
        return tuple(self.source_metadata_override)

    @staticmethod
    def source_plane_metadata_for_payload(
        metadata: ImagePayloadMetadata,
    ) -> ImagePayloadMetadata:
        """Return metadata for one payload on the newly composed leading axis."""
        return metadata.plane_axis.choose_by_leading(
            leading=metadata,
            unstacked=(
                metadata.for_source_plane(0)
                if metadata.source_provenance.source_plane_count == 1
                else metadata
            ),
        )

    def compose(self) -> ImagePayloadMetadata:
        metadata_by_payload = self.source_metadata
        if not any(metadata.has_values for metadata in metadata_by_payload):
            return self.metadata_type(plane_axis=self.mode)
        source_metadata_by_payload = tuple(
            self.source_plane_metadata_for_payload(metadata)
            for metadata in metadata_by_payload
        )
        source_provenance = self.mode.compose_provenance(
            tuple(
                metadata.source_provenance for metadata in source_metadata_by_payload
            ),
            scalar_sources=tuple(
                metadata.source_provenance for metadata in metadata_by_payload
            ),
            preserve_single_topology=(
                len(source_metadata_by_payload) == 1
                and self.mode.keeps_planes_of(
                    source_metadata_by_payload[0].plane_axis
                )
            ),
        )
        common_source_voxel_spacing = self.common_metadata_value(
            metadata.source_voxel_spacing
            for metadata in metadata_by_payload
            if metadata.source_voxel_spacing.has_values
        )
        if common_source_voxel_spacing is None:
            common_source_voxel_spacing = SourceVoxelSpacing()
        return self.metadata_type(
            source_provenance=source_provenance,
            source_plane_intensity_scales=tuple(
                metadata.intensity_scale for metadata in source_metadata_by_payload
            ),
            source_plane_dtypes=tuple(
                metadata.source_dtype for metadata in source_metadata_by_payload
            ),
            unit_interval_intensity=self.composed_unit_interval_intensity(
                source_metadata_by_payload
            ),
            source_spatial_domain=SourceSpatialDomain.common_from_domains(
                metadata.source_spatial_domain for metadata in metadata_by_payload
            ),
            source_voxel_spacing=common_source_voxel_spacing,
            physical_border_edges_yx=self.common_metadata_value(
                metadata.physical_border_edges_yx for metadata in metadata_by_payload
            ),
            mask_defines_border=self.common_metadata_value(
                metadata.mask_defines_border for metadata in metadata_by_payload
            ),
            axes=PayloadAxes.common_after_stacking(
                (metadata.axes, payload.geometry.ndim)
                for payload, metadata in zip(
                    self.payloads, metadata_by_payload, strict=True,
                )
            ),
            plane_axis=self.mode,
        )

    @staticmethod
    def composed_unit_interval_intensity(
        metadata_records: Sequence[ImagePayloadMetadata],
    ) -> ImageUnitIntervalIntensityMetadata | None:
        """Compose only unit-interval proof state authored by an input payload."""

        if not any(metadata.for_metadata_composed_unit_interval_intensity() for metadata in metadata_records):
            return None
        return ImageUnitIntervalIntensityMetadata(
            source_plane_scales=tuple(
                metadata.unit_interval_intensity_scale for metadata in metadata_records
            )
        )

    @staticmethod
    def common_metadata_value(
        values: Iterable[MetadataValueT | None],
    ) -> MetadataValueT | None:
        values_tuple = tuple(values)
        present = tuple(value for value in values_tuple if value is not None)
        if not present:
            return None
        first = present[0]
        if all(value == first for value in present):
            return first
        return None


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



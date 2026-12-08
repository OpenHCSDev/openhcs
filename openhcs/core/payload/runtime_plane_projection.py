"""Nominal runtime plane projection semantics."""

from __future__ import annotations
from abc import ABC
from abc import abstractmethod
from dataclasses import dataclass
from arraybridge.devices import Device
from metaclass_registry import AutoRegisterMeta
from collections.abc import Callable, Sequence
from typing import Any, ClassVar, cast
from typing import Self

from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.payload.plane_provenance import PlaneProvenance
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.source.source_image_provenance import SourceImageProvenance



class RuntimeSliceProjectableValue(ABC):
    """A runtime value that owns how it splits into runtime slices.

    Every owned runtime value family joins this ABC; ``RuntimeSliceProjection``
    only handles foreign values (arrays, containers, primitives) itself.
    """

    def runtime_slice_count(self) -> int | None:
        """Return the declared runtime-slice count, or None without that axis."""
        return None

    def materialization_plane_projection(
        self,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return an explicit plane projection carried for materialization, if any."""
        return None

    @property
    def declared_plane_axis(self) -> type[RuntimePlaneAxis]:
        """Return the leading plane axis this value declares."""
        return NoPlaneAxis

    @property
    def image_metadata(self) -> PlaneMetadata:
        """Return the plane metadata this value carries; only images carry any."""
        from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata

        return ImagePayloadMetadata()

    @property
    def array_data(self) -> object:
        """Return the array a writer stores for this value; only images unwrap."""
        return self

    def scalar_source_provenance(self) -> PlaneProvenance:
        """Return the source provenance of this value read as one runtime slice."""
        return self.image_metadata.source_provenance

    def slice_source_provenances(self) -> tuple[PlaneProvenance, ...]:
        """Return the source provenance of each runtime slice, without reading pixels."""

        count = self.runtime_slice_count()
        metadata = self.image_metadata
        provenance = metadata.source_provenance
        if count is None:
            return (provenance,)
        if metadata.axis_position(ColourAxis) == 0:
            raise ValueError(
                "Image metadata cannot declare the same leading axis as both "
                "plane and channel."
            )
        return tuple(provenance.for_source_plane(index) for index in range(count))

    @abstractmethod
    def value_for_slice(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        """Return the value for one selected plane of ``context``'s axis."""

    def identity_projected_value(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        """Return the value stamped with one execution slice's identity."""
        del context
        return self

    def full_stack_value(self) -> object:
        """Return the value a whole-stack callable receives."""
        return self

    def aligned_value(self, resolver: AlignedImageStackKwargResolver) -> object:
        """Return the value bound beside one slice of an aligned image stack."""
        del resolver
        return self

    def alignment_slices(self) -> tuple[object, ...]:
        """Return this value split into the slices of an aligned invocation."""
        return (self,)

    def output_slices(self) -> tuple[object, ...]:
        """Return the scalar values this value publishes as outputs."""
        return self.alignment_slices()

    def map_slices(self, transform: Callable[[Any], Any]) -> Any:
        """Apply ``transform`` to each separately stored member, keeping alignment.

        A value without separately stored members is transformed as a whole.
        """
        return transform(self)

    def stored_slices(self) -> tuple[object, ...]:
        """Return the separately stored members ``map_slices`` transforms."""
        return (self,)

    def wrap_raw_output(self, raw_data: object) -> object:
        """Wrap a raw array result back into this value's type, preserving context.

        Returns ``raw_data`` unchanged when this value has no context worth
        preserving (no mask, no metadata).  Image payloads override this to
        call ``with_pixels``.
        """
        return raw_data

    def match_alignment(
        self,
        *,
        scalar: Callable[[Any], Any],
        aligned: Callable[[Any], Any],
    ) -> Any:
        """Answer through ``scalar``; values carried one per slice use ``aligned``."""
        del aligned
        return scalar(self)

    def contextualized_output(
        self,
        kind: Any,
        source: object,
        target: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> object:
        """Return this returned value contextualized as an output of ``kind``."""
        return kind.contextualize_value(source, self, target, plane_projection)

    def handle_current_plane_relationship_for(self, owner, plane_index):
        """Dispatch behavior for current_plane_relationship_for."""
        return self.project_runtime_slice(plane_index)

    def handle_from_value_2(self, owner, label_plane_count: int, relationship_name: str, RuntimeRelationshipPlaneRecord):
        """Dispatch behavior for from_value."""
        if self.slice_count != label_plane_count:
            raise ValueError(f'Relationship input {relationship_name!r} carries {self.slice_count} runtime slices for {label_plane_count} label planes.')
        projected_records = []
        for plane_index, relationship in enumerate(self.slices):
            if relationship.payload.slice_count not in (None, 1):
                raise ValueError(f'Slice-aligned relationship records must be payload-local, got slice_count={relationship.payload.slice_count!r}.')
            if relationship.payload.slice_indices and any((slice_index != 0 for slice_index in relationship.payload.slice_indices)):
                raise ValueError('Slice-aligned relationship records must use payload-local slice_index 0.')
            projected_records.append(RuntimeRelationshipPlaneRecord(relationship, plane_index=plane_index))
        return owner(records=tuple(projected_records))

    def handle_relationship_pairs_by_slice(self) -> tuple[dict[int | None, tuple[tuple[int, int], ...]], int | None]:
        """Dispatch behavior for relationship_pairs_by_slice."""
        payload = self.payload
        sliced_pairs = payload.runtime_slice_pairs()
        if sliced_pairs is None:
            return ({None: tuple(zip(payload.source_ids, payload.target_ids, strict=True))}, None)
        return (dict(sliced_pairs), payload.slice_count)


class RuntimeSliceCountRuntimeSliceProjectableValue(RuntimeSliceProjectableValue):
    """Shared runtime_slice_count override beneath RuntimeSliceProjectableValue."""

    def runtime_slice_count(self) -> int | None:
        return self.slice_count


class RuntimeSliceIndexedValue(RuntimeSliceProjectableValue):
    """A value whose runtime-slice projection selects one slice index."""

    @abstractmethod
    def project_runtime_slice(self, slice_index: int) -> object:
        """Return the value represented by one runtime-slice index."""

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> object:
        return context.axis.for_one_plane_per_runtime_slice_value_for_slice_2(self, context)

    def aligned_value(self, resolver: AlignedImageStackKwargResolver) -> object:
        return self.value_for_slice(resolver.projection_axis)

    def handle_distance_rows(self):
        """Dispatch behavior for distance_rows."""
        return self


class RuntimeSliceInvariantValue(RuntimeSliceProjectableValue):
    """A value unchanged by runtime-slice projection."""

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> Self:
        del context
        return self


class RuntimeSliceIdentityProjectableValue(RuntimeSliceProjectableValue):
    """A value that is stamped with the execution slice it was produced in."""

    @abstractmethod
    def with_runtime_slice_identity(
        self, *, slice_index: int, slice_count: int
    ) -> Self:
        """Return the value with execution-slice identity applied."""

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> object:
        del context
        return self

    def identity_projected_value(
        self, context: RuntimePlaneAxisValueProjection
    ) -> object:
        return context.axis.identity_projected_value(self, context)


class RuntimePlaneAxis(ABC, metaclass=AutoRegisterMeta):
    """What the leading plane axis of a runtime array stack counts.

    Each kind of axis is a subclass, used as a class; ``name`` is its spelling
    in viewer messages, saved metadata and error text.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[RuntimePlaneAxis]]] = {}

    name: ClassVar[str | None] = None
    leads_data: ClassVar[bool] = True
    """The data has a leading dimension that counts planes of this axis."""
    unstacked: ClassVar[bool] = False
    """The data has no leading plane dimension (the opposite of ``leads_data``)."""
    one_plane_per_runtime_slice: ClassVar[bool] = False
    """Each plane is one runtime slice of the invocation."""
    one_plane_per_source_binding: ClassVar[bool] = False
    """Each plane is one bound source image."""
    keeps_image_whole: ClassVar[bool] = True
    """An image with this axis can still be one whole image of its spatial domain."""

    @classmethod
    def require_runtime_slices(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        """Raise ``error(message)`` unless each plane is one runtime slice."""
        raise error(message)

    @classmethod
    def require_source_bindings(cls, message: str) -> None:
        """Raise ``ValueError(message)`` unless each plane is one bound source image."""
        raise ValueError(message)

    @classmethod
    def leading_axes(cls) -> tuple[type[RuntimePlaneAxis], ...]:
        """Return every axis that puts a leading plane dimension on the data."""
        return tuple(axis for axis in cls.__registry__.values() if axis.leads_data)

    @classmethod
    def require_member(cls, value: object) -> type[RuntimePlaneAxis]:
        """Return ``value`` when it is one of this family's axes."""
        if isinstance(value, type) and issubclass(value, RuntimePlaneAxis):
            return value
        raise ValueError(f"{value!r} is not a runtime plane axis.")

    @classmethod
    def named(cls, name: object) -> type[RuntimePlaneAxis]:
        """Return the axis a viewer message or saved record spells as ``name``."""
        try:
            return cls.__registry__[name]
        except (KeyError, TypeError):
            raise ValueError(f"Unknown runtime plane axis {name!r}.") from None

    @classmethod
    @abstractmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        """Resolve this axis against an execution-local projector."""

    @classmethod
    @abstractmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        """Resolve this axis cardinality against an execution-local projector."""

    @classmethod
    @abstractmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        """Return the axis retained after an exact runtime projection."""

    @classmethod
    def keeps_planes_of(cls, plane_axis: type[RuntimePlaneAxis]) -> bool:
        """Whether composing along this axis keeps a member's existing plane axis."""
        return plane_axis is cls

    @classmethod
    def axis_when_stacked(cls) -> type[RuntimePlaneAxis]:
        """Return the axis that members declaring this axis are stacked along."""
        return cls

    @classmethod
    @abstractmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:
        """Return the provenance of members composed along this axis.

        ``topology`` forwards ``preserve_single_topology``; each axis has its
        own default for a single member.
        """

    @classmethod
    def for_one_plane_per_runtime_slice_debug_value_facts(cls, plane_projector: RuntimePlaneAxisProjector | None):
        """Answer one_plane_per_runtime_slice branch for ImagePayload.debug_value_facts."""
        return not isinstance(plane_projector, RuntimePlaneProjection)

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_count(cls, owner) -> int | None:
        """Answer one_plane_per_runtime_slice branch for ObjectLabelValue.runtime_slice_count."""
        return None

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_count_2(cls, owner, RuntimeSliceProjection) -> int | None:
        """Answer one_plane_per_runtime_slice branch for ProducedImageStack.runtime_slice_count."""
        return RuntimeSliceProjection.slice_count_from_values(owner.slices)

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_count_3(cls, owner) -> int | None:
        """Answer one_plane_per_runtime_slice branch for ImagePayload.runtime_slice_count."""
        return None

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_projection(cls, projection) -> RuntimePlaneAxisValueProjection | None:
        """Answer one_plane_per_runtime_slice branch for ObjectLabelValue.runtime_slice_projection."""
        return None

    @classmethod
    def for_one_plane_per_runtime_slice_value_for_slice(cls, context: RuntimePlaneAxisValueProjection, owner, RuntimeSliceProjection) -> Any:
        """Answer one_plane_per_runtime_slice branch for ImageOutputBundle.value_for_slice."""
        projected_outputs = tuple((RuntimeSliceProjection.value_for_slice(output, context) for output in owner.slices))
        if all((projected is output for projected, output in zip(projected_outputs, owner.slices, strict=True))):
            return owner
        return owner.with_slices(projected_outputs)

    @classmethod
    def for_one_plane_per_runtime_slice_value_for_slice_2(cls, owner: RuntimeSliceIndexedValue, context) -> object:
        """Answer one_plane_per_runtime_slice branch for RuntimeSliceIndexedValue.value_for_slice."""
        return owner

    @classmethod
    def for_one_plane_per_runtime_slice_value_for_slice_3(cls, owner, context: RuntimePlaneAxisValueProjection) -> Any:
        """Answer one_plane_per_runtime_slice branch for RuntimeSliceAlignedValueSet.value_for_slice."""
        return owner

    @classmethod
    def for_one_plane_per_runtime_slice_without_leading_plane_axis(cls, projected) -> None:
        """Answer one_plane_per_runtime_slice branch for ImagePayloadMetadata.without_leading_plane_axis."""
        pass

    @classmethod
    def for_one_plane_per_source_binding_copy_projected_output_stack(cls, payloads, memory_type: str, device: Device, ImagePayloadBundleContext, stack_image_payloads) -> RuntimeArrayData | None:
        """Answer one_plane_per_source_binding branch for ImagePayloadSliceStack.copy_projected_output_stack."""
        return stack_image_payloads(payloads, metadata_mode=cls, memory_type=memory_type, device=device)

    @classmethod
    def for_one_plane_per_source_binding_get_objects(cls, objects, ObjectLabelSet, RuntimeSliceProjection):
        """Answer one_plane_per_source_binding branch for CellProfilerRuntimeAdapter.get_objects."""
        return objects

    @classmethod
    def for_one_plane_per_source_binding_mask_for_projected_slice(cls, plane_index: int, mask_array, data_slice: RuntimeArrayData, slice_metadata):
        """Answer one_plane_per_source_binding branch for ImagePayloadSliceProjector._mask_for_projected_slice."""
        if mask_array.ndim == 0 or plane_index >= mask_array.shape[0]:
            raise ValueError(f'Image payload mask does not carry the requested declared slice index {plane_index}; got shape {mask_array.shape!r}.')
        return mask_array[plane_index]

    @classmethod
    def identity_projected_value(cls, owner: RuntimeSliceIdentityProjectableValue, context) -> object:
        return owner

    @classmethod
    def shared_spatial_mask_shape(cls, owner) -> tuple[int, ...] | None:
        """Return a mask domain shared by declared source-binding planes."""
        return None

    @classmethod
    def source_alias_plane_index(cls, source_aliases: tuple[str, ...], axis_size: int, owner) -> int | None:
        """Resolve source aliases only when this label set declares that axis."""
        return None


class RuntimeSlicePlaneAxis(RuntimePlaneAxis):
    """One plane per runtime slice; composing along it stacks the slices."""

    name = "runtime_slice"
    one_plane_per_runtime_slice = True

    @classmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del source_aliases
        return projector.runtime_slice_plane_index()

    @classmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del source_aliases
        return projector.runtime_slice_axis_size()

    @classmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        if projected_plane_count != 1:
            raise ValueError(
                "Runtime-slice object-label projection must select exactly one "
                f"plane, got {projected_plane_count}."
            )
        return NoPlaneAxis

    @classmethod
    def keeps_planes_of(cls, plane_axis: type[RuntimePlaneAxis]) -> bool:
        return plane_axis is cls or plane_axis.unstacked

    @classmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:

        return SourceImageProvenance.stack(
            provenances, scalar_sources=scalar_sources, **topology
        )

    @classmethod
    def for_one_plane_per_runtime_slice_debug_value_facts(cls, plane_projector: RuntimePlaneAxisProjector | None):
        return True

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_count(cls, owner) -> int | None:
        return owner._declared_runtime_slice_count()

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_count_2(cls, owner, RuntimeSliceProjection) -> int | None:
        return len(owner.slices)

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_count_3(cls, owner) -> int | None:
        return owner._leading_plane_count()

    @classmethod
    def for_one_plane_per_runtime_slice_runtime_slice_projection(cls, projection) -> RuntimePlaneAxisValueProjection | None:
        return projection

    @classmethod
    def for_one_plane_per_runtime_slice_value_for_slice(cls, context: RuntimePlaneAxisValueProjection, owner, RuntimeSliceProjection) -> Any:
        if owner.inner_runtime_slice_count() is None:
            return owner.aligned_slice(context.require_plane_index(), context.axis_size)
        projected_outputs = tuple((RuntimeSliceProjection.value_for_slice(output, context) for output in owner.slices))
        if all((projected is output for projected, output in zip(projected_outputs, owner.slices, strict=True))):
            return owner
        return owner.with_slices(projected_outputs)

    @classmethod
    def for_one_plane_per_runtime_slice_value_for_slice_2(cls, owner: RuntimeSliceIndexedValue, context) -> object:
        return owner.project_runtime_slice(context.require_plane_index())

    @classmethod
    def for_one_plane_per_runtime_slice_value_for_slice_3(cls, owner, context: RuntimePlaneAxisValueProjection) -> Any:
        return owner.value_for_aligned_slice(context.require_plane_index(), context.axis_size)

    @classmethod
    def for_one_plane_per_runtime_slice_without_leading_plane_axis(cls, projected) -> None:
        projected.source_spatial_domain = projected.source_spatial_domain.for_intrinsic_plane()

    @classmethod
    def identity_projected_value(cls, owner: RuntimeSliceIdentityProjectableValue, context) -> object:
        return owner.with_runtime_slice_identity(slice_index=context.require_plane_index(), slice_count=context.axis_size)

    @classmethod
    def require_runtime_slices(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        return


class SourceBindingPlaneAxis(RuntimePlaneAxis):
    """One plane per bound source image; composing along it bundles the sources."""

    name = "source_binding"
    one_plane_per_source_binding = True
    keeps_image_whole = False

    @classmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        return projector.source_binding_axis_plane_index(source_aliases)

    @classmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        return projector.source_binding_axis_size(source_aliases)

    @classmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        if projected_plane_count <= 0:
            raise ValueError(
                "Source-binding object-label projection must select at least one plane."
            )
        if projected_plane_count == 1:
            return NoPlaneAxis
        return cls

    @classmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:

        return SourceImageProvenance.bundle(
            provenances, scalar_sources=scalar_sources, **topology
        )

    @classmethod
    def for_one_plane_per_source_binding_copy_projected_output_stack(cls, payloads, memory_type: str, device: Device, ImagePayloadBundleContext, stack_image_payloads) -> RuntimeArrayData | None:
        return ImagePayloadBundleContext.from_payloads(payloads, metadata_mode=cls).compose()

    @classmethod
    def for_one_plane_per_source_binding_get_objects(cls, objects, ObjectLabelSet, RuntimeSliceProjection):
        declared_projection = objects.declared_plane_projection()
        if declared_projection is None:
            raise ValueError('Current-source object-label selection requires a declared SourceBindingPlaneAxis payload.')
        source_plane_index = objects.source_alias_plane_index(objects.source_image_names, declared_projection.axis_size)
        if source_plane_index is not None:
            objects = cast(ObjectLabelSet, RuntimeSliceProjection.value_for_slice(objects, declared_projection.selected_plane(source_plane_index)))
        return objects

    @classmethod
    def for_one_plane_per_source_binding_mask_for_projected_slice(cls, plane_index: int, mask_array, data_slice: RuntimeArrayData, slice_metadata):
        if slice_metadata.mask_domain(data_slice).accepts(mask_array.shape):
            candidate = mask_array
        else:
            if mask_array.ndim == 0 or plane_index >= mask_array.shape[0]:
                raise ValueError(f'Image payload mask does not carry the requested declared slice index {plane_index}; got shape {mask_array.shape!r}.')
            candidate = mask_array[plane_index]
        return candidate

    @classmethod
    def require_source_bindings(cls, message: str) -> None:
        return

    @classmethod
    def shared_spatial_mask_shape(cls, owner) -> tuple[int, ...] | None:
        if owner.placement_axes is not None:
            return tuple((owner.data_shape[axis] for axis in owner.placement_axes))
        return None

    @classmethod
    def source_alias_plane_index(cls, source_aliases: tuple[str, ...], axis_size: int, owner) -> int | None:
        return owner.source_provenance.source_alias_plane_index(source_aliases, axis_size)


class NoPlaneAxis(RuntimePlaneAxis):
    """The data has no leading plane dimension: it is one plane or one whole image."""

    name = "none"
    leads_data = False
    unstacked = True

    @classmethod
    def plane_index(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del projector, source_aliases
        return None

    @classmethod
    def axis_size(
        cls,
        projector: RuntimePlaneAxisProjector,
        source_aliases: tuple[str, ...],
    ) -> int | None:
        del projector, source_aliases
        return None

    @classmethod
    def projected_axis(cls, projected_plane_count: int) -> type[RuntimePlaneAxis]:
        raise ValueError("Data without a plane axis has no planes to project.")

    @classmethod
    def keeps_planes_of(cls, plane_axis: type[RuntimePlaneAxis]) -> bool:
        del plane_axis
        return False

    @classmethod
    def axis_when_stacked(cls) -> type[RuntimePlaneAxis]:
        return RuntimeSlicePlaneAxis

    @classmethod
    def compose_provenance(
        cls,
        provenances: Sequence[PlaneProvenance],
        *,
        scalar_sources: Sequence[PlaneProvenance],
        **topology: bool,
    ) -> PlaneProvenance:
        raise ValueError("Members are composed along a declared plane axis.")


class RuntimePlaneAxisProjector(ABC):
    """Nominal provider for execution-local runtime plane selection."""

    @abstractmethod
    def runtime_slice_plane_index(self) -> int | None:
        """Return the execution-local runtime-slice plane index."""

    def runtime_slice_axis_size(self) -> int | None:
        """Return the runtime-slice axis size for the current execution scope."""
        return None

    def source_binding_axis_plane_index(
        self, source_aliases: tuple[str, ...]
    ) -> int | None:
        """Return the execution-local source-binding plane index."""
        raise NotImplementedError(
            f"{type(self).__name__} does not provide source-binding plane projection."
        )

    def source_binding_axis_size(self, source_aliases: tuple[str, ...]) -> int | None:
        """Return the source-binding axis size for this execution scope."""
        return None


@dataclass(frozen=True, slots=True)
class RuntimePlaneProjection(RuntimePlaneAxisProjector, ABC):
    """Which planes of a runtime stack an execution scope works on.

    ``WholeStackProjection`` keeps the stack; ``StackPlaneSelection`` selects
    one explicitly proven plane.
    """

    plane_count: int | None = None

    selects_one_plane: ClassVar[bool]

    def __post_init__(self) -> None:
        if self.plane_count is None:
            return
        plane_count = int(self.plane_count)
        if plane_count <= 0:
            raise ValueError("Runtime-plane projection plane_count must be positive.")
        object.__setattr__(self, "plane_count", plane_count)

    @staticmethod
    def stack(plane_count: int | None = None) -> WholeStackProjection:
        """Preserve runtime-slice stacks for stack-scoped execution."""
        return WholeStackProjection(plane_count=plane_count)

    @staticmethod
    def selected(
        plane_index: int, plane_count: int | None = None
    ) -> StackPlaneSelection:
        """Select one runtime-slice plane from an explicit projection proof."""
        return StackPlaneSelection(plane_count=plane_count, plane_index=plane_index)

    @property
    def preserves_complete_axis(self) -> bool:
        """Whether this projection keeps every plane instead of selecting one."""
        return not self.selects_one_plane

    def runtime_slice_axis_size(self) -> int | None:
        """Return the grouped runtime-slice axis size when known."""
        return self.plane_count

    def answer_selects_one_plane(self, rows, MeasurementRowsAxisProjection):
        """Answer selects_one_plane branch on openhcs.core.payload.runtime_plane_projection.RuntimePlaneProjection."""
        return MeasurementRowsAxisProjection.from_rows(rows).project_runtime_slice_index(self.plane_index)


@dataclass(frozen=True, slots=True)
class WholeStackProjection(RuntimePlaneProjection):
    """Keep every plane of the runtime stack."""

    selects_one_plane = False

    def runtime_slice_plane_index(self) -> None:
        return None

    def answer_selects_one_plane(self, rows, MeasurementRowsAxisProjection):
        return rows


@dataclass(frozen=True, slots=True, kw_only=True)
class StackPlaneSelection(RuntimePlaneProjection):
    """Select one plane of the runtime stack."""

    plane_index: int

    selects_one_plane = True

    def __post_init__(self) -> None:
        RuntimePlaneProjection.__post_init__(self)
        plane_index = int(self.plane_index)
        if plane_index < 0:
            raise ValueError("Runtime-plane projection plane_index cannot be negative.")
        if self.plane_count is not None and plane_index >= self.plane_count:
            raise ValueError(
                "Runtime-plane projection plane_index must be within plane_count: "
                f"index {plane_index}, count {self.plane_count}."
            )
        object.__setattr__(self, "plane_index", plane_index)

    def runtime_slice_plane_index(self) -> int:
        return self.plane_index


class DebugValueFactProvider(ABC):
    """Nominal contract for runtime values that project debug inspection facts."""

    @abstractmethod
    def debug_value_facts(
        self,
        plane_projector: RuntimePlaneAxisProjector | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        """Return summary facts and optional plane projection for debug inspection."""


class ProjectorPresence(ABC):
    """Presence family for projector in RuntimePlaneAxisValueProjection.from_projector."""

    def for_projector_from_projector(
        self,
        axis: type[RuntimePlaneAxis],
        source_aliases: tuple[str, ...],
        owner: type[RuntimePlaneAxisValueProjection],
    ) -> RuntimePlaneAxisValueProjection | None:
        """Apply projector presence in RuntimePlaneAxisValueProjection.from_projector."""
        pass

    @classmethod
    def from_optional(cls, value: RuntimePlaneAxisProjector | None) -> ProjectorPresence:
        return AbsentProjectorPresence() if value is None else HeldProjectorPresence(value)


@dataclass(frozen=True)
class AbsentProjectorPresence(ProjectorPresence):
    """Absent `ProjectorPresence` carrying no value."""


@dataclass(frozen=True)
class HeldProjectorPresence(ProjectorPresence):
    """Held `ProjectorPresence` carrying its present value."""

    value: RuntimePlaneAxisProjector

    def for_projector_from_projector(
        self,
        axis: type[RuntimePlaneAxis],
        source_aliases: tuple[str, ...],
        owner: type[RuntimePlaneAxisValueProjection],
    ) -> RuntimePlaneAxisValueProjection | None:
        source_aliases = tuple(source_aliases)
        axis_size = axis.axis_size(self.value, source_aliases)
        if axis_size is None:
            return None
        return owner.for_plane(axis=axis, source_aliases=source_aliases, plane_index=axis.plane_index(self.value, source_aliases), axis_size=axis_size)


class ProjectionPresence2(ABC):
    """Presence family for projection in RuntimePlaneAxisValueProjection.require_axis_size."""

    @abstractmethod
    def for_projection_require_axis_size(self, value_name: str, slice_count: int) -> RuntimePlaneAxisValueProjection:
        """Apply projection presence in RuntimePlaneAxisValueProjection.require_axis_size."""
        ...

    @classmethod
    def from_optional(cls, value: RuntimePlaneAxisValueProjection | None) -> ProjectionPresence2:
        return AbsentProjectionPresence2() if value is None else HeldProjectionPresence2(value)


@dataclass(frozen=True)
class AbsentProjectionPresence2(ProjectionPresence2):
    """Absent `ProjectionPresence2` carrying no value."""

    def for_projection_require_axis_size(self, value_name: str, slice_count: int) -> RuntimePlaneAxisValueProjection:
        raise ValueError(f'{value_name} require an exact source plane projection of {slice_count} plane(s).')


@dataclass(frozen=True)
class HeldProjectionPresence2(ProjectionPresence2):
    """Held `ProjectionPresence2` carrying its present value."""

    value: RuntimePlaneAxisValueProjection

    def for_projection_require_axis_size(self, value_name: str, slice_count: int) -> RuntimePlaneAxisValueProjection:
        if self.value.axis_size != slice_count:
            raise ValueError(f'{value_name} require an exact source plane projection of {slice_count} plane(s).')
        return self.value


class ProjectionPresence4(ABC):
    """Presence family for projection in RuntimePlaneAxisValueProjection.require_complete_projection."""

    @abstractmethod
    def for_projection_require_complete_projection(self, value_name: str) -> RuntimePlaneAxisValueProjection:
        """Apply projection presence in RuntimePlaneAxisValueProjection.require_complete_projection."""
        ...

    @classmethod
    def from_optional(cls, value: RuntimePlaneAxisValueProjection | None) -> ProjectionPresence4:
        return AbsentProjectionPresence4() if value is None else HeldProjectionPresence4(value)


@dataclass(frozen=True)
class AbsentProjectionPresence4(ProjectionPresence4):
    """Absent `ProjectionPresence4` carrying no value."""

    def for_projection_require_complete_projection(self, value_name: str) -> RuntimePlaneAxisValueProjection:
        raise ValueError(f'{value_name} requires a complete input stack projection.')


@dataclass(frozen=True)
class HeldProjectionPresence4(ProjectionPresence4):
    """Held `ProjectionPresence4` carrying its present value."""

    value: RuntimePlaneAxisValueProjection

    def for_projection_require_complete_projection(self, value_name: str) -> RuntimePlaneAxisValueProjection:
        return self.value.require_complete_axis(value_name=value_name)


class ProjectionPresence3(ABC):
    """Presence family for projection in RuntimePlaneAxisValueProjection.require_runtime_slice_projection."""

    @abstractmethod
    def for_projection_require_runtime_slice_projection(self, message: str) -> RuntimePlaneAxisValueProjection:
        """Apply projection presence in RuntimePlaneAxisValueProjection.require_runtime_slice_projection."""
        ...

    @classmethod
    def from_optional(cls, value: RuntimePlaneAxisValueProjection | None) -> ProjectionPresence3:
        return AbsentProjectionPresence3() if value is None else HeldProjectionPresence3(value)


@dataclass(frozen=True)
class AbsentProjectionPresence3(ProjectionPresence3):
    """Absent `ProjectionPresence3` carrying no value."""

    def for_projection_require_runtime_slice_projection(self, message: str) -> RuntimePlaneAxisValueProjection:
        raise ValueError(message)


@dataclass(frozen=True)
class HeldProjectionPresence3(ProjectionPresence3):
    """Held `ProjectionPresence3` carrying its present value."""

    value: RuntimePlaneAxisValueProjection

    def for_projection_require_runtime_slice_projection(self, message: str) -> RuntimePlaneAxisValueProjection:
        self.value.axis.require_runtime_slices(message)
        return self.value


@dataclass(frozen=True, slots=True)
class RuntimePlaneAxisValueProjection(RuntimeSliceIndexedValue, DebugValueFactProvider, ABC):
    """Projection of values that explicitly carry a declared runtime plane axis.

    ``WholeAxisProjection`` keeps every plane of the axis;
    ``SelectedPlaneProjection`` selects one.
    """

    axis: type[RuntimePlaneAxis]
    source_aliases: tuple[str, ...]
    axis_size: int

    preserves_complete_axis: ClassVar[bool]
    """Whether this projection keeps every plane instead of selecting one."""

    def __post_init__(self) -> None:
        axis = RuntimePlaneAxis.require_member(self.axis)
        if axis.unstacked:
            raise ValueError(
                "RuntimePlaneAxisValueProjection requires an axis that leads the data."
            )
        source_aliases = tuple(self.source_aliases)
        if any(not isinstance(alias, str) or not alias for alias in source_aliases):
            raise ValueError(
                "RuntimePlaneAxisValueProjection.source_aliases must contain "
                "non-empty strings."
            )
        axis_size = int(self.axis_size)
        if axis_size <= 0:
            raise ValueError(
                "RuntimePlaneAxisValueProjection.axis_size must be positive."
            )
        object.__setattr__(self, "axis", axis)
        object.__setattr__(self, "source_aliases", source_aliases)
        object.__setattr__(self, "axis_size", axis_size)

    def debug_value_facts(
        self,
        plane_projector: RuntimePlaneAxisProjector | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        return [f"declared_cardinality={self.axis_size}"], self

    @property
    def selects_one_plane(self) -> bool:
        """Whether this projection selects one plane of its axis."""
        return not self.preserves_complete_axis

    @abstractmethod
    def selected_planes(self) -> tuple[int, ...]:
        """Return the plane indices of the axis this projection keeps."""

    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        """Whether ``other`` keeps or selects the same planes the same way."""
        return (
            self.preserves_complete_axis == other.preserves_complete_axis
            and self.selected_planes() == other.selected_planes()
        )

    @staticmethod
    def for_plane(
        *,
        axis: type[RuntimePlaneAxis],
        plane_index: int | None,
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Build from a resolver's answer: an index selects, ``None`` keeps the axis."""
        if plane_index is None:
            return WholeAxisProjection(axis, tuple(source_aliases), axis_size)
        return SelectedPlaneProjection(
            axis, tuple(source_aliases), axis_size, plane_index
        )

    @classmethod
    def from_source_declaration(
        cls,
        axis: type[RuntimePlaneAxis],
        source: PlaneProvenance,
    ) -> RuntimePlaneAxisValueProjection | None:
        """Construct the retained axis declared by an exact source-image value.

        A missing axis declares no plane projection, even when provenance has
        multiple contributors. Cardinality and aliases come from that source
        source declaration; array rank never supplies spatial meaning.
        """
        if axis.unstacked:
            return None
        return cls.preserve(
            axis=axis,
            axis_size=source.source_plane_count,
            source_aliases=source.source_image_names,
        )

    @classmethod
    def from_projector(
        cls,
        projector: ProjectorPresence,
        axis: type[RuntimePlaneAxis],
        source_aliases: tuple[str, ...],
    ) -> RuntimePlaneAxisValueProjection | None:
        """Return the runtime-axis projection declared by a runtime projector."""
        return projector.for_projector_from_projector(axis, source_aliases, cls)

    def validate_source_declaration(
        self, axis: type[RuntimePlaneAxis], source: PlaneProvenance,
    ) -> None:
        """Check an explicit projection against retained acquisition declarations."""
        if axis.unstacked:
            return
        declared_count = source.source_plane_count
        if self.axis is not axis or (
            declared_count > 0 and self.axis_size != declared_count
        ):
            raise ValueError(
                "Object-label plane projection conflicts with the source-image "
                "axis declaration."
            )

    @classmethod
    def require_from_projector(
        cls,
        projector: RuntimePlaneAxisProjector,
        axis: type[RuntimePlaneAxis],
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Return the complete projection declared for one runtime image axis."""

        projection = cls.from_projector(ProjectorPresence.from_optional(projector), axis, source_aliases)
        if projection is None:
            raise ValueError(
                f"Declared {axis.name!r} image axis has no runtime cardinality."
            )
        return projection

    @classmethod
    def from_selected_plane(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        plane_index: int,
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Return a projection whose explicit plane proof is already resolved."""
        return SelectedPlaneProjection(
            axis, tuple(source_aliases), axis_size, plane_index
        )

    @classmethod
    def preserve(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> RuntimePlaneAxisValueProjection:
        """Declare a complete runtime axis without selecting one plane."""

        return WholeAxisProjection(axis, tuple(source_aliases), axis_size)

    def selected_plane(self, plane_index: int) -> RuntimePlaneAxisValueProjection:
        """Select one plane while preserving this declaration's exact axis."""

        return self.from_selected_plane(
            axis=self.axis,
            source_aliases=self.source_aliases,
            plane_index=plane_index,
            axis_size=self.axis_size,
        )

    def project_runtime_slice(
        self, slice_index: int
    ) -> RuntimePlaneAxisValueProjection:
        """Select the projection carried into one runtime-slice invocation."""
        return self.selected_plane(slice_index)

    @staticmethod
    def require_axis_size(
        projection: ProjectionPresence2,
        slice_count: int,
        *,
        value_name: str,
    ) -> RuntimePlaneAxisValueProjection:
        """Require a declared projection whose axis carries ``slice_count`` planes."""
        return projection.for_projection_require_axis_size(value_name, slice_count)

    @staticmethod
    def require_runtime_slice_projection(
        projection: ProjectionPresence3, message: str
    ) -> RuntimePlaneAxisValueProjection:
        """Return ``projection`` when it is declared on the runtime-slice axis."""
        return projection.for_projection_require_runtime_slice_projection(message)

    @staticmethod
    def require_runtime_slice_axis(
        projection: RuntimePlaneAxisValueProjection | None,
        slice_count: int,
        *,
        value_name: str,
    ) -> RuntimePlaneAxisValueProjection:
        """Require the runtime-slice axis, declared with ``slice_count`` planes."""
        projection = RuntimePlaneAxisValueProjection.require_runtime_slice_projection(
            ProjectionPresence3.from_optional(projection), f"{value_name} requires an exact runtime slice projection."
        )
        if projection.axis_size != slice_count:
            raise ValueError(
                f"{value_name} count must exactly match the declared runtime plane "
                f"axis: {slice_count} != {projection.axis_size}."
            )
        return projection

    @abstractmethod
    def require_plane_index(self) -> int:
        """Return the selected plane index required by a projected invocation."""

    @abstractmethod
    def require_complete_axis(self, *, value_name: str) -> Self:
        """Require that this declaration preserves every input plane."""

    @classmethod
    def require_complete_projection(
        cls,
        projection: ProjectionPresence4,
        *,
        value_name: str,
    ) -> RuntimePlaneAxisValueProjection:
        """Require an optional invocation projection to be a complete input axis."""

        return projection.for_projection_require_complete_projection(value_name)

    def dense_shape_carries_axis(self, shape: Sequence[int]) -> bool:
        """Return whether a dense shape carries this declared leading axis."""

        shape = tuple(int(size) for size in shape)
        spatial_rank = AxisFamily.active().payload_spatial_rank
        return len(shape) > spatial_rank and shape[0] == self.axis_size

    def validate_shape(self, shape: Sequence[int], *, value_name: str) -> None:
        """Validate a dense shape against this declared runtime axis."""
        shape = tuple(int(size) for size in shape)
        if not self.dense_shape_carries_axis(shape):
            raise ValueError(
                f"{value_name} does not match its declared {self.axis.name!r} "
                f"axis of size {self.axis_size}: shape {shape!r}."
            )

    @staticmethod
    def validate_plane_index(plane_index: int, shape: tuple[int, ...]) -> None:
        """Validate a selected source-binding plane against dense data shape."""
        if plane_index < 0 or plane_index >= shape[0]:
            raise RuntimeError(
                f"Runtime plane-axis projection produced an out-of-range plane index {plane_index} for shape {shape!r}."
            )


@dataclass(frozen=True, slots=True)
class WholeAxisProjection(RuntimePlaneAxisValueProjection):
    """Keep every plane of the declared axis."""

    preserves_complete_axis = True

    @classmethod
    def preserve(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> Self:
        return cls(axis, tuple(source_aliases), axis_size)

    def selected_planes(self) -> tuple[int, ...]:
        return tuple(range(self.axis_size))

    def require_plane_index(self) -> int:
        raise ValueError(
            "Runtime plane projection requires an explicitly selected plane."
        )

    def require_complete_axis(self, *, value_name: str) -> Self:
        del value_name
        return self


@dataclass(frozen=True, slots=True)
class SelectedPlaneProjection(RuntimePlaneAxisValueProjection):
    """Select one plane of the declared axis."""

    plane_index: int

    preserves_complete_axis = False

    def __post_init__(self) -> None:
        RuntimePlaneAxisValueProjection.__post_init__(self)
        plane_index = int(self.plane_index)
        if plane_index < 0 or plane_index >= self.axis_size:
            raise ValueError(
                "RuntimePlaneAxisValueProjection.plane_index must be within "
                f"axis_size: index {plane_index}, size {self.axis_size}."
            )
        object.__setattr__(self, "plane_index", plane_index)

    def selected_planes(self) -> tuple[int, ...]:
        return (self.plane_index,)

    def require_plane_index(self) -> int:
        return self.plane_index

    def require_complete_axis(self, *, value_name: str) -> Self:
        raise ValueError(f"{value_name} requires a complete input stack projection.")

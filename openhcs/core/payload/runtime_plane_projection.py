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

    def align_for_measurement_image(
        self,
        image_payload: Any,
        *,
        raw_labels: Any,
        label_payload: Any = None,
    ) -> Any:
        """Align these labels into ``image_payload``'s declared source domain."""
        return image_payload.align_measurement_labels(
            raw_labels,
            label_payload=label_payload,
        )

    def validate_for_measurement_image(
        self,
        image_payload: Any,
        *,
        raw_labels: Any,
        label_payload: Any,
        validate_dense_pair: Any,
    ) -> None:
        """Validate shape alignment against ``image_payload``."""
        image_payload.validate_measurement_alignment(
            raw_labels,
            label_payload=label_payload,
            validate_dense_pair=validate_dense_pair,
        )

    def aligned_stack_label_slices(
        self,
        slice_count: int,
        *,
        label_payload: Any,
        project_plane: Any,
    ) -> tuple[Any, ...]:
        """Project scalar/plane-scoped labels onto an aligned stack's slices."""
        if label_payload is None or label_payload.runtime_slice_plane_count() != slice_count:
            raise ValueError(
                "AlignedImageStack measurement images require labels with a declared "
                "plane-scoped runtime-slice axis."
            )
        return tuple(
            label_payload.with_projected_plane(
                project_plane(label_payload.labels, index, plane_count=slice_count),
                index,
            )
            for index in range(slice_count)
        )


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


class RuntimeSliceIdentityProjectableValue(RuntimeSliceInvariantValue):
    """A value that is stamped with the execution slice it was produced in."""

    @abstractmethod
    def with_runtime_slice_identity(
        self, *, slice_index: int, slice_count: int
    ) -> Self:
        """Return the value with execution-slice identity applied."""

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
    one_plane_per_runtime_slice: ClassVar[bool] = False
    """Each plane is one runtime slice of the invocation."""
    one_plane_per_source_binding: ClassVar[bool] = False
    """Each plane is one bound source image."""
    keeps_image_whole: ClassVar[bool] = True
    """An image with this axis can still be one whole image of its spatial domain."""

    @classmethod
    def as_leading_axis_tuple(cls) -> tuple[type[RuntimePlaneAxis], ...]:
        """Return ``(cls,)`` for leading axes and ``()`` for ``NoPlaneAxis``."""
        return (cls,)

    @classmethod
    def require_leading_data(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        """Raise ``error(message)`` unless this axis puts a leading plane dimension on the data."""
        del message, error

    @classmethod
    def require_unstacked(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        """Raise ``error(message)`` unless the data has no leading plane dimension."""
        raise error(message)

    @classmethod
    def prepare_batch_object_intensity_labels(
        cls,
        *,
        labels: Any,
        image_data: Any,
        slice_index: int | None,
        factory: Any,
    ) -> Any:
        """Prepare batch object-intensity labels unless this axis binds one plane per source."""
        return factory(image=image_data, labels=labels, slice_index=slice_index)

    @classmethod
    def require_matching_if_leading(
        cls,
        expected: type[RuntimePlaneAxis],
        message: str,
        *,
        error: type[Exception] = ValueError,
    ) -> None:
        """When this axis leads data, require it to match ``expected``."""
        if cls is not expected:
            raise error(message)

    @classmethod
    def choose_by_leading(cls, *, leading: Any, unstacked: Any) -> Any:
        """Return ``leading`` for leading axes or ``unstacked`` for ``NoPlaneAxis``."""
        del unstacked
        return leading

    @classmethod
    def when_leading(cls, fn: Any) -> Any:
        """Invoke ``fn(cls)`` for leading axes, else return ``None``."""
        return fn(cls)

    @classmethod
    def when_unstacked(cls, fn: Any) -> Any:
        """Invoke ``fn(cls)`` for ``NoPlaneAxis``, else return ``None``."""
        del fn
        return None

    @classmethod
    def combine_plane_axis(
        cls, fallback: type[RuntimePlaneAxis]
    ) -> type[RuntimePlaneAxis]:
        """Combine this plane axis with a fallback metadata plane axis."""
        fallback.require_matching_if_leading(
            cls,
            "Cannot combine image metadata with conflicting plane axes: "
            f"{cls.name!r} != {fallback.name!r}.",
        )
        return cls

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
        return tuple(
            leading
            for axis in cls.__registry__.values()
            for leading in axis.as_leading_axis_tuple()
        )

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
        return plane_axis.choose_by_leading(
            leading=plane_axis is cls,
            unstacked=True,
        )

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
    def prepare_batch_object_intensity_labels(
        cls,
        *,
        labels: Any,
        image_data: Any,
        slice_index: int | None,
        factory: Any,
    ) -> Any:
        del labels, image_data, slice_index, factory
        return None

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

    @classmethod
    def as_leading_axis_tuple(cls) -> tuple[type[RuntimePlaneAxis], ...]:
        return ()

    @classmethod
    def require_leading_data(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        raise error(message)

    @classmethod
    def require_unstacked(
        cls, message: str, *, error: type[Exception] = ValueError
    ) -> None:
        del message, error

    @classmethod
    def require_matching_if_leading(
        cls,
        expected: type[RuntimePlaneAxis],
        message: str,
        *,
        error: type[Exception] = ValueError,
    ) -> None:
        del expected, message, error

    @classmethod
    def choose_by_leading(cls, *, leading: Any, unstacked: Any) -> Any:
        del leading
        return unstacked

    @classmethod
    def when_leading(cls, fn: Any) -> Any:
        del fn
        return None

    @classmethod
    def when_unstacked(cls, fn: Any) -> Any:
        return fn(cls)

    @classmethod
    def combine_plane_axis(
        cls, fallback: type[RuntimePlaneAxis]
    ) -> type[RuntimePlaneAxis]:
        return fallback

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
class RuntimePlaneProjection(RuntimePlaneAxisProjector):
    """Which planes of a runtime stack an execution scope works on.

    ``WholeStackProjection`` keeps the stack; ``StackPlaneSelection`` selects
    one explicitly proven plane.
    """

    plane_count: int | None = None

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

    def runtime_slice_axis_size(self) -> int | None:
        """Return the grouped runtime-slice axis size when known."""
        return self.plane_count

    def answer_selects_one_plane(self, rows, MeasurementRowsAxisProjection):
        """Answer selects_one_plane branch on openhcs.core.payload.runtime_plane_projection.RuntimePlaneProjection."""
        return MeasurementRowsAxisProjection.from_rows(rows).project_runtime_slice_index(self.plane_index)


@dataclass(frozen=True, slots=True)
class WholeStackProjection(RuntimePlaneProjection):
    """Keep every plane of the runtime stack."""

    def runtime_slice_plane_index(self) -> None:
        return None

    def answer_selects_one_plane(self, rows, MeasurementRowsAxisProjection):
        return rows


@dataclass(frozen=True, slots=True, kw_only=True)
class StackPlaneSelection(RuntimePlaneProjection):
    """Select one plane of the runtime stack."""

    plane_index: int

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
class RuntimePlaneAxisValueProjection(RuntimeSliceIndexedValue, DebugValueFactProvider):
    """Projection of values that explicitly carry a declared runtime plane axis.

    ``WholeAxisProjection`` keeps every plane of the axis;
    ``SelectedPlaneProjection`` selects one.
    """

    axis: type[RuntimePlaneAxis]
    source_aliases: tuple[str, ...]
    axis_size: int

    def __post_init__(self) -> None:
        axis = RuntimePlaneAxis.require_member(self.axis)
        axis.require_leading_data(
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

    @abstractmethod
    def plane_coordinate_label(self) -> str:
        """Return the debug label for this projection's plane coordinate."""

    @abstractmethod
    def selected_planes(self) -> tuple[int, ...]:
        """Return the plane indices of the axis this projection keeps."""

    @abstractmethod
    def _matches_whole_axis(self, axis_size: int) -> bool:
        """Return whether this projection keeps a whole axis of ``axis_size``."""

    @abstractmethod
    def _matches_selected_plane(self, plane_index: int) -> bool:
        """Return whether this projection selects ``plane_index``."""

    @abstractmethod
    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        """Whether ``other`` keeps or selects the same planes the same way."""

    def matches_aligned_projection(
        self, other: RuntimePlaneAxisValueProjection
    ) -> bool:
        """Whether ``other`` preserves this exact plane axis, selection, and cardinality."""
        return (
            other.axis is self.axis
            and other.selects_same_planes(self)
            and other.axis_size == self.axis_size
        )

    @abstractmethod
    def choose(self, *, whole: Any, selected: Any) -> Any:
        """Return ``whole`` when preserving the axis or ``selected`` when selecting one plane."""

    @abstractmethod
    def when_selected(self, build_fn: Any) -> Any:
        """Call ``build_fn(self)`` when selecting one plane, else return ``None``."""

    @abstractmethod
    def project_selected_value(self, value: Any, project_fn: Any) -> Any:
        """Apply ``project_fn(value, self)`` when selecting one plane, else return ``value``."""

    @abstractmethod
    def apply_undeclared_plane_axis(self, output_value: Any) -> Any:
        """Attach this projection's axis to an undeclared output when preserving the axis."""

    @abstractmethod
    def require_single_plane_for_payload_measurement(self) -> Self:
        """Require that payload-scoped measurement lookup resolves to one plane."""

    @abstractmethod
    def measurement_axis_values_for_payload(self) -> tuple[int, ...]:
        """Return the measurement row axis values for a payload-scoped label domain."""

    @abstractmethod
    def allowed_measurement_row_axis_values(
        self, row_axis_values: tuple[int, ...]
    ) -> tuple[int, ...]:
        """Return allowed observed row axis values for this projection."""

    @abstractmethod
    def measurement_planes_for_labels(self, labels: Any, project_plane: Any) -> tuple[Any, ...]:
        """Project or validate plane-scoped object labels for measurement."""

    @abstractmethod
    def resolve_label_alignment_projection(
        self, declared_projection: RuntimePlaneAxisValueProjection
    ) -> RuntimePlaneAxisValueProjection | None:
        """Resolve label alignment plane selection against ``declared_projection``."""

    @abstractmethod
    def resolve_adapter_image(
        self, projected: Any, *, full_stack_fn: Any, slice_fn: Any
    ) -> Any:
        """Return the adapter's projected image for either whole-axis or single-plane execution."""

    @abstractmethod
    def resolve_preserved_invocation_projection(self, payload_projection_fn: Any) -> Any:
        """Return the preserved payload projection when keeping the axis, else ``None``."""

    @abstractmethod
    def resolve_measurement_vector_value(self, vector: Any) -> Any:
        """Return the runtime argument representation of a measurement vector."""

    @abstractmethod
    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        """Validate and contextualize derived image metadata for this projection."""

    @abstractmethod
    def requires_multi_plane_source_identity(
        self, plane_axis: type[RuntimePlaneAxis]
    ) -> bool:
        """Return whether an unstacked payload lacks required multi-plane source identity."""

    @abstractmethod
    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        """Contextualize an image rendered from object labels under this projection."""

    @abstractmethod
    def requires_label_output_plane_contextualization(self, labels: Any) -> bool:
        """Return whether label-rendered image output needs undeclared plane contextualization."""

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
        return axis.when_leading(
            lambda leading_axis: cls.preserve(
                axis=leading_axis,
                axis_size=source.source_plane_count,
                source_aliases=source.source_image_names,
            )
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
        def _validate(leading_axis: type[RuntimePlaneAxis]) -> None:
            declared_count = source.source_plane_count
            if self.axis is not leading_axis or (
                declared_count > 0 and self.axis_size != declared_count
            ):
                raise ValueError(
                    "Object-label plane projection conflicts with the source-image "
                    "axis declaration."
                )

        axis.when_leading(_validate)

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
    def require_complete_axis(
        self,
        *,
        value_name: str = "",
        message: str | None = None,
        error: type[Exception] = ValueError,
    ) -> Self:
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

    @classmethod
    def preserve(
        cls,
        *,
        axis: type[RuntimePlaneAxis],
        axis_size: int,
        source_aliases: tuple[str, ...] = (),
    ) -> Self:
        return cls(axis, tuple(source_aliases), axis_size)

    def plane_coordinate_label(self) -> str:
        return "preserved"

    def selected_planes(self) -> tuple[int, ...]:
        return tuple(range(self.axis_size))

    def _matches_whole_axis(self, axis_size: int) -> bool:
        return self.axis_size == axis_size

    def _matches_selected_plane(self, plane_index: int) -> bool:
        del plane_index
        return False

    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        return other._matches_whole_axis(self.axis_size)

    def choose(self, *, whole: Any, selected: Any) -> Any:
        del selected
        return whole

    def when_selected(self, build_fn: Any) -> Any:
        del build_fn
        return None

    def project_selected_value(self, value: Any, project_fn: Any) -> Any:
        del project_fn
        return value

    def apply_undeclared_plane_axis(self, output_value: Any) -> Any:
        return output_value.with_undeclared_plane_axis(self)

    def require_single_plane_for_payload_measurement(self) -> Self:
        if self.axis_size != 1:
            raise ValueError(
                "Payload-scoped object-label measurement lookup requires one "
                "selected runtime slice, but the invocation preserves "
                f"{self.axis_size} {self.axis.name!r} plane(s)."
            )
        return self

    def measurement_axis_values_for_payload(self) -> tuple[int, ...]:
        return (0,)

    def allowed_measurement_row_axis_values(
        self, row_axis_values: tuple[int, ...]
    ) -> tuple[int, ...]:
        return row_axis_values

    def measurement_planes_for_labels(self, labels: Any, project_plane: Any) -> tuple[Any, ...]:
        plane_count = labels.declared_plane_count()
        if plane_count is None:
            raise ValueError(
                "Stack-scoped plane object labels require an explicit label-plane stack."
            )
        if plane_count != self.axis_size:
            raise ValueError(
                "Plane-scoped object-label count must equal the declared runtime axis size: "
                f"{plane_count} != {self.axis_size}."
            )
        return tuple(
            labels.with_projected_plane(
                project_plane(labels.labels, index, plane_count=plane_count), index
            )
            for index in range(self.axis_size)
        )

    def resolve_label_alignment_projection(
        self, declared_projection: RuntimePlaneAxisValueProjection
    ) -> RuntimePlaneAxisValueProjection | None:
        if declared_projection.axis_size != 1:
            return None
        return declared_projection.selected_plane(0)

    def resolve_adapter_image(
        self, projected: Any, *, full_stack_fn: Any, slice_fn: Any
    ) -> Any:
        del slice_fn
        return full_stack_fn(projected)

    def resolve_preserved_invocation_projection(self, payload_projection_fn: Any) -> Any:
        return payload_projection_fn()

    def resolve_measurement_vector_value(self, vector: Any) -> Any:
        return vector.slice_aligned_value

    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        for owner_name, metadata in (
            ("source", source_metadata),
            ("output", output_metadata),
        ):
            metadata.plane_axis.require_matching_if_leading(
                self.axis,
                f"Derived image {owner_name} metadata axis conflicts with "
                "the invocation projection: "
                f"{metadata.plane_axis.name!r} != {self.axis.name!r}.",
            )
        source_metadata = source_metadata.with_indexed_source_plane_provenance(
            self.axis_size
        )

        def _validate_and_index_output(_axis: type[RuntimePlaneAxis]) -> Any:
            self.validate_shape(
                data.geometry.shape,
                value_name="Derived image payload",
            )
            return output_metadata.with_indexed_source_plane_provenance(self.axis_size)

        indexed_output = declared_output_axis.when_leading(_validate_and_index_output)
        if indexed_output is not None:
            output_metadata = indexed_output
        return source_metadata, output_metadata

    def requires_multi_plane_source_identity(
        self, plane_axis: type[RuntimePlaneAxis]
    ) -> bool:
        return self.axis_size > 1 and plane_axis.choose_by_leading(
            leading=False, unstacked=True
        )

    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        source_metadata = labels.metadata
        plane_count = source_metadata.source_provenance.source_plane_count
        if plane_count != self.axis_size:
            raise ValueError(
                "Object-label image output source-plane provenance must match the "
                "declared runtime plane axis: "
                f"{plane_count} != {self.axis_size}."
            )
        self.validate_shape(
            output.geometry.shape,
            value_name="Object-label image output payload",
        )
        contextualized_output = output.metadata.replace_fields(
            plane_axis=self.axis,
        ).attach_to(output)
        return source_metadata.derive_payload(
            labels, contextualized_output, plane_projection=self,
        )

    def requires_label_output_plane_contextualization(self, labels: Any) -> bool:
        return labels.can_contextualize_output_plane()

    def require_plane_index(self) -> int:
        raise ValueError(
            "Runtime plane projection requires an explicitly selected plane."
        )

    def require_complete_axis(
        self,
        *,
        value_name: str = "",
        message: str | None = None,
        error: type[Exception] = ValueError,
    ) -> Self:
        del value_name, message, error
        return self


@dataclass(frozen=True, slots=True)
class SelectedPlaneProjection(RuntimePlaneAxisValueProjection):
    """Select one plane of the declared axis."""

    plane_index: int

    def __post_init__(self) -> None:
        RuntimePlaneAxisValueProjection.__post_init__(self)
        plane_index = int(self.plane_index)
        if plane_index < 0 or plane_index >= self.axis_size:
            raise ValueError(
                "RuntimePlaneAxisValueProjection.plane_index must be within "
                f"axis_size: index {plane_index}, size {self.axis_size}."
            )
        object.__setattr__(self, "plane_index", plane_index)

    def plane_coordinate_label(self) -> str:
        return str(self.plane_index)

    def selected_planes(self) -> tuple[int, ...]:
        return (self.plane_index,)

    def _matches_whole_axis(self, axis_size: int) -> bool:
        del axis_size
        return False

    def _matches_selected_plane(self, plane_index: int) -> bool:
        return self.plane_index == plane_index

    def selects_same_planes(self, other: RuntimePlaneAxisValueProjection) -> bool:
        return other._matches_selected_plane(self.plane_index)

    def choose(self, *, whole: Any, selected: Any) -> Any:
        del whole
        return selected

    def when_selected(self, build_fn: Any) -> Any:
        return build_fn(self)

    def project_selected_value(self, value: Any, project_fn: Any) -> Any:
        return project_fn(value, self)

    def apply_undeclared_plane_axis(self, output_value: Any) -> Any:
        return output_value

    def require_single_plane_for_payload_measurement(self) -> Self:
        return self

    def measurement_axis_values_for_payload(self) -> tuple[int, ...]:
        return self.selected_planes()

    def allowed_measurement_row_axis_values(
        self, row_axis_values: tuple[int, ...]
    ) -> tuple[int, ...]:
        del row_axis_values
        return tuple(range(self.axis_size))

    def measurement_planes_for_labels(self, labels: Any, project_plane: Any) -> tuple[Any, ...]:
        del project_plane
        plane_count = labels.declared_plane_count()
        if plane_count is not None:
            raise ValueError(
                "Grouped plane-scoped object labels must already be projected to one "
                f"label value, but {type(labels).__name__} carries {plane_count} planes."
            )
        return (labels,)

    def resolve_label_alignment_projection(
        self, declared_projection: RuntimePlaneAxisValueProjection
    ) -> RuntimePlaneAxisValueProjection | None:
        if declared_projection.axis_size == 1:
            return declared_projection.selected_plane(0)
        if self.axis_size != declared_projection.axis_size:
            raise ValueError(
                "Object-label runtime plane-axis cardinality conflicts with its "
                "declared local payload: "
                f"{self.axis_size} != {declared_projection.axis_size}."
            )
        return declared_projection.selected_plane(self.plane_index)

    def resolve_adapter_image(
        self, projected: Any, *, full_stack_fn: Any, slice_fn: Any
    ) -> Any:
        del full_stack_fn
        return slice_fn(projected, self)

    def resolve_preserved_invocation_projection(self, payload_projection_fn: Any) -> Any:
        del payload_projection_fn
        return None

    def resolve_measurement_vector_value(self, vector: Any) -> Any:
        return vector.single_slice_array()

    def validate_derived_image_metadata(
        self,
        *,
        source_metadata: Any,
        output_metadata: Any,
        declared_output_axis: type[RuntimePlaneAxis],
        data: Any,
    ) -> tuple[Any, Any]:
        del declared_output_axis, data
        for owner_name, metadata in (
            ("source", source_metadata),
            ("output", output_metadata),
        ):
            metadata.plane_axis.require_unstacked(
                f"Derived image {owner_name} metadata retains an unconsumed "
                f"{metadata.plane_axis.name!r} axis after the invocation "
                "selected one plane."
            )
        return source_metadata, output_metadata

    def requires_multi_plane_source_identity(
        self, plane_axis: type[RuntimePlaneAxis]
    ) -> bool:
        del plane_axis
        return False

    def contextualize_label_image_output(self, labels: Any, output: Any) -> Any:
        return labels.metadata.derive_payload(labels, output, plane_projection=self)

    def requires_label_output_plane_contextualization(self, labels: Any) -> bool:
        del labels
        return False

    def require_plane_index(self) -> int:
        return self.plane_index

    def require_complete_axis(
        self,
        *,
        value_name: str = "",
        message: str | None = None,
        error: type[Exception] = ValueError,
    ) -> Self:
        if message is not None:
            raise error(message.format(plane_index=self.plane_index))
        raise error(f"{value_name} requires a complete input stack projection.")

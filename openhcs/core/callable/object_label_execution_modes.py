"""Nominal execution modes for object-label special-input domains."""

from __future__ import annotations

from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from metaclass_registry import AutoRegisterMeta

from openhcs.core.payload.aligned_image_payload import (
    FullStackExecution,
    ImagePayloadExecutionMode,
    RegistryKeySkipIfNoKeyMixin7,
)
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection


class SingletonRuntimeSlice(ABC):
    """Whether a scalar image binds to a singleton runtime plane slice."""

    def apply(self, kwargs: Mapping[str, Any]) -> Mapping[str, Any]:
        return kwargs


class NoSingletonRuntimeSlice(SingletonRuntimeSlice):
    """No singleton runtime slice projection applies to invocation kwargs."""


@dataclass(frozen=True, slots=True)
class SelectedSingletonRuntimeSlice(SingletonRuntimeSlice):
    """One singleton runtime plane slice projected onto invocation kwargs."""

    plane_projection: RuntimePlaneAxisValueProjection

    def apply(self, kwargs: Mapping[str, Any]) -> Mapping[str, Any]:
        return RuntimeSliceProjection.kwargs_for_slice(kwargs, self.plane_projection)


class ObjectLabelInputExecutionMode(
    RegistryKeySkipIfNoKeyMixin7,
    ABC,
    metaclass=AutoRegisterMeta,
):
    """How a callable consumes object-label special-input domains."""

    @classmethod
    def preserves_full_stack(cls, *, image_stack_required: bool) -> bool:
        """Return whether binding must preserve the declared label stack."""
        del image_stack_required
        return False

    @classmethod
    def invocation_kwargs(
        cls,
        kwargs: Mapping[str, Any],
        *,
        singleton_slice: SingletonRuntimeSlice,
        semantic_controls: Mapping[str, Any],
    ) -> dict[str, Any]:
        """Match a scalar image to its declared singleton runtime root.

        Labels can consume a singleton root only after the image's final
        execution mode and retained plane projection have been resolved.
        """
        return {**singleton_slice.apply(kwargs), **semantic_controls}

    @classmethod
    def semantic_label_payload(cls, source_projected_payload, completion_payload):
        """Return the label payload that represents this measurement domain."""
        raise TypeError(
            f"{cls.__name__} declares no object-measurement label domain."
        )

    @classmethod
    def image_execution_mode(
        cls,
        labels,
        default: type[ImagePayloadExecutionMode],
        *,
        runtime_slice_count: int | None = None,
    ) -> type[ImagePayloadExecutionMode]:
        """Return the image execution mode for the semantic label payload."""
        raise TypeError(
            f"{cls.__name__} declares no object-measurement execution mode."
        )


class SliceAlignedLabels(ObjectLabelInputExecutionMode):
    """Labels are consumed plane by plane, aligned with the image."""

    key = "slice_aligned"

    @classmethod
    def semantic_label_payload(cls, source_projected_payload, completion_payload):

        del source_projected_payload
        projection = completion_payload.declared_plane_projection()
        if projection is not None and projection.axis_size == 1:
            return RuntimeSliceProjection.value_for_singleton_slice(
                completion_payload,
                source_description="Slice-aligned object-label input",
            )
        return completion_payload

    @classmethod
    def image_execution_mode(cls, labels, default, *, runtime_slice_count=None):

        if labels.object_label_domain().scope.ids_span_payload:
            return default.for_payload_scoped_labels(runtime_slice_count)
        return default.for_plane_scoped_labels(labels.declared_plane_projection())


class FullStackLabels(ObjectLabelInputExecutionMode):
    """Labels are consumed as one whole stack."""

    key = "full_stack"

    @classmethod
    def preserves_full_stack(cls, *, image_stack_required: bool) -> bool:
        del image_stack_required
        return True

    @classmethod
    def semantic_label_payload(cls, source_projected_payload, completion_payload):
        del completion_payload
        return source_projected_payload

    @classmethod
    def image_execution_mode(cls, labels, default, *, runtime_slice_count=None):
        del labels, default, runtime_slice_count
        return FullStackExecution

    @classmethod
    def invocation_kwargs(
        cls,
        kwargs,
        *,
        singleton_slice: SingletonRuntimeSlice,
        semantic_controls,
    ):
        """Full-stack label consumers keep their declared label domain."""
        del singleton_slice
        return {**kwargs, **semantic_controls}


class MatchImageStackLabels(ObjectLabelInputExecutionMode):
    """Labels follow the image: a stack when the image needs one."""

    key = "match_image_stack"

    @classmethod
    def preserves_full_stack(cls, *, image_stack_required: bool) -> bool:
        return image_stack_required

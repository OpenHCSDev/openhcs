from __future__ import annotations

import logging
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

import numpy as np
from arraypipe.axes.declared_axes import DeclaredAxes
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from arraypipe.axes.viewer_component_domain import ViewerComponentValueDomainPayload
from arraypipe.axes.viewer_component_metadata import ViewerComponentMetadataNormalizer
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxis
from polystore.streaming import StreamingSharedMemoryAuthority
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.runtime.fiji.fiji_wire_payloads import FijiWireItem, FijiWireValue


logger = logging.getLogger(__name__)


@dataclass(frozen=True, slots=True)
class _FijiWireItemPlaneExpansion:
    """Expand one Fiji wire item across its declared payload-local plane axis."""

    declared_axes: DeclaredAxes
    item: FijiWireItem

    def expand(self) -> tuple[FijiWireItem, ...]:
        domain = self._plane_component_domain()
        if not domain.entries:
            return (self.item,)
        if len(domain.entries) != 1:
            raise ValueError(
                "Fiji payload-local plane projection requires exactly one "
                "component declaration."
            )
        self._require_plane_axis()
        entry = domain.entries[0]
        if not entry.values:
            raise ValueError(
                "Fiji payload-local plane projection requires at least one "
                f"coordinate for component {entry.component!r}."
            )
        self._require_consistent_scalar_metadata(entry.component, entry.values)

        if ViewerWireField.DATA.value not in self.item.payload:
            if len(entry.values) != 1:
                raise ValueError(
                    "Fiji cannot project a multi-plane component declaration "
                    "without an image payload."
                )
            return (
                self._project_metadata_item(
                    component=entry.component,
                    value=entry.values[0],
                ),
            )

        data = self.item.data
        if data.ndim < 3:
            raise ValueError(
                "Fiji payload-local plane projection requires an image with a "
                f"leading plane axis, got shape {data.shape!r}."
            )
        if data.shape[0] != len(entry.values):
            raise ValueError(
                "Fiji payload-local plane coordinate count does not match the "
                f"leading image axis: {len(entry.values)} != {data.shape[0]}."
            )
        return tuple(
            self._project_plane_item(
                component=entry.component,
                value=value,
                data=data[index],
            )
            for index, value in enumerate(entry.values)
        )

    def _plane_component_domain(self) -> ViewerComponentValueDomainPayload:
        raw_domain = self.item.payload.get(ViewerWireField.PLANE_COMPONENT_VALUES.value)
        if raw_domain is None:
            return ViewerComponentValueDomainPayload.empty()
        if not isinstance(raw_domain, Mapping):
            raise TypeError("Fiji item plane_component_values field must be a mapping.")
        return ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
            raw_domain,
            declared_axes=self.declared_axes,
            context="Fiji image plane component values",
        )

    def _require_plane_axis(self) -> type[RuntimePlaneAxis]:
        raw_axis = self.item.payload.get(ViewerWireField.PLANE_AXIS.value)
        if raw_axis is None:
            raise ValueError(
                "Fiji payload-local plane component declaration requires plane_axis."
            )
        try:
            return RuntimePlaneAxis.named(raw_axis)
        except (TypeError, ValueError) as error:
            raise ValueError(
                f"Unsupported Fiji payload-local plane axis {raw_axis!r}."
            ) from error

    def _require_consistent_scalar_metadata(
        self,
        component: str,
        values: Sequence[ComponentValue],
    ) -> None:
        if component not in self.item.metadata:
            return
        normalized = ViewerComponentMetadataNormalizer(
            self.declared_axes
        ).declared_axes.normalize_value(component, self.item.metadata[component])
        if len(values) != 1 or normalized != values[0]:
            raise ValueError(
                "Fiji item scalar metadata conflicts with its payload-local "
                f"plane component {component!r}."
            )

    def _projected_payload(
        self,
        *,
        component: str,
        value: ComponentValue,
    ) -> dict[str, FijiWireValue]:
        payload = self.item.payload.copy()
        metadata = dict(self.item.metadata)
        metadata[component] = value
        payload[ViewerWireField.METADATA.value] = metadata
        payload.pop(ViewerWireField.PLANE_AXIS.value, None)
        payload.pop(ViewerWireField.PLANE_COMPONENT_VALUES.value, None)
        return payload

    def _project_metadata_item(
        self,
        *,
        component: str,
        value: ComponentValue,
    ) -> FijiWireItem:
        return FijiWireItem(
            self._projected_payload(component=component, value=value)
        )

    def _project_plane_item(
        self,
        *,
        component: str,
        value: ComponentValue,
        data: np.ndarray,
    ) -> FijiWireItem:
        payload = self._projected_payload(component=component, value=value)
        payload[ViewerWireField.DATA.value] = data
        return FijiWireItem(payload)


@dataclass(frozen=True)
class FijiPayloadLocalPlaneExpander:
    """Project one ordered payload-local plane axis into scalar Fiji items."""

    declared_axes: DeclaredAxes

    def expand_items(
        self,
        items: Sequence[FijiWireItem],
    ) -> list[FijiWireItem]:
        return [projected for item in items for projected in self.expand_item(item)]

    def expand_item(self, item: FijiWireItem) -> tuple[FijiWireItem, ...]:
        return _FijiWireItemPlaneExpansion(self.declared_axes, item).expand()


@dataclass(frozen=True)
class FijiSharedMemoryItemCopier:
    """Copy shared-memory Fiji image payloads into local process memory."""

    send_error_ack: Callable[[ImageTransferIdentity | None, str], None]

    def copy(self, items: Sequence[FijiWireItem]) -> list[FijiWireItem]:
        copied_items = []
        for item in items:
            shared_memory_spec = item.shared_memory
            if shared_memory_spec is None:
                copied_items.append(item)
                continue

            try:
                data = StreamingSharedMemoryAuthority.copy_sender_owned_array(
                    name=shared_memory_spec.name,
                    shape=shared_memory_spec.shape,
                    dtype=shared_memory_spec.dtype,
                )
                copied_items.append(item.with_local_data(data))
                logger.debug(
                    "📋 FIJI SERVER: Copied image data from shared memory %s",
                    shared_memory_spec.name,
                )
            except Exception as error:
                logger.error(
                    "📋 FIJI SERVER: Failed to copy from shared memory %s: %s",
                    shared_memory_spec.name,
                    error,
                )
                self.send_error_ack(item.transfer, str(error))
        return copied_items

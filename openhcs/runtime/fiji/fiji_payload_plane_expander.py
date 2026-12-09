from __future__ import annotations

import logging
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

import numpy as np
from polystore.streaming import StreamingSharedMemoryAuthority
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.runtime.fiji.fiji_wire_payloads import FijiWireItem, FijiWireValue
from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.viewer_component_coordinates import ComponentValue
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentValueDomainPayload
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentMetadataNormalizer


logger = logging.getLogger(__name__)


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
        domain = self._plane_component_domain(item)
        if not domain.entries:
            return (item,)
        if len(domain.entries) != 1:
            raise ValueError(
                "Fiji payload-local plane projection requires exactly one "
                "component declaration."
            )
        self._require_plane_axis(item)
        entry = domain.entries[0]
        if not entry.values:
            raise ValueError(
                "Fiji payload-local plane projection requires at least one "
                f"coordinate for component {entry.component!r}."
            )
        self._require_consistent_scalar_metadata(item, entry.component, entry.values)

        if ViewerWireField.DATA.value not in item.payload:
            if len(entry.values) != 1:
                raise ValueError(
                    "Fiji cannot project a multi-plane component declaration "
                    "without an image payload."
                )
            return (
                self._project_metadata_item(
                    item,
                    component=entry.component,
                    value=entry.values[0],
                ),
            )

        data = item.data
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
                item,
                component=entry.component,
                value=value,
                data=data[index],
            )
            for index, value in enumerate(entry.values)
        )

    def _plane_component_domain(
        self, item: FijiWireItem
    ) -> ViewerComponentValueDomainPayload:
        raw_domain = item.payload.get(ViewerWireField.PLANE_COMPONENT_VALUES.value)
        if raw_domain is None:
            return ViewerComponentValueDomainPayload.empty()
        if not isinstance(raw_domain, Mapping):
            raise TypeError("Fiji item plane_component_values field must be a mapping.")
        return ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
            raw_domain,
            declared_axes=self.declared_axes,
            context="Fiji image plane component values",
        )

    @staticmethod
    def _require_plane_axis(item: FijiWireItem) -> type[RuntimePlaneAxis]:
        raw_axis = item.payload.get(ViewerWireField.PLANE_AXIS.value)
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
        item: FijiWireItem,
        component: str,
        values: Sequence[ComponentValue],
    ) -> None:
        if component not in item.metadata:
            return
        normalized = ViewerComponentMetadataNormalizer(self.declared_axes).normalize_value(
            component,
            item.metadata[component],
        )
        if len(values) != 1 or normalized != values[0]:
            raise ValueError(
                "Fiji item scalar metadata conflicts with its payload-local "
                f"plane component {component!r}."
            )

    @staticmethod
    def _projected_payload(
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
    ) -> dict[str, FijiWireValue]:
        payload = item.payload.copy()
        metadata = dict(item.metadata)
        metadata[component] = value
        payload[ViewerWireField.METADATA.value] = metadata
        payload.pop(ViewerWireField.PLANE_AXIS.value, None)
        payload.pop(ViewerWireField.PLANE_COMPONENT_VALUES.value, None)
        return payload

    @classmethod
    def _project_metadata_item(
        cls,
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
    ) -> FijiWireItem:
        return FijiWireItem(
            cls._projected_payload(item, component=component, value=value)
        )

    @classmethod
    def _project_plane_item(
        cls,
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
        data: np.ndarray,
    ) -> FijiWireItem:
        payload = cls._projected_payload(item, component=component, value=value)
        payload[ViewerWireField.DATA.value] = data
        return FijiWireItem(payload)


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

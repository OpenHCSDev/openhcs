from __future__ import annotations

import logging
from collections.abc import Callable, Mapping, Sequence

from arraypipe.axes.declared_axes import DeclaredAxes
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from arraypipe.axes.viewer_component_domain import ViewerComponentValueDomainPayload
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxis
from polystore.streaming import StreamingSharedMemoryAuthority
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.runtime.fiji.fiji_wire_payloads import FijiWireItem, FijiWireValue


logger = logging.getLogger(__name__)


def expand_fiji_payload_items(
    items: Sequence[FijiWireItem],
    *,
    declared_axes: DeclaredAxes,
) -> list[FijiWireItem]:
    """Project one ordered payload-local plane axis into scalar Fiji items."""
    return [
        projected
        for item in items
        for projected in _expand_fiji_payload_item(item, declared_axes=declared_axes)
    ]


def _expand_fiji_payload_item(
    item: FijiWireItem,
    *,
    declared_axes: DeclaredAxes,
) -> tuple[FijiWireItem, ...]:
    raw_domain = item.payload.get(ViewerWireField.PLANE_COMPONENT_VALUES.value)
    if raw_domain is None:
        return (item,)
    if not isinstance(raw_domain, Mapping):
        raise TypeError("Fiji item plane_component_values field must be a mapping.")
    domain = ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
        raw_domain,
        declared_axes=declared_axes,
        context="Fiji image plane component values",
    )
    if not domain.entries:
        return (item,)
    if len(domain.entries) != 1:
        raise ValueError(
            "Fiji payload-local plane projection requires exactly one "
            "component declaration."
        )
    raw_axis = item.payload.get(ViewerWireField.PLANE_AXIS.value)
    if raw_axis is None:
        raise ValueError(
            "Fiji payload-local plane component declaration requires plane_axis."
        )
    try:
        RuntimePlaneAxis.named(raw_axis)
    except (TypeError, ValueError) as error:
        raise ValueError(
            f"Unsupported Fiji payload-local plane axis {raw_axis!r}."
        ) from error
    entry = domain.entries[0]
    if not entry.values:
        raise ValueError(
            "Fiji payload-local plane projection requires at least one "
            f"coordinate for component {entry.component!r}."
        )
    if entry.component in item.metadata:
        normalized = declared_axes.normalize_value(entry.component, item.metadata[entry.component])
        if len(entry.values) != 1 or normalized != entry.values[0]:
            raise ValueError(
                "Fiji item scalar metadata conflicts with its payload-local "
                f"plane component {entry.component!r}."
            )

    if ViewerWireField.DATA.value not in item.payload:
        if len(entry.values) != 1:
            raise ValueError(
                "Fiji cannot project a multi-plane component declaration "
                "without an image payload."
            )
        return (
            FijiWireItem(
                _projected_fiji_payload(item, component=entry.component, value=entry.values[0])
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
    result: list[FijiWireItem] = []
    for index, value in enumerate(entry.values):
        payload = _projected_fiji_payload(item, component=entry.component, value=value)
        payload[ViewerWireField.DATA.value] = data[index]
        result.append(FijiWireItem(payload))
    return tuple(result)


def _projected_fiji_payload(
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


def copy_fiji_shared_memory_items(
    items: Sequence[FijiWireItem],
    send_error_ack: Callable[[ImageTransferIdentity | None, str], None],
) -> list[FijiWireItem]:
    """Copy shared-memory Fiji image payloads into local process memory."""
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
            send_error_ack(item.transfer, str(error))
    return copied_items

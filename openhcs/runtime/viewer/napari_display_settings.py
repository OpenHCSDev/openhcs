"""Napari display settings and variable-size handling strategies."""

from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from dataclasses import dataclass, field, replace
from typing import Annotated, ClassVar

from metaclass_registry import AutoRegisterMeta
from python_introspect import RegisteredClassChoices
from zmqruntime.config import NonBlankString

from openhcs.core.axes.axis_declarations import PartitionAxis
from openhcs.runtime.viewer.viewer_component_coordinates import ViewerComponentCoordinates
from openhcs.runtime.viewer.viewer_display import (
    SeparatingViewerSlot,
    ViewerDisplaySettings,
    ViewerSlot,
    ViewerSlotFamily,
)


logger = logging.getLogger(__name__)


class NapariSlots(ViewerSlotFamily):
    """Napari places each axis on a stacked dims slider or in separate layers."""

    class Layer(SeparatingViewerSlot):
        wire_value = "layer"

    class Stack(ViewerSlot):
        wire_value = "stack"

    default_slot = Stack


class NapariVariableSizeHandling(ABC, metaclass=AutoRegisterMeta):
    """How to handle images with different sizes in the same layer.

    Each way is a subclass; ``name`` is its spelling in forms and on the wire.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[NapariVariableSizeHandling]]] = {}

    name: ClassVar[str | None] = None

    @classmethod
    def routing_context(cls, context):
        """Return the effective route context for one streamed payload."""

        return context

    @classmethod
    @abstractmethod
    def materialize_layer_items(cls, layer_items: list, *, route_key: str) -> list:
        """Return image items that can share one native Napari layer."""


class SeparateLayers(NapariVariableSizeHandling):
    """Give each partition-axis value its own route and keep native shapes."""

    name = "separate_layers"

    @classmethod
    def routing_context(cls, context):
        from polystore.streaming_constants import StreamingDataType


        if context.address.stream_layer_data_type is not StreamingDataType.IMAGE:
            return context
        partition_components = context.layout.names_with_role(PartitionAxis)
        for component in partition_components:
            ViewerComponentCoordinates.required_value(
                context.address.components,
                component,
                context="Napari separate-layer routing",
            )
        layered = context.layout.components_in(NapariSlots.Layer)
        if all(component in layered for component in partition_components):
            return context
        return replace(
            context,
            layout=context.layout.with_modes(
                {
                    **context.layout.component_modes,
                    **{
                        component: NapariSlots.Layer.wire_value
                        for component in partition_components
                    },
                }
            ),
        )

    @classmethod
    def materialize_layer_items(cls, layer_items: list, *, route_key: str) -> list:
        shapes = {item.data.shape for item in layer_items}
        if len(shapes) > 1:
            raise ValueError(
                "Napari separate-layer route "
                f"{route_key!r} still contains mixed image shapes: "
                f"{sorted(shapes)!r}."
            )
        return layer_items


class PadToMaxSize(NapariVariableSizeHandling):
    """Keep one component route and pad its images to a common shape."""

    name = "pad_to_max"

    @classmethod
    def materialize_layer_items(cls, layer_items: list, *, route_key: str) -> list:
        import numpy as np

        shapes = {item.data.shape for item in layer_items}
        if len(shapes) <= 1:
            return layer_items
        logger.info(
            "🔬 NAPARI PROCESS: Images in layer %s have different shapes - "
            "padding to max size",
            route_key,
        )
        max_shape = tuple(
            max(shape[axis] for shape in shapes)
            for axis in range(len(layer_items[0].data.shape))
        )
        for item_index, item in enumerate(layer_items):
            if item.data.shape == max_shape:
                continue
            pad_width = tuple(
                (0, maximum - current)
                for current, maximum in zip(item.data.shape, max_shape, strict=True)
            )
            layer_items[item_index] = replace(
                item,
                data=np.pad(item.data, pad_width, mode="constant", constant_values=0),
            )
            logger.debug(
                "🔬 NAPARI PROCESS: Padded image from %s to %s",
                item.data.shape,
                max_shape,
            )
        return layer_items


@dataclass(frozen=True)
class NapariDisplaySettings(ViewerDisplaySettings):
    slot_family = NapariSlots

    colormap: NonBlankString = field(
        default="gray",
        metadata={
            "description": (
                "Name of a colormap registered in the installed Napari viewer. "
                "Napari validates this extensible registry name when displaying "
                "the layer."
            )
        },
    )
    variable_size_handling: Annotated[
        type[NapariVariableSizeHandling],
        RegisteredClassChoices(NapariVariableSizeHandling),
    ] = field(
        default=PadToMaxSize,
        metadata={
            "description": (
                "How Napari handles streamed images with different spatial "
                "dimensions: preserve each shape in separate layers or pad "
                "smaller images to the largest shape before stacking."
            )
        },
    )

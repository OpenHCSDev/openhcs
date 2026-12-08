from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from typing import ClassVar

import numpy as np

from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    LayerKwargValue,
    NapariLayerHandle,
    NapariViewerLayerCreator,
)


logger = logging.getLogger(__name__)


class NapariLayerKind(ABC):
    """One napari layer type a stream route is displayed as; each is a subclass."""

    name: ClassVar[str]
    """Napari's name for the layer type."""
    holds_items: ClassVar[bool] = False
    """The layer's data is a sequence of items (shapes, points), not an array."""

    @classmethod
    @abstractmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        raise NotImplementedError

    @classmethod
    def create(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        layer_name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        layer = cls._add_layer(viewer, data, name=layer_name, layer_kwargs=layer_kwargs)
        cls.answer_holds_items(layer_name, data)
        return layer

    @classmethod
    def answer_holds_items(cls, layer_name: str, data) -> None:
        """Answer holds_items branch on openhcs.runtime.napari.napari_streaming_handlers.NapariLayerKind."""
        logger.info('🔬 NAPARI PROCESS: Created %s layer %s', cls.name, layer_name)


class NapariImageLayer(NapariLayerKind):
    name = "image"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_image(data, name=name, **dict(layer_kwargs))


class AnswerHoldsItemsNapariLayerKind(NapariLayerKind):
    """Shared answer_holds_items override beneath NapariLayerKind."""

    holds_items = True

    @classmethod
    def answer_holds_items(cls, layer_name: str, data) -> None:
        logger.info('🔬 NAPARI PROCESS: Created %s layer %s with %d %s', cls.name, layer_name, len(data), cls.name)


class NapariShapesLayer(AnswerHoldsItemsNapariLayerKind):
    name = "shapes"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_shapes(data, name=name, **dict(layer_kwargs))


class NapariPointsLayer(AnswerHoldsItemsNapariLayerKind):
    name = "points"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_points(data, name=name, **dict(layer_kwargs))


class NapariLabelsLayer(NapariLayerKind):
    name = "labels"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_labels(data, name=name, **dict(layer_kwargs))


class NapariImageLayerPresentationPolicy(ABC):
    """Formal defaults for streamed Napari image layer presentation."""

    DEFAULT_COLORMAP = "gray"
    DEFAULT_BLEND_MODE = "additive"
    payload_axis_labels: ClassVar[tuple[str, ...]] = ()

    def layer_kwargs(
        self,
        colormap: str,
    ) -> dict[str, LayerKwargValue]:
        return {"blending": self.DEFAULT_BLEND_MODE, **self.color_kwargs(colormap)}

    @abstractmethod
    def color_kwargs(self, colormap: str) -> dict[str, LayerKwargValue]:
        """Supply the native scalar-band or RGB color interpretation."""

    def present_data(self, data: np.ndarray) -> np.ndarray:
        """Retain the original native layout unless a declared band needs moving."""
        return data

    @classmethod
    def for_payload(
        cls,
        image_data: LayerData,
        image_metadata: ImagePayloadMetadata,
    ) -> NapariImageLayerPresentationPolicy:
        """Decode the declared channel layout into Napari's native interpretations."""
        channel_axis = image_metadata.axis_index(ColourAxis, image_data)
        if channel_axis is None:
            return NapariScalarImageLayerPresentationPolicy()
        shape = tuple(int(dimension) for dimension in np.shape(image_data))
        channel_count = shape[channel_axis]
        if channel_count < 1:
            raise ValueError("Napari source channel axis requires at least one value.")
        if channel_count not in (3, 4):
            return NapariSourceChannelImageLayerPresentationPolicy(
                relative_channel_axis=channel_axis - len(shape)
            )
        if channel_axis != len(shape) - 1:
            raise ValueError(
                "Napari RGB payload requires its declared source channel axis "
                f"to be last; got axis {channel_axis} for shape {shape!r}."
            )
        return NapariRGBImageLayerPresentationPolicy()


class NapariScalarImageLayerPresentationPolicy(NapariImageLayerPresentationPolicy):
    """Scalar images explicitly disable Napari's shape-based RGB guessing."""

    def color_kwargs(self, colormap: str) -> dict[str, LayerKwargValue]:
        return {"rgb": False, "colormap": colormap}


@dataclass(frozen=True)
class NapariSourceChannelImageLayerPresentationPolicy(
    NapariScalarImageLayerPresentationPolicy
):
    """Present declared non-RGB bands as dimensionless selectors before native YX."""

    relative_channel_axis: int
    payload_axis_labels: ClassVar[tuple[str, ...]] = ("source_channel",)

    def present_data(self, data: np.ndarray) -> np.ndarray:
        return np.moveaxis(data, self.relative_channel_axis, -3)


class NapariRGBImageLayerPresentationPolicy(NapariImageLayerPresentationPolicy):
    """RGB/RGBA keep their trailing channel carrier outside native dimensions."""

    def color_kwargs(self, colormap: str) -> dict[str, LayerKwargValue]:
        del colormap
        return {"rgb": True}


@dataclass(frozen=True)
class NapariLayerSelectionSnapshot:
    """Selection state before an automatic layer replacement."""

    active_layer: NapariLayerHandle | None
    replacing_active_layer: bool

    def for_snapshot_restore(self, viewer: NapariViewerLayerCreator, replacement_layer: NapariLayerHandle, owner: type[NapariLayerSelection]) -> None:
        """Handle snapshot presence for NapariLayerSelection.restore."""
        if self.active_layer is None:
            return
        if self.replacing_active_layer:
            owner._set_active_layer(viewer, replacement_layer)
            return
        if self.active_layer in viewer.layers:
            owner._set_active_layer(viewer, self.active_layer)


class NapariLayerSelection:
    """Preserve user layer selection across automatic streaming updates."""

    @classmethod
    def capture(
        cls,
        viewer: NapariViewerLayerCreator,
        replaced_layer: NapariLayerHandle | None,
    ) -> NapariLayerSelectionSnapshot:
        active_layer = cls._active_layer(viewer)
        return NapariLayerSelectionSnapshot(
            active_layer=active_layer,
            replacing_active_layer=active_layer is not None
            and active_layer is replaced_layer,
        )

    @classmethod
    def restore(
        cls,
        viewer: NapariViewerLayerCreator,
        snapshot: NapariLayerSelectionSnapshot,
        replacement_layer: NapariLayerHandle,
    ) -> None:
        snapshot.for_snapshot_restore(viewer, replacement_layer, cls)

    @staticmethod
    def _active_layer(
        viewer: NapariViewerLayerCreator,
    ) -> NapariLayerHandle | None:
        return viewer.layers.selection.active

    @staticmethod
    def _set_active_layer(
        viewer: NapariViewerLayerCreator,
        layer: NapariLayerHandle,
    ) -> None:
        viewer.layers.selection.active = layer


class NapariLayerUpdates:
    """Owns create-or-replace mechanics for Napari streaming layers."""

    def create_or_update(
        self,
        *,
        layer_kind: type[NapariLayerKind],
        viewer: NapariViewerLayerCreator,
        layers: dict[str, NapariLayerHandle],
        route_key: str,
        layer_name: str,
        data: LayerData,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        selection = NapariLayerSelection.capture(
            viewer,
            self._existing_layer(viewer=viewer, layers=layers, route_key=route_key),
        )
        new_layer = layer_kind.create(viewer, data, layer_name, layer_kwargs)
        self.mount(
            viewer=viewer,
            layers=layers,
            route_key=route_key,
            layer=new_layer,
            selection=selection,
        )
        return new_layer

    def mount(
        self,
        *,
        viewer: NapariViewerLayerCreator,
        layers: dict[str, NapariLayerHandle],
        route_key: str,
        layer: NapariLayerHandle,
        selection: NapariLayerSelectionSnapshot | None = None,
    ) -> None:
        """Replace a mounted route only with a fully materialized native layer."""
        existing_layer = self._existing_layer(
            viewer=viewer,
            layers=layers,
            route_key=route_key,
        )
        if selection is None:
            selection = NapariLayerSelection.capture(viewer, existing_layer)
        if existing_layer is not None:
            viewer.layers.remove(existing_layer)
            layers.pop(route_key, None)
        layers[route_key] = layer
        if layer not in viewer.layers:
            viewer.add_layer(layer)
        NapariLayerSelection.restore(
            viewer,
            selection,
            layer,
        )

    @staticmethod
    def _existing_layer(
        *,
        viewer: NapariViewerLayerCreator,
        layers: dict[str, NapariLayerHandle],
        route_key: str,
    ) -> NapariLayerHandle | None:
        if route_key not in layers:
            return None
        layer = layers[route_key]
        if layer in viewer.layers:
            return layer
        return None

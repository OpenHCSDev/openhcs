from __future__ import annotations

import logging
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import TypeAlias

from arraypipe.axes.viewer_component_coordinates import ComponentValue
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.axes.viewer_component_ordering import ViewerComponentValueOrdering
from arraypipe.runtime.viewer.viewer_layer_projection import ViewerDimensionValues


from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiImagePayload,
    FijiWireItem,
)


FijiDimensionComponents: TypeAlias = list[str]


FijiDimensionValues: TypeAlias = list[tuple]


FijiCoordinateKey: TypeAlias = tuple[tuple, tuple, tuple]


FijiFixedLabels: TypeAlias = tuple[tuple[str, ComponentValue], ...]


@dataclass(frozen=True)
class FijiDimensionStorage:
    """Stored ImageJ C/Z/T domains for one Fiji window."""

    c: FijiDimensionValues
    z: FijiDimensionValues
    t: FijiDimensionValues


@dataclass(frozen=True)
class FijiDimensionAxis:
    """One ImageJ hyperstack axis backed by one or more OpenHCS components."""

    name: str
    components: FijiDimensionComponents
    values: FijiDimensionValues

    @classmethod
    def collect(
        cls,
        *,
        name: str,
        components: FijiDimensionComponents,
        items: Sequence[FijiWireItem],
    ) -> FijiDimensionAxis:
        if not components:
            return cls(name=name, components=components, values=[()])
        values = {
            ViewerDimensionValues.value_tuple(item.metadata, components)
            for item in items
        }
        return cls(
            name=name,
            components=components,
            values=sorted(values, key=ViewerComponentValueOrdering.tuple_key),
        )

    @classmethod
    def collect_from_images(
        cls,
        *,
        name: str,
        components: FijiDimensionComponents,
        images: Sequence[FijiImagePayload],
    ) -> FijiDimensionAxis:
        if not components:
            return cls(name=name, components=components, values=[()])
        values = {
            ViewerDimensionValues.value_tuple(image.metadata, components)
            for image in images
        }
        return cls(
            name=name,
            components=components,
            values=sorted(values, key=ViewerComponentValueOrdering.tuple_key),
        )

    def with_values(self, values: FijiDimensionValues) -> FijiDimensionAxis:
        return FijiDimensionAxis(
            name=self.name,
            components=self.components,
            values=values,
        )

    def merge_values(self, values: FijiDimensionValues) -> FijiDimensionAxis:
        return self.with_values(
            ViewerDimensionValues.merge(
                self.values,
                values,
            )
        )

    def value_tuple(self, metadata: Mapping[str, ComponentValue]) -> tuple:
        return ViewerDimensionValues.value_tuple(metadata, self.components)

    def index(self, metadata: Mapping[str, ComponentValue]) -> int:
        return ViewerDimensionValues.index(
            metadata,
            self.components,
            self.values,
        )

    def label_for_value(
        self,
        axis_value: Sequence[ComponentValue],
        component_names_metadata: ViewerComponentNameMetadata,
        *,
        fallback_label: str,
    ) -> str:
        labels = component_names_metadata.compact_tuple_labels(
            self.components,
            axis_value,
            context=f"Fiji {self.name!r} axis",
        )
        if labels:
            return " | ".join(labels)
        return fallback_label

    def labels_for_position(
        self,
        one_based_position: int,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> list[str]:
        if not self.components or not self.values:
            return []
        if one_based_position <= 0 or one_based_position > len(self.values):
            return []
        return component_names_metadata.compact_tuple_labels(
            self.components,
            self.values[one_based_position - 1],
            context=f"Fiji {self.name!r} axis",
        )


@dataclass(frozen=True)
class FijiHyperstackCoordinates:
    """Complete ImageJ C/Z/T coordinate domain for one Fiji window."""

    c: FijiDimensionAxis
    z: FijiDimensionAxis
    t: FijiDimensionAxis

    def axes(self) -> tuple[FijiDimensionAxis, FijiDimensionAxis, FijiDimensionAxis]:
        """The hyperstack dimensions in ImageJ's C, Z, T order."""

        return (self.c, self.z, self.t)

    def merge_storage(
        self,
        stored: FijiDimensionStorage,
    ) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=self.c.merge_values(stored.c),
            z=self.z.merge_values(stored.z),
            t=self.t.merge_values(stored.t),
        )

    def storage(self) -> FijiDimensionStorage:
        return FijiDimensionStorage(
            c=self.c.values,
            z=self.z.values,
            t=self.t.values,
        )

    def dimensions(self) -> tuple[int, int, int]:
        return tuple(len(axis.values) for axis in self.axes())

    def requires_hyperstack_conversion(self) -> bool:
        """Whether any C/Z/T axis spans more than one plane."""
        return any(size > 1 for size in self.dimensions())

    def single_channel_title_suffix(
        self,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> str:
        """Return the ``[channel]`` window-title suffix for single-channel stacks."""
        if not component_names_metadata or len(self.c.values) != 1:
            return ""
        if not self.c.components:
            return ""
        channel_name = component_names_metadata.display_name(
            self.c.components[0],
            self.c.values[0][0],
        )
        return f" [{channel_name}]" if channel_name is not None else ""

    def key(self, metadata: Mapping[str, ComponentValue]) -> FijiCoordinateKey:
        return tuple(axis.value_tuple(metadata) for axis in self.axes())

    def imagej_position(
        self,
        metadata: Mapping[str, ComponentValue],
    ) -> tuple[int, int, int]:
        return tuple(axis.index(metadata) + 1 for axis in self.axes())

    def stack_index(self, key: FijiCoordinateKey) -> int:
        """Return the 1-based ImageJ stack position for a C/Z/T key."""
        c_key, z_key, t_key = key
        c_idx = self.c.values.index(c_key)
        z_idx = self.z.values.index(z_key)
        t_idx = self.t.values.index(t_key)
        n_channels, n_slices, _ = self.dimensions()
        return (t_idx * n_slices * n_channels) + (z_idx * n_channels) + c_idx + 1

    def contains_axis_values(self, key: FijiCoordinateKey) -> bool:
        return all(
            axis_key in axis.values
            for axis_key, axis in zip(key, self.axes(), strict=True)
        )

    def label_text_for_position(
        self,
        *,
        imp,
        component_names_metadata: ViewerComponentNameMetadata,
        fixed_labels: FijiFixedLabels,
    ) -> str | None:
        labels = [
            component_names_metadata.compact_label(component, value)
            for component, value in fixed_labels
        ]
        labels.extend(
            self.c.labels_for_position(
                imp.getChannel(),
                component_names_metadata,
            )
        )
        labels.extend(
            self.z.labels_for_position(
                imp.getSlice(),
                component_names_metadata,
            )
        )
        labels.extend(
            self.t.labels_for_position(
                imp.getFrame(),
                component_names_metadata,
            )
        )
        if not labels:
            return None
        return " | ".join(labels)

logger = logging.getLogger(__name__)


FijiDisplayRange: TypeAlias = tuple[float, float]


FijiDisplayRanges: TypeAlias = list[FijiDisplayRange]


@dataclass(frozen=True)
class FijiHyperstackCoordinateComponents:
    """OpenHCS components assigned to ImageJ C/Z/T dimensions."""

    c: FijiDimensionComponents
    z: FijiDimensionComponents
    t: FijiDimensionComponents

    def collect(self, items: Sequence[FijiWireItem]) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=FijiDimensionAxis.collect(
                name="c",
                components=self.c,
                items=items,
            ),
            z=FijiDimensionAxis.collect(
                name="z",
                components=self.z,
                items=items,
            ),
            t=FijiDimensionAxis.collect(
                name="t",
                components=self.t,
                items=items,
            ),
        )

    def collect_images(
        self,
        images: Sequence[FijiImagePayload],
    ) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=FijiDimensionAxis.collect_from_images(
                name="c",
                components=self.c,
                images=images,
            ),
            z=FijiDimensionAxis.collect_from_images(
                name="z",
                components=self.z,
                images=images,
            ),
            t=FijiDimensionAxis.collect_from_images(
                name="t",
                components=self.t,
                images=images,
            ),
        )

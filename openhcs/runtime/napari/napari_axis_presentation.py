from __future__ import annotations

from collections.abc import Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import TypeAlias

import numpy as np
from arraypipe.axes.axis_declarations import StackAxis
from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_coordinates import ViewerComponentCoordinates
from arraypipe.axes.viewer_component_system import ViewerComponentLayout
from arraypipe.runtime.viewer.viewer_layer_projection import ViewerLayerAxisProjection
from arraypipe.dataset_sources.common_runtime_value import CommonRuntimeValue
from napari.utils.transforms import Affine

from openhcs.runtime.napari.napari_aggregate_axis_bindings import NapariAggregateAxisBindingSet
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerKwargValue,
    NapariStreamLayerItem,
)
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)

DimensionLabelMap: TypeAlias = dict[str, list[str]]


@dataclass(slots=True)
class NapariDimensionLayerState:
    """Semantic dimension-label state for one streamed Napari layer."""

    labels: DimensionLabelMap
    scalar_labels: tuple[str, ...] = ()
    presentation: NapariAxisPresentation | None = None
    display_config: NapariDisplaySettings = field(default_factory=NapariDisplaySettings)

    @classmethod
    def empty(cls) -> NapariDimensionLayerState:
        return cls(labels={})

    def collect_display_layout(
        self, layouts: list[ViewerComponentLayout]
    ) -> None:
        """Append the mounted presentation's participating layout when present."""
        if self.presentation is not None:
            layouts.append(self.presentation.layout)


    def require_display_order(
        self,
        display_axes: tuple[str, str],
        current_order: tuple[int, ...],
    ) -> tuple[int, ...]:
        """Compute viewer dims order for orthogonal review, failing loud if unmounted."""
        if self.presentation is None:
            raise ValueError(
                "Orthogonal review requires a mounted semantic route presentation."
            )
        return self.presentation.display_order(display_axes, current_order)

    @property
    def stack_axes(self) -> tuple[str, ...]:
        if self.presentation is None:
            return ()
        return self.presentation.projection.projected_axis_components

    @property
    def axis_labels(self) -> tuple[str, ...]:
        if self.presentation is None:
            return ()
        return self.presentation.axis_labels

    @property
    def axis_offsets(self) -> tuple[int, ...]:
        if self.presentation is None:
            return ()
        return self.presentation.projection.axis_offsets

    def label_parts_for_current_step(
        self,
        current_step: tuple[int, ...],
        viewer_axis_origins: tuple[int, ...] = (),
    ) -> tuple[str, ...] | None:
        """Return overlay labels for the current viewer position, or None if out of domain."""
        if self.presentation is None:
            return None

        label_parts = tuple(
            label
            for label in self.scalar_labels
            if label and str(label).lower() != "none"
        )
        stack_label_parts = []
        for axis_index, component in enumerate(self.stack_axes):
            viewer_axis_index = self.presentation.viewer_axis_index(axis_index)
            if viewer_axis_index >= len(current_step) or component not in self.labels:
                return None
            labels = self.labels[component]
            label_index = self.presentation.label_index(
                current_step[viewer_axis_index],
                axis_index,
                viewer_axis_origin=(
                    viewer_axis_origins[viewer_axis_index]
                    if viewer_axis_index < len(viewer_axis_origins)
                    else 0
                ),
            )
            if label_index < 0 or label_index >= len(labels):
                return None
            label = labels[label_index]
            if label and str(label).lower() != "none":
                stack_label_parts.append(label)
        return (*label_parts, *stack_label_parts)

    def describes_current_step(
        self,
        current_step: tuple[int, ...],
        viewer_axis_origins: tuple[int, ...] = (),
    ) -> bool:
        """Return whether this route has labels for the current viewer position."""
        return (
            self.label_parts_for_current_step(
                current_step,
                viewer_axis_origins,
            )
            is not None
        )

    @property
    def axis_projection(self) -> ViewerLayerAxisProjection | None:
        """Return the active layer axis projection when a presentation is bound."""
        return None if self.presentation is None else self.presentation.projection

    @property
    def aggregate_axis_bindings(self) -> NapariAggregateAxisBindingSet:
        """Return aggregate axis bindings when a presentation is bound."""
        return (
            NapariAggregateAxisBindingSet()
            if self.presentation is None
            else self.presentation.aggregate_axis_bindings
        )

    def for_dimension_state_semantic_axis_indices_match(self, semantic_axis_indices: Mapping[str, int], axis_indices: tuple[int, ...]) -> bool:
        """Handle dimension_state presence for NapariViewerPayloadProjection.semantic_axis_indices_match."""
        if self.presentation is None:
            if semantic_axis_indices:
                raise ValueError('Napari payload axis_indices require a route with semantic axis presentation.')
            return True
        return self.presentation.route_local_component_indices_match(axis_indices, semantic_axis_indices, context='Napari payload axis_indices')

    def for_state_axis_origins_for(self, axis_index):
        """Handle state presence for NapariLayerRouteStateStore.axis_origins_for."""
        if self.presentation is not None:
            yield self.presentation.axis_offset(axis_index)

    def for_state_refresh(self, route, owner) -> None:
        """Handle state presence for OpenHCSOrthogonalWidget.refresh."""
        if self.presentation is not None:
            owner.routes.addItem(owner.server.layer_route_state.layer_titles[route], route)

    def for_state_shared_component_values(self):
        """Handle state presence for NapariLayerRouteStateStore.shared_component_values."""
        if self.presentation is not None:
            yield self.presentation.component_values()


@dataclass(frozen=True)
class NapariAxisPresentation(ViewerComponentAxisSemantics):
    """Layer-local axis semantics projected into the viewer coordinate space."""

    route_key: str
    projection: ViewerLayerAxisProjection
    payload_axis_labels: tuple[str, ...] = ()
    aggregate_axis_bindings: NapariAggregateAxisBindingSet = field(
        default_factory=NapariAggregateAxisBindingSet
    )

    def __post_init__(self) -> None:
        if len(set(self.display_axis_components)) != len(self.display_axis_components):
            raise ValueError(
                "Napari display-axis components must be unique; got "
                f"{self.display_axis_components!r}."
            )
        projected_indices = self.projected_display_axis_indices
        if projected_indices != tuple(sorted(projected_indices)):
            raise ValueError(
                "Napari route axes must preserve the declaration-owned display-axis "
                f"order; got route {self.projection.projected_axis_components!r} "
                f"within {self.display_axis_components!r}."
            )

    @property
    def display_axis_components(self) -> tuple[str, ...]:
        """Return the declaration-owned shared stack slots for this presentation."""

        return self.layout.components_in(NapariSlots.Stack)

    @property
    def projected_display_axis_indices(self) -> tuple[int, ...]:
        """Return the display slot owned by each route-local projected axis."""

        missing = tuple(
            component
            for component in self.projection.projected_axis_components
            if component not in self.display_axis_components
        )
        if missing:
            raise ValueError(
                "Napari projected axes are absent from the declared display axes: "
                f"{missing!r}."
            )
        return tuple(
            self.display_axis_components.index(component)
            for component in self.projection.projected_axis_components
        )

    @property
    def route_local_component_axes(self) -> tuple[str, ...]:
        """Return component axes addressable in this route's local domain.

        Multi-valued components remain projected axes. Components collapsed out
        of the native payload shape still own one real route-local coordinate at
        index zero; they are not display padding and remain valid selectors.
        """

        available = {
            *self.projection.projected_axis_components,
            *self.projection.scalar_component_values,
        }
        return tuple(
            component
            for component in self.display_axis_components
            if component in available
        )

    def route_local_component_indices(
        self,
        projected_indices: Sequence[int],
        *,
        context: str,
    ) -> dict[str, int]:
        """Derive every component index from one projected payload coordinate."""

        projected = tuple(projected_indices)
        projected_axes = self.projection.projected_axis_components
        if len(projected) != len(projected_axes):
            raise ValueError(
                f"{context} projected coordinate rank {len(projected)} does not "
                f"match route axes {projected_axes!r}."
            )
        indices = dict(zip(projected_axes, projected, strict=True))
        indices.update(
            {component: 0 for component in self.projection.scalar_component_values}
        )
        return {
            component: indices[component]
            for component in self.route_local_component_axes
        }

    def route_local_component_indices_match(
        self,
        projected_indices: Sequence[int],
        requested_indices: Mapping[str, int],
        *,
        context: str,
    ) -> bool:
        """Match projected and collapsed coordinates through one route authority."""

        available_axes = self.route_local_component_axes
        unknown_axes = tuple(
            axis_name
            for axis_name in requested_indices
            if axis_name not in available_axes
        )
        if unknown_axes:
            raise ValueError(
                f"{context} contains unknown component axes {unknown_axes!r}; "
                f"available route-local component axes are {available_axes!r}."
            )

        local_indices = self.route_local_component_indices(
            projected_indices,
            context=context,
        )
        for axis_name, requested_index in requested_indices.items():
            if axis_name in self.projection.component_values:
                extent = len(self.projection.component_values[axis_name])
            else:
                extent = len(self.projection.scalar_component_values[axis_name])
            if requested_index >= extent:
                raise ValueError(
                    f"{context} index {requested_index} for axis {axis_name!r} is "
                    f"outside the route-local extent {extent}."
                )
            if local_indices[axis_name] != requested_index:
                return False
        return True

    @property
    def axis_labels(self) -> tuple[str, ...]:
        return tuple(
            [
                *self.display_axis_components,
                *self.payload_axis_labels,
                "y",
                "x",
            ]
        )

    def viewer_axis_index(self, projected_axis_index: int) -> int:
        """Return the shared-viewer slot for one route-local axis index."""

        try:
            return self.projected_display_axis_indices[projected_axis_index]
        except IndexError as error:
            raise IndexError(
                "Napari projected axis index is outside the route projection: "
                f"{projected_axis_index}."
            ) from error

    @property
    def spatial_axis_labels(self) -> tuple[str, ...]:
        """Spatial review axes, excluding acquisition selectors and payload bands."""
        return tuple(
            axis
            for axis in (
                *self.layout.names_with_role(StackAxis),
                "y",
                "x",
            )

            if axis in self.axis_labels
        )

    def viewer_dimension_indices(self, viewer_ndim: int) -> tuple[int, ...]:
        """Map aligned layer dimensions into Napari's right-aligned viewer space."""
        offset = viewer_ndim - len(self.axis_labels)
        if offset < 0:
            raise ValueError("Route dimension rank exceeds native viewer rank.")
        return tuple(range(offset, viewer_ndim))

    @contextmanager
    def preserve_native_axes(
        self, dims, replacement: NapariAxisPresentation,
        items: Sequence[NapariStreamLayerItem],
    ):
        """Carry source positions/order through semantic slot or domain changes.

        This is a transient presentation snapshot, not a second component domain.
        Values come from native Dims and names from the original presentations.
        Restore before selectable handlers check geometry on the current slice.
        """
        dimensions = self.viewer_dimension_indices(dims.ndim)
        names = dict(zip(dimensions, self.axis_labels, strict=True))
        points = {name: dims.point[axis] for axis, name in names.items()}
        ranges = {name: dims.range[axis] for axis, name in names.items()}
        order = tuple(names[axis] for axis in dims.order if axis in names)
        original_transform = Affine(**self.spatial_layer_kwargs(items, self.payload_axis_labels))
        local_points = original_transform.inverse(tuple(points[name] for name in self.axis_labels))
        yield
        target_dimensions = replacement.viewer_dimension_indices(dims.ndim)
        target_axes = dict(zip(replacement.axis_labels, target_dimensions, strict=True))
        point = list(dims.point)
        native_ranges = list(dims.range)
        for name, value in points.items():
            point[target_axes[name]] = value
            native_ranges[target_axes[name]] = ranges[name]
        transform = Affine(**replacement.spatial_layer_kwargs(items, replacement.payload_axis_labels))
        original_values = self.projection.component_values | self.projection.scalar_component_values
        replacement_values = (
            replacement.projection.component_values | replacement.projection.scalar_component_values
        )
        for name, values in original_values.items():
            if name not in points or name not in replacement_values:
                continue
            original_axis = self.axis_labels.index(name)
            local_point = local_points[original_axis]
            source_index = round(local_point)
            # An out-of-route frame or a retired source has no surviving identity
            # to retain. Native mounted-layer bounds still own its clipping.
            if not 0 <= source_index < len(values):
                continue
            source_value = values[source_index]
            if source_value not in replacement_values[name]:
                continue
            index = ViewerComponentCoordinates.value_index(
                value=source_value, component_values=replacement_values,
                component=name, context="rematerialized native source frame",
            )
            axis = replacement.axis_labels.index(name)
            scale = transform.scale[axis]
            translate = transform.translate[axis]
            # Preserve within-plane world position too; source geometry is not
            # rounded when a component changes its shared-domain ordinal.
            point[target_axes[name]] = transform.set_slice((axis,))(
                (index + local_point - source_index,)
            )[0]
            native_ranges[target_axes[name]] = (
                translate, translate + (len(replacement_values[name]) - 1) * scale, scale,
            )
        for name in replacement.display_axis_components:
            if name in points:
                continue
            routed_values = replacement.projection.routed_component_values[name]
            if len(routed_values) != 1:
                raise ValueError(
                    f"New native slot {name!r} requires an unambiguous original route value."
                )
            axis = replacement.axis_labels.index(name)
            # This newly inserted singleton's source-local index is zero.
            # The original transform already contains its shared-domain offset.
            point[target_axes[name]] = transform.translate[axis]
            native_ranges[target_axes[name]] = (
                point[target_axes[name]], point[target_axes[name]], transform.scale[axis],
            )
        # Dims clips points to its ranges. Remap the detached snapshot's bounds
        # first; the live viewer's bounds remain owned by its mounted layers.
        dims.range = tuple(native_ranges)
        dims.point = tuple(point)
        retained_order = tuple(target_axes[name] for name in order)
        dims.order = tuple(
            axis for axis in dims.order if axis not in retained_order
        ) + retained_order

    def display_order(
        self, display_axes: tuple[str, str], current_order: tuple[int, ...]
    ) -> tuple[int, ...]:
        """Admit a semantic spatial pair and retain all other native axis ordering."""
        if any(axis not in self.spatial_axis_labels for axis in display_axes):
            raise ValueError(
                f"Route {self.route_key!r} display_axes must select spatial axes "
                f"from {self.spatial_axis_labels!r}, got {display_axes!r}."
            )
        dimensions = self.viewer_dimension_indices(len(current_order))
        pair = tuple(dimensions[self.axis_labels.index(axis)] for axis in display_axes)
        return tuple(axis for axis in current_order if axis not in pair) + pair

    def axis_offset(self, display_axis_index: int) -> int:
        """Return a route offset in shared display-axis coordinates."""

        try:
            projected_axis_index = self.projected_display_axis_indices.index(
                display_axis_index
            )
        except ValueError:
            return 0
        return self.projection.axis_offset(projected_axis_index)

    def align_array(self, data: np.ndarray) -> np.ndarray:
        """Insert singleton slots for semantic display axes absent from this route."""

        projected_rank = len(self.projection.projected_axis_components)
        if data.ndim < projected_rank:
            raise ValueError(
                "Napari layer data rank is smaller than its projected component rank: "
                f"shape={data.shape!r}, axes="
                f"{self.projection.projected_axis_components!r}."
            )
        aligned_stack_shape = [1] * len(self.display_axis_components)
        for projected_index, display_index in enumerate(
            self.projected_display_axis_indices
        ):
            aligned_stack_shape[display_index] = data.shape[projected_index]
        return data.reshape((*aligned_stack_shape, *data.shape[projected_rank:]))

    def aligned_component_shape(self) -> tuple[int, ...]:
        """Return the native layer extents owned by semantic display axes."""

        shape = [1] * len(self.display_axis_components)
        for projected_index, display_index in enumerate(
            self.projected_display_axis_indices
        ):
            component = self.projection.projected_axis_components[projected_index]
            shape[display_index] = len(self.projection.component_values[component])
        return tuple(shape)

    def align_coordinates(self, coordinates: np.ndarray) -> np.ndarray:
        """Insert zero-valued columns for absent semantic display axes."""

        projected_rank = len(self.projection.projected_axis_components)
        if coordinates.ndim != 2 or coordinates.shape[1] < projected_rank:
            raise ValueError(
                "Napari coordinates must be a 2-D array containing every projected "
                f"axis column; got shape {coordinates.shape!r}."
            )
        payload_coordinates = coordinates[:, projected_rank:]
        aligned_stack_coordinates = np.zeros(
            (len(coordinates), len(self.display_axis_components)),
            dtype=coordinates.dtype,
        )
        for projected_index, display_index in enumerate(
            self.projected_display_axis_indices
        ):
            aligned_stack_coordinates[:, display_index] = coordinates[
                :, projected_index
            ]
        return np.concatenate(
            (aligned_stack_coordinates, payload_coordinates),
            axis=1,
        )

    def translate(
        self,
        payload_axis_labels: tuple[str, ...] = (),
        *,
        scale: Sequence[float],
    ) -> tuple[float, ...]:
        """Place route offsets in the same native world units as layer scale."""

        offsets = (
            *(
                float(self.axis_offset(index))
                for index in range(len(self.display_axis_components))
            ),
            *(0.0 for _ in payload_axis_labels),
            0.0,
            0.0,
        )
        return tuple(
            offset * spacing for offset, spacing in zip(offsets, scale, strict=True)
        )

    def _spatial_coordinate_kwargs(
        self,
        items: Sequence[NapariStreamLayerItem],
        payload_axis_labels: tuple[str, ...] = (),
    ) -> dict[str, tuple[float, ...] | tuple[str, ...]]:
        spacing = CommonRuntimeValue.from_values(
            item.image_metadata.source_voxel_spacing for item in items
        ).single
        if spacing is None:
            raise ValueError(
                "A native viewer route requires consistent source voxel spacing."
            )
        return spacing.layer_coordinate_kwargs(
            (*self.display_axis_components, *payload_axis_labels, "y", "x")
        )

    def spatial_translate(
        self,
        items: Sequence[NapariStreamLayerItem],
        payload_axis_labels: tuple[str, ...] = (),
    ) -> tuple[float, ...]:
        """Compute the calibrated world-space translation for this route."""
        coordinate_kwargs = self._spatial_coordinate_kwargs(items, payload_axis_labels)
        return self.translate(
            payload_axis_labels,
            scale=tuple(float(value) for value in coordinate_kwargs["scale"]),
        )

    def spatial_layer_kwargs(
        self,
        items: Sequence[NapariStreamLayerItem],
        payload_axis_labels: tuple[str, ...] = (),
    ) -> dict[str, LayerKwargValue]:
        """Project declared spatial calibration onto every aligned layer kind.

        Only a real three-axis source declaration calibrates projected Z.
        Acquisition selectors and internal payload bands remain dimensionless.
        """
        coordinate_kwargs = self._spatial_coordinate_kwargs(items, payload_axis_labels)
        return {
            **coordinate_kwargs,
            "translate": self.translate(
                payload_axis_labels,
                scale=tuple(float(value) for value in coordinate_kwargs["scale"]),
            ),
        }

    def label_index(
        self,
        viewer_step: int,
        axis_index: int,
        *,
        viewer_axis_origin: int = 0,
    ) -> int:
        """Project one shared-viewer coordinate into this route's local axis."""
        return (
            viewer_step + viewer_axis_origin - self.projection.axis_offset(axis_index)
        )

    def with_layout_projection(
        self,
        *,
        layout: ViewerComponentLayout,
        projection: ViewerLayerAxisProjection,
    ) -> NapariAxisPresentation:
        """Return a copy of this presentation bound to an updated layout and projection."""
        return NapariAxisPresentation(
            self.entries,
            layout,
            self.route_key,
            projection,
            self.payload_axis_labels,
            self.aggregate_axis_bindings,
        )

    def viewer_step(
        self,
        label_index: int,
        display_axis_index: int,
        *,
        viewer_axis_origin: int = 0,
    ) -> int:
        """Project one route-local label index into the shared viewer axis."""
        return label_index + self.axis_offset(display_axis_index) - viewer_axis_origin

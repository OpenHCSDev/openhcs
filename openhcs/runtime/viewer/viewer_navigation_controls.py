from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import ClassVar, Self

from polystore.streaming.identity import (
    StreamProducerIdentity,
    StreamProducerPayloadMapping,
)

from openhcs.core.util.stated_types import require_stream_producer_identity


@dataclass(frozen=True, kw_only=True)
class ViewerNavigationSelectionFields:
    """Shared layer visibility, selection, and feature-row controls."""

    visible: bool | None = None
    selected: bool | None = None
    data_index: int | None = None


@dataclass(frozen=True, kw_only=True)
class ViewerNavigationControlOptions(ViewerNavigationSelectionFields):
    """Formal viewer navigation controls shared by agent and viewer runtimes."""

    DATA_INDEX_SEMANTICS: ClassVar[str] = (
        "Selecting a native feature row by data_index requires the target layer "
        "to remain visible and selected"
    )

    route_key: str
    axis_indices: Mapping[str, int] = field(default_factory=dict)
    display_axes: tuple[str, str] | None = None


    def requested_display_order(
        self,
        dimension_state,
        current_order: tuple[int, ...],
    ) -> tuple[int, ...] | None:
        """Compute requested orthogonal display order, or None when display_axes is unset."""
        if self.display_axes is None:
            return None
        return dimension_state.require_display_order(self.display_axes, current_order)

    def with_validated_data_index_axis_indices(
        self,
        *,
        current_visible: bool,
        current_selected: bool,
        result_axis_indices: Mapping[str, int],
    ) -> ViewerNavigationControlOptions:
        """Validate visibility/selection and merge feature-row axis coordinates."""
        target_visible = current_visible if self.visible is None else self.visible
        target_selected = current_selected if self.selected is None else self.selected
        if not target_visible or not target_selected:
            raise ValueError(
                "Viewer data_index requires the target result layer to be "
                "visible and selected."
            )
        conflicts = {
            axis_name: (result_index, self.axis_indices[axis_name])
            for axis_name, result_index in result_axis_indices.items()
            if axis_name in self.axis_indices
            and self.axis_indices[axis_name] != result_index
        }
        if conflicts:
            raise ValueError(
                "Viewer data_index axis coordinates conflict with explicit "
                f"axis_indices: {conflicts!r}."
            )
        return replace(
            self,
            axis_indices={**result_axis_indices, **self.axis_indices},
        )

    def effective_target_visible(self, current_visible: bool) -> bool:
        """Return resulting visibility for the target layer after applying this request."""
        return current_visible if self.visible is None else self.visible

    def __post_init__(self) -> None:
        if self.display_axes is not None:
            if isinstance(self.display_axes, (str, bytes)):
                raise TypeError("Viewer display_axes must be a pair of axis names.")
            axes = tuple(self.display_axes)
            if len(axes) != 2 or any(
                not isinstance(axis, str) or not axis for axis in axes
            ):
                raise ValueError(
                    "Viewer display_axes requires two nonempty axis names."
                )
            if axes[0] == axes[1]:
                raise ValueError("Viewer display_axes must select distinct axes.")
            object.__setattr__(self, "display_axes", axes)
        if not self.route_key:
            raise ValueError("Viewer navigation route_key must be a non-empty string.")
        if not isinstance(self.axis_indices, Mapping):
            raise TypeError("Viewer navigation axis_indices must be a mapping.")
        for axis_name, index in self.axis_indices.items():
            if not isinstance(axis_name, str) or not axis_name:
                raise ValueError(
                    "Viewer navigation axis_indices keys must be non-empty strings."
                )
            if isinstance(index, bool) or not isinstance(index, int):
                raise TypeError(
                    f"Viewer navigation index for axis {axis_name!r} must be an integer."
                )
            if index < 0:
                raise ValueError(
                    f"Viewer navigation index for axis {axis_name!r} must be nonnegative."
                )
        for field_name, value in (
            ("visible", self.visible),
            ("selected", self.selected),
        ):
            if value is not None and not isinstance(value, bool):
                raise TypeError(f"Viewer navigation {field_name} must be a bool.")
        if self.data_index is not None:
            if isinstance(self.data_index, bool) or not isinstance(
                self.data_index,
                int,
            ):
                raise TypeError("Viewer navigation data_index must be an integer.")
            if self.data_index < 0:
                raise ValueError("Viewer navigation data_index must be nonnegative.")
            if self.visible is False:
                raise ValueError(
                    f"Viewer navigation: {self.DATA_INDEX_SEMANTICS}; it cannot "
                    "target a hidden layer. Omit data_index when hiding the layer."
                )
            if self.selected is False:
                raise ValueError(
                    f"Viewer navigation: {self.DATA_INDEX_SEMANTICS}; it cannot "
                    "target a deselected layer. Omit data_index when deselecting "
                    "the layer."
                )

    @classmethod
    def from_overrides(
        cls,
        *,
        route_key: str,
        axis_indices: Mapping[str, int] | None = None,
        visible: bool | None = None,
        selected: bool | None = None,
        data_index: int | None = None,
        display_axes: tuple[str, str] | None = None,
    ) -> Self:
        return cls(
            route_key=route_key,
            axis_indices=dict(axis_indices or {}),
            visible=visible,
            selected=selected,
            data_index=data_index,
            display_axes=display_axes,
        )

    def apply_visibility(self, layer) -> None:
        """Apply this request's explicit layer visibility when set."""
        if self.visible is not None:
            layer.visible = self.visible

    def for_request_apply_prepared(self, layer, server, refresh_overlay: bool) -> None:
        """Handle request presence for NapariNavigationControlAction.apply_prepared."""
        if self.data_index is not None:
            server.result_selection_controller.select(layer, self.data_index)
        if refresh_overlay:
            server.display_pipeline.dimension_label_overlay.refresh()
        if self.data_index is not None:
            server.raise_result_selection_surface()


@dataclass(frozen=True, kw_only=True)
class ViewerLayerRetirementControlOptions:
    """Explicit routes guarded by their complete observed producer incarnations."""

    expected_producers: Mapping[str, tuple[StreamProducerIdentity, ...]]

    def __post_init__(self) -> None:
        if not self.expected_producers:
            raise ValueError("Layer retirement requires explicit route identities.")
        for route, producers in self.expected_producers.items():
            if not isinstance(route, str) or not route:
                raise ValueError("Retirement route keys must be non-empty strings.")
            if not producers:
                raise ValueError("Retirement requires full typed producer identities.")
            for producer in producers:
                require_stream_producer_identity(
                    producer,
                    "Retirement requires full typed producer identities.",
                    error_type=ValueError,
                )
            if len(frozenset(producers)) != len(producers):
                raise ValueError("Retirement producer identities must be distinct.")

    @classmethod
    def from_overrides(
        cls, *, expected_producers: Mapping[
            str, Sequence[StreamProducerIdentity | StreamProducerPayloadMapping]
        ],
    ) -> Self:
        return cls(expected_producers={
            route: tuple(StreamProducerIdentity.from_payload(value) for value in values)
            for route, values in expected_producers.items()
        })


@dataclass(frozen=True, kw_only=True)
class ViewerLayerIsolationControlOptions:
    """Atomic visibility, selection, and navigation for a viewer layer set."""

    visible_route_keys: tuple[str, ...]
    selected_route_key: str | None = None
    axis_indices: Mapping[str, int] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.visible_route_keys:
            raise ValueError(
                "Viewer layer isolation requires at least one visible route key."
            )
        if any(
            not isinstance(route_key, str) or not route_key
            for route_key in self.visible_route_keys
        ):
            raise ValueError(
                "Viewer layer isolation route keys must be non-empty strings."
            )
        if self.selected_route_key is not None and (
            not isinstance(self.selected_route_key, str) or not self.selected_route_key
        ):
            raise ValueError(
                "Viewer layer isolation selected_route_key must be a non-empty string."
            )
        ViewerNavigationControlOptions.from_overrides(
            route_key=self.selected_route,
            axis_indices=self.axis_indices,
            visible=True,
            selected=True,
        )

    @classmethod
    def from_overrides(
        cls,
        *,
        visible_route_keys: Sequence[str],
        selected_route_key: str | None = None,
        axis_indices: Mapping[str, int] | None = None,
    ) -> Self:
        return cls(
            visible_route_keys=tuple(visible_route_keys),
            selected_route_key=selected_route_key,
            axis_indices=dict(axis_indices or {}),
        )

    @property
    def requested_visible_route_keys(self) -> tuple[str, ...]:
        return tuple(dict.fromkeys(self.visible_route_keys))

    @property
    def selected_route(self) -> str:
        return self.selected_route_key or self.requested_visible_route_keys[-1]

    @property
    def effective_visible_route_keys(self) -> tuple[str, ...]:
        return tuple(
            dict.fromkeys((*self.requested_visible_route_keys, self.selected_route))
        )

    @property
    def visible_routes(self) -> frozenset[str]:
        return frozenset(self.effective_visible_route_keys)

    def navigation_for(self, route_key: str) -> ViewerNavigationControlOptions:
        selected = route_key == self.selected_route
        return ViewerNavigationControlOptions.from_overrides(
            route_key=route_key,
            axis_indices=self.axis_indices if selected else None,
            visible=route_key in self.visible_routes,
            selected=selected,
        )

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Generic

from zmqruntime.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerBatchWireField,
    ViewerWireMapping,
    ViewerWireValue,
)

from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentValueDomainPayload
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentNameMetadata
from openhcs.runtime.viewer.viewer_component_system import (
    ComponentModeMap,
    DisplayConfigT,
    ViewerBatchField,
    ViewerComponentLayout,
    ViewerDisplayConfigInput,
)


@dataclass(frozen=True)
class ViewerBatchPayloadFields:
    """Fail-loud typed access to one viewer batch wire payload."""

    payload: ViewerWireMapping
    context: str

    def required_value(self, field: ViewerBatchField) -> ViewerWireValue:
        if field.value not in self.payload:
            raise ValueError(f"{self.context} missing required field: {field.value!r}")
        return self.payload[field.value]

    def required_mapping(self, field: ViewerBatchField) -> ViewerWireMapping:
        value = self.required_value(field)
        if not isinstance(value, Mapping):
            raise TypeError(f"{self.context} field {field.value!r} must be a mapping.")
        return value

    def optional_mapping(self, field: ViewerBatchField) -> ViewerWireMapping:
        if field.value not in self.payload:
            return {}
        value = self.payload[field.value]
        if not isinstance(value, Mapping):
            raise TypeError(f"{self.context} field {field.value!r} must be a mapping.")
        return value

    def required_sequence(self, field: ViewerBatchField) -> Sequence[ViewerWireValue]:
        value = self.required_value(field)
        if isinstance(value, str) or not isinstance(value, Sequence):
            raise TypeError(f"{self.context} field {field.value!r} must be a sequence.")
        return value

    def required_mapping_items(
        self,
        field: ViewerBatchField,
    ) -> list[ViewerWireMapping]:
        items = []
        for index, item in enumerate(self.required_sequence(field)):
            if not isinstance(item, Mapping):
                raise TypeError(
                    f"{self.context} field {field.value!r} item {index} must be a mapping."
                )
            items.append(item)
        return items

    def required_optional_string(self, field: ViewerBatchField) -> str | None:
        value = self.required_value(field)
        if value is None:
            return None
        if not isinstance(value, str):
            raise TypeError(
                f"{self.context} field {field.value!r} must be a string or None."
            )
        return value

    def message_type(self) -> ViewerBatchMessageType:
        return ViewerBatchMessageType(
            str(self.required_value(ViewerBatchWireField.TYPE))
        )

    def require_batch_message(self) -> None:
        message_type = self.message_type()
        if message_type is not ViewerBatchMessageType.BATCH:
            raise ValueError(
                f"{self.context} must be a batch message, got {message_type.value!r}."
            )

    def require_fields(self, fields: Sequence[ViewerBatchField]) -> None:
        missing = tuple(
            field.value for field in fields if field.value not in self.payload
        )
        if missing:
            raise ValueError(f"{self.context} missing required fields: {missing!r}.")

    def required_component_names_metadata(
        self,
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentNameMetadata:
        return ViewerComponentNameMetadata.from_wire_mapping(
            self.required_mapping(ViewerBatchWireField.COMPONENT_NAMES_METADATA),
            declared_axes=declared_axes,
            context=context,
        )

    def optional_component_names_metadata(
        self,
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentNameMetadata:
        return ViewerComponentNameMetadata.from_wire_mapping(
            self.optional_mapping(ViewerBatchWireField.COMPONENT_NAMES_METADATA),
            declared_axes=declared_axes,
            context=context,
        )

    def component_axis_semantics(
        self,
        display_config: ViewerDisplayConfigInput,
        *,
        context: str,
    ) -> ViewerComponentAxisSemantics:
        layout = display_config.layout()
        return ViewerComponentAxisSemantics(
            entries=ViewerComponentValueDomainPayload.from_wire_mapping(
                self.required_mapping(ViewerBatchWireField.COMPONENT_VALUE_DOMAIN),
                declared_axes=layout.declared_axes,
                context=context,
            ).entries,
            layout=layout,
        )


@dataclass(frozen=True)
class ViewerComponentAxisSemantics(ViewerComponentValueDomainPayload):
    """Shared component-axis layout plus declared value-domain carrier."""

    layout: ViewerComponentLayout

    def axis_projection_semantics(self) -> ViewerComponentAxisSemantics:
        """Derive the route-addressable axes from its declared value domain."""
        return self.for_display_layout(self.layout)

    def for_display_layout(
        self,
        layout: ViewerComponentLayout,
    ) -> ViewerComponentAxisSemantics:
        """Project this route's declared domain into shared display slots."""
        declared_components = self.component_values()
        component_order = tuple(
            component for component in layout.component_order
            if component in declared_components
        )
        return ViewerComponentAxisSemantics(
            entries=self.entries,
            layout=layout.with_order(component_order),
        )

    @property
    def component_order(self) -> tuple[str, ...]:
        return self.layout.component_order

    @property
    def component_modes(self) -> ComponentModeMap:
        return self.layout.component_modes


class ViewerComponentAxisSemanticsFactory:
    """Build component-axis semantics from a display config and its values."""

    @staticmethod
    def from_display_config(
        display_config: ViewerDisplayConfigInput,
        value_domain: ViewerComponentValueDomainPayload,
    ) -> ViewerComponentAxisSemantics:
        return ViewerComponentAxisSemantics(
            entries=value_domain.entries,
            layout=display_config.layout(),
        )

    @staticmethod
    def empty() -> ViewerComponentAxisSemantics:
        return ViewerComponentAxisSemantics(entries=(), layout=ViewerComponentLayout.empty())


@dataclass(frozen=True, kw_only=True)
class ViewerDisplayBatchContext(
    ViewerComponentAxisSemantics,
    ViewerComponentNameMetadata,
    Generic[DisplayConfigT],
):
    """Shared viewer batch context for display config and component domains."""

    viewer_display_config: DisplayConfigT

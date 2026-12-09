from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import TypeAlias

from zmqruntime.viewer_protocol import ViewerWireMapping

ComponentValue: TypeAlias = str | int | float | bool | tuple | None


ComponentWireValue: TypeAlias = ComponentValue | Sequence[ComponentValue]


ComponentMap: TypeAlias = dict[str, ComponentValue]


ComponentAxisValues: TypeAlias = Mapping[str, Sequence[ComponentValue]]


class ViewerComponentValueParser:
    """Parse JSON/wire component values into OpenHCS component values."""

    @staticmethod
    def parse(value: ComponentWireValue, *, context: str) -> ComponentValue:
        if isinstance(value, (str, int, float, bool)) or value is None:
            return value
        if isinstance(value, tuple):
            return value
        if isinstance(value, Sequence):
            return tuple(value)
        raise TypeError(
            f"{context} component value must be scalar or tuple-like, "
            f"got {type(value).__name__}"
        )


class ViewerComponentMetadataPayload:
    """Parse component metadata mappings into viewer component values."""

    @classmethod
    def component_map(
        cls,
        payload: ViewerWireMapping,
        *,
        context: str,
    ) -> ComponentMap:
        return {
            str(component): ViewerComponentValueParser.parse(value, context=context)
            for component, value in payload.items()
        }


class ViewerComponentCoordinates:
    """Fail-loud component coordinate lookup shared by viewer backends."""

    @staticmethod
    def required_value(
        components: Mapping[str, ComponentValue],
        component: str,
        *,
        context: str,
    ) -> ComponentValue:
        if component not in components:
            raise ValueError(f"{context} missing stack component {component!r}.")
        return components[component]

    @staticmethod
    def required_axis_values(
        component_values: ComponentAxisValues,
        component: str,
        *,
        context: str,
    ) -> Sequence[ComponentValue]:
        if component not in component_values:
            raise ValueError(f"{context} missing axis domain for {component!r}.")
        values = component_values[component]
        if not values:
            raise ValueError(f"{context} axis domain for {component!r} is empty.")
        return values

    @classmethod
    def index(
        cls,
        *,
        components: Mapping[str, ComponentValue],
        component_values: ComponentAxisValues,
        component: str,
        context: str,
    ) -> int:
        value = cls.required_value(
            components,
            component,
            context=context,
        )
        return cls.value_index(
            value=value,
            component_values=component_values,
            component=component,
            context=context,
        )

    @classmethod
    def value_index(
        cls,
        *,
        value: ComponentValue,
        component_values: ComponentAxisValues,
        component: str,
        context: str,
    ) -> int:
        """Return the positional index for one semantic component value."""
        values = cls.required_axis_values(
            component_values,
            component,
            context=context,
        )
        try:
            return list(values).index(value)
        except ValueError as error:
            raise ValueError(
                f"{context} component {component!r} value {value!r} is outside "
                f"axis domain {list(values)!r}."
            ) from error

    @classmethod
    def value_tuple(
        cls,
        components: Mapping[str, ComponentValue],
        axis_components: Sequence[str],
        *,
        context: str,
    ) -> tuple[ComponentValue, ...]:
        return tuple(
            cls.required_value(
                components,
                component,
                context=context,
            )
            for component in axis_components
        )

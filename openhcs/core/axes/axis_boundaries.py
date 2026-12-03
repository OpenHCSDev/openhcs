"""Form choice sets and JSON decoding for fields that hold axes.

Kept out of :mod:`openhcs.core.axes.axis_declarations` so declaring and
activating an axis family stays free of form choice metadata. JSON spells a
declaration by its boundary name (registered in ``axis_declarations``) and
decodes it through the active family here.
"""

from __future__ import annotations

from metaclass_registry import AutoRegisterMeta
from python_introspect import AnnotationChoices, registered_class_from_key

from openhcs.core.axes.axis_declarations import (
    AxisDeclarationMeta,
    AxisFamily,
    GroupingDeclaration,
)


class _AxisDeclarationChoices(AnnotationChoices):
    def label(self, choice: object) -> str:
        return choice.name  # type: ignore[attr-defined]

    def __eq__(self, other: object) -> bool:
        return type(self) is type(other)

    def __hash__(self) -> int:
        return hash(type(self))

    def __repr__(self) -> str:
        return f"{type(self).__name__}()"


class AxisChoices(_AxisDeclarationChoices):
    """A field holding any axis of the active family."""

    def choices(self) -> tuple[object, ...]:
        return AxisFamily.active().axes


class VariableAxisChoices(_AxisDeclarationChoices):
    """A field holding variable axes of the active family."""

    def choices(self) -> tuple[object, ...]:
        return AxisFamily.active().variable_axes()


class GroupingChoices(_AxisDeclarationChoices):
    """A field holding a grouping declaration of the active family."""

    def choices(self) -> tuple[object, ...]:
        return AxisFamily.active().grouping_choices()


@registered_class_from_key.register(AxisDeclarationMeta)
def _declaration_from_boundary_name(family: AxisDeclarationMeta, key: object) -> type:
    """Decode a grouping declaration through the active family."""

    if issubclass(family, GroupingDeclaration):
        return AxisFamily.active().grouping_named(str(key))
    return registered_class_from_key.dispatch(AutoRegisterMeta)(family, key)


__all__ = ["AxisChoices", "GroupingChoices", "VariableAxisChoices"]

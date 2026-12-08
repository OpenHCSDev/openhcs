"""What a viewer is told about a stream's axes, and where each viewer puts them.

A stream's display config carries its own :class:`DeclaredAxis` list. The
viewer validates and lays out the stream from those declarations, never from
the axis family active in its own process, so a viewer shows any domain's
axes. Each viewer owns a :class:`ViewerSlotFamily`: the native slots it can put
an axis into, and which roles default to which slot.
"""

from __future__ import annotations

import logging
from abc import ABC
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, fields
from enum import Enum
from functools import cache
from typing import ClassVar

from python_introspect import (
    AnnotatedDataclassValidationMixin,
    dataclass_from_mapping,
    to_jsonable,
)
from zmqruntime.config import NonBlankString
from zmqruntime.viewer_protocol import ViewerWireMapping, ViewerWirePayload, ViewerWireValue

from openhcs.core.axes.axis_declarations import (
    AxisRole,
    ColourAxis,
    StackAxis,
    TimeAxis,
)
from openhcs.runtime.viewer.declared_axes import DeclaredAxis

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Native slots
# ---------------------------------------------------------------------------


class ViewerSlot(ABC):
    """One native place a viewer can put an axis's values."""

    wire_value: ClassVar[str]
    roles: ClassVar[tuple[type[AxisRole], ...]] = ()
    """Axes with one of these roles default to this slot."""

    @classmethod
    def collect_separating_wire_values(cls, wire_values: set[str]) -> None:
        """Record this slot's wire value if it separates axis values apart."""
        del wire_values


class SeparatingViewerSlot(ViewerSlot):
    """Slot whose axis values each get their own native layer or window."""

    @classmethod
    def collect_separating_wire_values(cls, wire_values: set[str]) -> None:
        wire_values.add(cls.wire_value)


class ViewerSlotFamily(ABC):
    """The slots one viewer offers, declared as nested :class:`ViewerSlot` classes."""

    slots: ClassVar[tuple[type[ViewerSlot], ...]] = ()
    default_slot: ClassVar[type[ViewerSlot]]

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        cls.slots = tuple(
            value
            for key, value in cls.__dict__.items()
            if isinstance(value, type)
            and issubclass(value, ViewerSlot)
            and key == value.__name__
        )

    @classmethod
    def _all_families(cls) -> tuple[type[ViewerSlotFamily], ...]:
        found: list[type[ViewerSlotFamily]] = []
        pending = list(cls.__subclasses__())
        while pending:
            family = pending.pop()
            found.append(family)
            pending.extend(family.__subclasses__())
        return tuple(found)

    @staticmethod
    def separating_wire_values() -> frozenset[str]:
        """Wire values of every slot, in any viewer, that splits values apart."""

        wire_values: set[str] = set()
        for family in ViewerSlotFamily._all_families():
            for slot in family.slots:
                slot.collect_separating_wire_values(wire_values)
        return frozenset(wire_values)

    @classmethod
    def slot_for_roles(cls, roles: Sequence[type[AxisRole]]) -> type[ViewerSlot]:
        """The first slot claiming one of ``roles``, else the default slot."""

        for slot in cls.slots:
            if any(issubclass(role, claimed) for role in roles for claimed in slot.roles):
                return slot
        return cls.default_slot

    @classmethod
    def slot_for(cls, axis: DeclaredAxis) -> type[ViewerSlot]:
        return cls.slot_for_roles(axis.roles)

    @classmethod
    def named(cls, wire_value: object) -> type[ViewerSlot]:
        for slot in cls.slots:
            if slot.wire_value == wire_value:
                return slot
        raise ValueError(
            f"{wire_value!r} is not a {cls.__name__} slot; "
            f"slots are {[slot.wire_value for slot in cls.slots]!r}."
        )

    @classmethod
    @cache
    def choice_enum(cls, name: str, module: str) -> type[Enum]:
        """The form-choice view of this family (members named after the slots' wire values)."""

        choices = Enum(
            name,
            [(slot.wire_value.upper(), slot.wire_value) for slot in cls.slots],
            module=module,
        )
        choices.__doc__ = cls.__doc__.splitlines()[0]
        return choices


class FijiSlots(ViewerSlotFamily):
    """ImageJ hyperstack C, Z and T, or a separate window per value.

    Several axes in one slot combine their values in declared order.
    """

    class Window(SeparatingViewerSlot):
        wire_value = "window"

    class HyperstackChannel(ViewerSlot):
        wire_value = "channel"
        roles = (ColourAxis,)

    class HyperstackSlice(ViewerSlot):
        wire_value = "slice"
        roles = (StackAxis,)

    class HyperstackFrame(ViewerSlot):
        wire_value = "frame"
        roles = (TimeAxis,)

    default_slot = HyperstackFrame


# ---------------------------------------------------------------------------
# Viewer-specific display settings (the non-axis part of a display config)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ViewerDisplaySettings(AnnotatedDataclassValidationMixin):
    """Display settings one viewer reads from a stream's display config.

    Each direct subclass is one viewer's settings: its fields are the wire
    keys, and it names the viewer's slot family.
    """

    slot_family: ClassVar[type[ViewerSlotFamily]]

    @classmethod
    def settings_type(cls) -> type[ViewerDisplaySettings]:
        """The viewer settings class this class is or inherits."""

        return next(
            base for base in cls.__mro__ if ViewerDisplaySettings in base.__bases__
        )

    @classmethod
    def from_display_payload(cls, payload: Mapping[str, ViewerWireValue]):
        settings_type = cls.settings_type()
        names = tuple(declared.name for declared in fields(settings_type))
        missing = tuple(name for name in names if name not in payload)
        if missing:
            raise ValueError(
                f"{settings_type.__name__} display config is missing {missing!r}."
            )
        return dataclass_from_mapping(
            settings_type, {name: payload[name] for name in names}
        )

    def settings_wire_mapping(self) -> ViewerWireMapping:
        return ViewerWirePayload.mapping(
            {
                declared.name: to_jsonable(getattr(self, declared.name))
                for declared in fields(self.settings_type())
            },
            context=f"{type(self).__name__} display settings",
        )


@dataclass(frozen=True)
class FijiDisplaySettings(ViewerDisplaySettings):
    slot_family = FijiSlots

    lut: NonBlankString = field(
        default="Grays",
        metadata={
            "description": (
                "Name of a lookup table available to the installed Fiji/ImageJ "
                "runtime, including plugin-provided LUTs."
            )
        },
    )
    auto_contrast: bool = field(
        default=True,
        metadata={
            "description": (
                "Automatically set Fiji display limits from the streamed image data."
            )
        },
    )

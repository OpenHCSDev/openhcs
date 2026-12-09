"""Fiji/ImageJ hyperstack slot declarations and display settings."""

from __future__ import annotations

from dataclasses import dataclass, field

from arraypipe.axes.axis_declarations import ColourAxis, StackAxis, TimeAxis
from zmqruntime.config import NonBlankString

from openhcs.core.axes.viewer_display import (
    SeparatingViewerSlot,
    ViewerDisplaySettings,
    ViewerSlot,
    ViewerSlotFamily,
)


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

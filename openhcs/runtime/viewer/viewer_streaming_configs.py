"""Concrete Napari and Fiji display and streaming configuration sections.

Listed in ``Microscopy.config_modules``: the kernel config module registers
each :class:`GlobalConfigSection` declared here into ``GlobalPipelineConfig``
and generates its corresponding ``Lazy*`` dataclass on this module.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Annotated, ClassVar, Optional

from arraypipe.axes.axis_declarations import (
    AxisRole,
    ColourAxis,
    PartitionAxis,
    StackAxis,
    TileAxis,
    TimeAxis,
)
from arraypipe.config.config_sections import GlobalConfigSection
from arraypipe.config.streaming_config_base import (
    AxisRoleModeDisplayConfig,
    PartitionTermFieldLabel,
    StreamingConfig,
    inherit_fields_as_none,
    role_slot_field,
)
from arraypipe.config.streaming_config_factory import (
    ViewerProcessLaunchConfig,
)
from objectstate import abbreviation
from zmqruntime.config import PositiveInteger, TcpPort

from openhcs.runtime.viewer.fiji_display_settings import (
    FijiDisplaySettings,
    FijiSlots,
)
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)
from openhcs.runtime.viewer.viewer_families import FijiViewer, NapariViewer


NapariDimensionMode = NapariSlots.choice_enum("NapariDimensionMode", __name__)
"""Form choices for Napari slots (layer or stack), derived from ``NapariSlots``."""


def _napari_slot_field(role: type[AxisRole], noun: str):
    return role_slot_field(
        NapariSlots,
        NapariDimensionMode,
        role,
        f"Whether {noun}-axis values are stacked or use separate layers.",
    )


@dataclass(frozen=True)
class NapariDisplayConfig(
    AxisRoleModeDisplayConfig,
    NapariDisplaySettings,
    GlobalConfigSection,
):
    """Map streamed axes and intensity data onto Napari layers."""

    global_config_options: ClassVar[Mapping[str, object]] = {
        "ui_hidden": True,
        "inherit_as_none": False,
    }

    partition_mode: Annotated[
        NapariDimensionMode,
        PartitionTermFieldLabel("{term} Mode"),
    ] = _napari_slot_field(PartitionAxis, "parallel")
    tile_mode: NapariDimensionMode = _napari_slot_field(TileAxis, "tile")
    colour_mode: NapariDimensionMode = _napari_slot_field(ColourAxis, "colour")
    stack_mode: NapariDimensionMode = _napari_slot_field(StackAxis, "stack")
    time_mode: NapariDimensionMode = _napari_slot_field(TimeAxis, "time")


FijiDimensionMode = FijiSlots.choice_enum("FijiDimensionMode", __name__)
"""Form choices for ImageJ hyperstack slots (C, Z, T or a window), derived from ``FijiSlots``."""


def _fiji_slot_field(role: type[AxisRole], noun: str):
    return role_slot_field(
        FijiSlots,
        FijiDimensionMode,
        role,
        f"ImageJ dimension used for {noun}-axis values, or WINDOW for separate windows.",
    )


@dataclass(frozen=True)
class FijiDisplayConfig(
    AxisRoleModeDisplayConfig,
    FijiDisplaySettings,
    GlobalConfigSection,
):
    """Map streamed axes and intensity data onto Fiji hyperstacks."""

    global_config_options: ClassVar[Mapping[str, object]] = {
        "ui_hidden": True,
        "inherit_as_none": False,
    }

    partition_mode: Annotated[
        FijiDimensionMode,
        PartitionTermFieldLabel("{term} Mode"),
    ] = _fiji_slot_field(PartitionAxis, "parallel")
    tile_mode: FijiDimensionMode = _fiji_slot_field(TileAxis, "tile")
    colour_mode: FijiDimensionMode = _fiji_slot_field(ColourAxis, "colour")
    stack_mode: FijiDimensionMode = _fiji_slot_field(StackAxis, "stack")
    time_mode: FijiDimensionMode = _fiji_slot_field(TimeAxis, "time")


@abbreviation("nap")
@inherit_fields_as_none
@dataclass(frozen=True)
class NapariStreamingConfig(
    StreamingConfig,
    NapariDisplayConfig,
):
    """Per-step Napari transport, scope filter, lifetime, and display policy."""

    global_config_options: ClassVar[Mapping[str, object]] = {
        "preview_label": "NAP",
        "inherit_as_none": False,
    }

    viewer_family = NapariViewer
    port: TcpPort = 5555
    """Napari viewer transport port; choose a free local port when streaming is enabled."""

    font_dpi: Optional[PositiveInteger] = None
    """Font DPI for the detached Napari interface.

    ``None`` preserves the graphical session's declared DPI. Set an explicit
    value when the X11 logical DPI does not match the desired Napari interface
    scale. The value is applied before Qt constructs the viewer and therefore
    requires the managed viewer process to restart.
    """

    def viewer_process_launch_config(self) -> ViewerProcessLaunchConfig:
        """Project Napari's process-global Qt setting onto viewer launch."""

        return ViewerProcessLaunchConfig(
            qt_font_dpi=self.font_dpi,
            listen_host=self.listen_host,
        )


@abbreviation("fiji")
@inherit_fields_as_none
@dataclass(frozen=True)
class FijiStreamingConfig(
    StreamingConfig,
    FijiDisplayConfig,
):
    """Per-step Fiji transport, scope filter, lifetime, and display policy."""

    global_config_options: ClassVar[Mapping[str, object]] = {
        "preview_label": "FIJI",
        "inherit_as_none": False,
    }

    viewer_family = FijiViewer
    port: TcpPort = 5565
    """Fiji viewer transport port; choose a free local port when streaming is enabled."""


def __getattr__(name: str):
    if name.startswith("Lazy"):
        import arraypipe.config.pipeline_config as _pipeline_config
        import arraypipe.config.streaming_config_base  # noqa: F401
        from objectstate.lazy_factory import _inject_all_pending_fields

        _pipeline_config.register_active_domain_config_sections()
        _inject_all_pending_fields()
        if name in globals():
            return globals()[name]
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")

"""Concrete microscopy streaming viewer families and boundary enum."""

from __future__ import annotations

from polystore.constants import Backend

from openhcs.core.config.streaming_config_declarations import ViewerFamily
from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings


class NapariViewer(ViewerFamily):
    wire_value = "napari"
    backend = Backend.NAPARI_STREAM
    display_settings = NapariDisplaySettings


class FijiViewer(ViewerFamily):
    wire_value = "fiji"
    backend = Backend.FIJI_STREAM
    display_settings = FijiDisplaySettings


ViewerType = ViewerFamily.viewer_type_enum(module=__name__)
"""Boundary view of the viewer registry, for wire fields and form choices."""

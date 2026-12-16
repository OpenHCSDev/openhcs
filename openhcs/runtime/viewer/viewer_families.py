"""Concrete microscopy streaming viewer families and boundary enum."""

from __future__ import annotations

from arraypipe.config.streaming_config_declarations import ViewerFamily
from polystore.constants import Backend
from zmqruntime.messages import ImageTransferIdentity

from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings


class ImageIdMixin:
    """Own the ``image_id`` projection off an optional transfer identity."""

    transfer: ImageTransferIdentity | None

    @property
    def image_id(self) -> str | None:
        return None if self.transfer is None else self.transfer.image_id


class NapariViewer(ViewerFamily):
    wire_value = "napari"
    backend = Backend.NAPARI_STREAM
    display_settings = NapariDisplaySettings
    is_default_viewer = True


class FijiViewer(ViewerFamily):
    wire_value = "fiji"
    backend = Backend.FIJI_STREAM
    display_settings = FijiDisplaySettings


ViewerType = ViewerFamily.viewer_type_enum(module=__name__)
"""Boundary view of the viewer registry, for wire fields and form choices."""

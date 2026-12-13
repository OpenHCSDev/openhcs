"""PlateManager provider set specializing DatasetManagerBridgeProviderSet."""

from __future__ import annotations

from arraypipe.authoring.ui_identities import DatasetListWidgetIdentity
from arraypipe.qt.services.ui_bridge_dataset_manager import (
    DatasetManagerBridgeProviderSet,
    DatasetManagerStateSurfaceProvider,
    dataset_manager_state_identity,
)
from arraypipe.qt.services.ui_bridge_live_measurements import (
    LiveMeasurementsStateSurfaceProvider,
    live_measurements_state_identity,
)

from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget


class PlateManagerStateSurfaceProvider(DatasetManagerStateSurfaceProvider):
    """OpenHCS state surface provider with plate-manager identity and metrics."""

    widget_class = PlateManagerWidget
    overview_count_key = "plates"
    overview_count_label = "plates"
    identity = dataset_manager_state_identity(PlateManagerWidget)


class OpenHCSLiveMeasurementsStateSurfaceProvider(
    LiveMeasurementsStateSurfaceProvider
):
    """OpenHCS live measurements surface provider with OpenHCS payload schema."""

    widget_class = PlateManagerWidget
    identity = live_measurements_state_identity(PlateManagerWidget)


class PlateManagerBridgeProviderSet(DatasetManagerBridgeProviderSet):
    """Register all PlateManager surfaces with OpenHCS payload schemas."""

    registry_key = DatasetListWidgetIdentity.require_value()
    __replaces_registered__ = DatasetManagerBridgeProviderSet
    widget_class = PlateManagerWidget
    state_surface_provider_class = PlateManagerStateSurfaceProvider
    live_measurements_provider_class = OpenHCSLiveMeasurementsStateSurfaceProvider
    actions_title = "Plate manager actions"

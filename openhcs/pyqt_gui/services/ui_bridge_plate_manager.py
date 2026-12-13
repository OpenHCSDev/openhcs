"""PlateManager provider set specializing DatasetManagerBridgeProviderSet."""

from __future__ import annotations

from arraypipe.authoring.ui_identities import DatasetListWidgetIdentity
from arraypipe.qt.services.ui_bridge_dataset_manager import (
    DatasetManagerBridgeProviderSet,
    DatasetManagerStateSurfaceProvider,
    dataset_manager_state_identity,
)
from formbridge.bridge.registry import UiBridgeRegistrationContext

from openhcs.pyqt_gui.services.ui_bridge_live_measurements import (
    LiveMeasurementsStateSurfaceProvider,
)
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget


class PlateManagerStateSurfaceProvider(DatasetManagerStateSurfaceProvider):
    """OpenHCS state surface provider with plate-manager identity and metrics."""

    widget_class = PlateManagerWidget
    overview_count_key = "plates"
    overview_count_label = "plates"
    identity = dataset_manager_state_identity(PlateManagerWidget)


class PlateManagerBridgeProviderSet(DatasetManagerBridgeProviderSet):
    """Register all PlateManager surfaces including live measurements."""

    registry_key = DatasetListWidgetIdentity.require_value()
    __replaces_registered__ = DatasetManagerBridgeProviderSet
    widget_class = PlateManagerWidget
    state_surface_provider_class = PlateManagerStateSurfaceProvider
    actions_title = "Plate manager actions"

    def _register_extra_providers(self, context: UiBridgeRegistrationContext) -> None:
        context.registry.register_state_surface_provider(
            LiveMeasurementsStateSurfaceProvider(
                self._manager,
                snapshot_provider=context.snapshot_provider,
            )
        )

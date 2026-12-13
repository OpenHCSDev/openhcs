"""OpenHCS main-window specification builder backed by ArrayPipe workflows."""

from __future__ import annotations

from arraypipe.authoring.ui_identities import (
    DatasetListWidgetIdentity,
    KnowledgeBaseWindowIdentity,
    LogViewerWindowIdentity,
    PipelineEditorWidgetIdentity,
    ZmqServerManagerWindowIdentity,
)
from arraypipe.qt.services.main_window_workflows import MainWindowSpecDefinition
from arraypipe.qt.services.window_config import (
    StartupWindowPresentation,
    WindowSpec,
)
from arraypipe.qt.windows.help_window import HelpWindow
from arraypipe.qt.windows.managed_windows import (
    LogViewerWindowWrapper,
    PipelineEditorWindow,
)

from openhcs.agent.ui_bridge_identities import (
    AboutOpenHCSWindowIdentity,
    ImageBrowserWindowIdentity,
)
from openhcs.pyqt_gui.windows.about_window import AboutOpenHCSWindow
from openhcs.pyqt_gui.windows.managed_windows import (
    ImageBrowserWindow,
    OpenHCSZMQServerManagerWindow,
    PlateManagerWindow,
)


def build_main_window_specs() -> dict[str, WindowSpec]:
    """Build all OpenHCS WindowManager-managed window specifications."""
    definitions = (
        MainWindowSpecDefinition(
            identity=DatasetListWidgetIdentity,
            window_class=PlateManagerWindow,
            initialize_on_startup=True,
        ),
        MainWindowSpecDefinition(
            identity=PipelineEditorWidgetIdentity,
            window_class=PipelineEditorWindow,
        ),
        MainWindowSpecDefinition(
            identity=ImageBrowserWindowIdentity,
            window_class=ImageBrowserWindow,
        ),
        MainWindowSpecDefinition(
            identity=LogViewerWindowIdentity,
            window_class=LogViewerWindowWrapper,
            initialize_on_startup=True,
            startup_presentation=StartupWindowPresentation.HIDE,
        ),
        MainWindowSpecDefinition(
            identity=ZmqServerManagerWindowIdentity,
            window_class=OpenHCSZMQServerManagerWindow,
        ),
        MainWindowSpecDefinition(
            identity=KnowledgeBaseWindowIdentity,
            window_class=HelpWindow,
        ),
        MainWindowSpecDefinition(
            identity=AboutOpenHCSWindowIdentity,
            window_class=AboutOpenHCSWindow,
        ),
    )
    specs = tuple(definition.build() for definition in definitions)
    return {spec.window_id: spec for spec in specs}

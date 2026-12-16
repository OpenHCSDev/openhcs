"""OpenHCS PySide6 Main Window specializing ArrayPipeMainWindow."""

from __future__ import annotations

from collections.abc import Callable
import logging
from pathlib import Path

from arraypipe.authoring.ui_identities import DatasetListWidgetIdentity
from arraypipe.config.pipeline_config import GlobalPipelineConfig
from arraypipe.desktop.restart_session import DesktopRestartError
from arraypipe.desktop.update import DesktopUpdate
from arraypipe.qt.main_window import ArrayPipeMainWindow
from arraypipe.qt.services.main_window_workflows import MainWindowSpecDefinition
from arraypipe.qt.services.ui_bridge_dataset_manager import (
    DatasetManagerBridgeProviderSet,
    DatasetManagerStateSurfaceProvider,
    dataset_manager_state_identity,
)
from arraypipe.qt.services.ui_bridge_live_measurements import (
    LiveMeasurementsStateSurfaceProvider,
    live_measurements_state_identity,
)
from formbridge.bridge.contracts import UiOwnedStateSurfaceDeclaration
from formbridge.bridge.identities import UiLiveOverviewStateSurfaceIdentityDeclaration
from objectstate import get_live_global_config
from pyqt_reactive.services.system_monitor_actions import SystemMonitorExtraAction
from PySide6.QtGui import QAction
from PySide6.QtWidgets import QFileDialog, QMenu, QMessageBox

from openhcs.agent.ui_bridge_identities import (
    AboutOpenHCSWindowIdentity,
    ImageBrowserWindowIdentity,
)
from openhcs.authoring.session.openhcs_session import OpenHCSSession
from openhcs.desktop.update import (
    DesktopRuntimeEnvironment,
    OpenHCSDesktopRestartSession,
    start_openhcs_update,
)
from openhcs.processing.backends.analysis.consolidate_analysis_results import (
    consolidate_analysis_results,
)
from openhcs.processing.backends.analysis.consolidate_plate_summaries import (
    consolidate_multi_plate_summaries,
)
from openhcs.processing.backends.experimental_analysis import ExperimentalAnalysisEngine
from openhcs.pyqt_gui.config import ShortcutConfig, UIConfig
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget
from openhcs.pyqt_gui.windows.about_window import AboutOpenHCSWindow
from openhcs.pyqt_gui.windows.managed_windows import (
    ImageBrowserWindow,
    OpenHCSZMQServerManagerWindow,
    PlateManagerWindow,
)
from openhcs.pyqt_gui.windows.synthetic_plate_generator_window import (
    SyntheticPlateGeneratorWindow,
)

logger = logging.getLogger(__name__)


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


class OpenHCSMainWindow(ArrayPipeMainWindow):
    """Main OpenHCS PySide6 application window backed by ArrayPipeMainWindow."""

    dataset_manager_class = PlateManagerWidget
    dataset_manager_window_class = PlateManagerWindow
    zmq_server_manager_window_class = OpenHCSZMQServerManagerWindow
    about_window_identity = AboutOpenHCSWindowIdentity
    about_window_class = AboutOpenHCSWindow
    ui_config_type = UIConfig
    shortcut_config_type = ShortcutConfig
    session_class = OpenHCSSession

    UI_STATE_SURFACE_DECLARATIONS = (
        UiOwnedStateSurfaceDeclaration(
            identity=UiLiveOverviewStateSurfaceIdentityDeclaration,
            title="UI live overview",
            payload_schema="openhcs.ui.live_overview_state.v1",
        ),
    )

    def _extra_window_spec_definitions(self) -> tuple[MainWindowSpecDefinition, ...]:
        return (
            MainWindowSpecDefinition(
                identity=ImageBrowserWindowIdentity,
                window_class=ImageBrowserWindow,
            ),
        )

    def _extra_system_monitor_actions(self) -> tuple[SystemMonitorExtraAction, ...]:
        return (
            SystemMonitorExtraAction(
                action_id="test_plate",
                label="Test Plate",
                tooltip="Generate synthetic test plate",
                callback=self.show_synthetic_plate_generator,
            ),
        )

    def _populate_view_menu_extras(self, view_menu: QMenu) -> None:
        image_browser_action = QAction("&Image Browser", self)
        image_browser_action.triggered.connect(self.show_image_browser)
        view_menu.addAction(image_browser_action)
        self.shortcut_lifecycle.bind_menu_action(
            lambda config: config.show_image_browser,
            image_browser_action,
        )

        generate_plate_action = QAction("Generate &Synthetic Plate", self)
        generate_plate_action.triggered.connect(self.show_synthetic_plate_generator)
        view_menu.addAction(generate_plate_action)
        self.shortcut_lifecycle.bind_menu_action(
            lambda config: config.show_synthetic_plate_generator,
            generate_plate_action,
        )

    def _populate_tools_menu_extras(self, tools_menu: QMenu) -> None:
        tools_menu.addSeparator()
        analysis_menu = tools_menu.addMenu("&Analysis Consolidation")

        consolidate_action = QAction("&Consolidate Results Directory...", self)
        consolidate_action.triggered.connect(self._on_consolidate_results)
        analysis_menu.addAction(consolidate_action)

        merge_summaries_action = QAction("&Merge MetaXpress Summaries...", self)
        merge_summaries_action.triggered.connect(self._on_merge_metaxpress_summaries)
        analysis_menu.addAction(merge_summaries_action)

        concat_summaries_action = QAction(
            "&Concatenate MetaXpress Summaries (Keep Headers)...",
            self,
        )
        concat_summaries_action.triggered.connect(self._on_concat_metaxpress_summaries)
        analysis_menu.addAction(concat_summaries_action)

        analysis_menu.addSeparator()

        experimental_analysis_action = QAction("Run &Experimental Analysis...", self)
        experimental_analysis_action.triggered.connect(
            self._on_run_experimental_analysis
        )
        analysis_menu.addAction(experimental_analysis_action)

    def show_image_browser(self) -> None:
        """Show image browser window."""
        self.show_window("image_browser")

    def show_synthetic_plate_generator(self) -> None:
        """Show synthetic plate generator window."""
        generator_window = SyntheticPlateGeneratorWindow(
            color_scheme=self.service_adapter.get_current_color_scheme(),
            parent=self,
        )
        generator_window.plate_generated.connect(self._on_synthetic_plate_generated)
        generator_window.exec()

    def _on_synthetic_plate_generated(self, output_dir: str, pipeline_path: str) -> None:
        """Add the generated dataset to the session and load its test pipeline."""
        self.show_dataset_manager()
        self.show_pipeline_editor()
        for scope_id in self.session.add_dataset_roots((output_dir,)):
            self.session.load_pipeline_file(scope_id, pipeline_path)
        logger.info("Added synthetic dataset and loaded its test pipeline: %s", output_dir)

    def _on_consolidate_results(self) -> None:
        """Open file dialog to select results directory and consolidate analysis results."""
        results_dir = QFileDialog.getExistingDirectory(
            self, "Select Results Directory", "", QFileDialog.Option.ShowDirsOnly
        )
        if not results_dir:
            return

        results_path = Path(results_dir)
        csv_files = [
            path
            for path in results_path.glob("*.csv")
            if not any(
                pattern in path.name.lower()
                for pattern in ("metaxpress", "summary", "consolidated", "global")
            )
        ]
        if not csv_files:
            QMessageBox.warning(
                self, "No CSV Files", f"No CSV files found in:\n{results_dir}"
            )
            return

        try:
            global_config = get_live_global_config(GlobalPipelineConfig)
            summary_df = consolidate_analysis_results(
                results_directory=str(results_path),
                analysis_consolidation_config=global_config.analysis_consolidation_config,
                plate_metadata_config=global_config.plate_metadata_config,
            )
            output_file = (
                results_path
                / global_config.analysis_consolidation_config.output_filename
            )
            QMessageBox.information(
                self,
                "Consolidation Complete",
                f"Successfully consolidated {len(csv_files)} CSV files from {len(summary_df)} wells.\n\n"
                f"Output: {output_file.name}",
            )
        except Exception as error:
            logger.error("Failed to consolidate results: %s", error, exc_info=True)
            QMessageBox.critical(
                self,
                "Consolidation Failed",
                f"Failed to consolidate results:\n\n{error}",
            )

    def _run_metaxpress_summary_export(
        self,
        *,
        select_title: str,
        save_title: str,
        default_filename: str,
        success_title: str,
        success_message: Callable[[list[str], str], str],
        failure_title: str,
        failure_action: str,
        export: Callable[[list[str], str], None],
    ) -> None:
        """Select MetaXpress CSV summaries, pick a destination file, and export."""
        file_dialog = QFileDialog(self)
        file_dialog.setFileMode(QFileDialog.FileMode.ExistingFiles)
        file_dialog.setNameFilter("MetaXpress CSV (*.csv)")
        file_dialog.setWindowTitle(select_title)
        if not file_dialog.exec():
            return

        selected_files = file_dialog.selectedFiles()
        if not selected_files:
            return

        output_file, _ = QFileDialog.getSaveFileName(
            self,
            save_title,
            default_filename,
            "CSV Files (*.csv)",
        )
        if not output_file:
            return

        try:
            export(selected_files, output_file)
            QMessageBox.information(
                self,
                success_title,
                success_message(selected_files, output_file),
            )
        except Exception as error:
            logger.error("Failed to %s: %s", failure_action, error, exc_info=True)
            QMessageBox.critical(
                self,
                failure_title,
                f"Failed to {failure_action}:\n\n{error}",
            )

    def _on_merge_metaxpress_summaries(self) -> None:
        """Select multiple MetaXpress summaries and merge them by concatenating rows."""

        def _merge(selected_files: list[str], output_file: str) -> None:
            plate_names = [Path(path).parent.name for path in selected_files]
            consolidate_multi_plate_summaries(
                summary_paths=selected_files,
                output_path=output_file,
                plate_names=plate_names,
            )

        self._run_metaxpress_summary_export(
            select_title="Select MetaXpress Summary Files to Merge (Concat Rows)",
            save_title="Save Merged Summary As",
            default_filename="merged_metaxpress_summary.csv",
            success_title="Merge Complete",
            success_message=lambda files, out: (
                f"Successfully merged {len(files)} summaries into:\n{out}"
            ),
            failure_title="Merge Failed",
            failure_action="merge summaries",
            export=_merge,
        )

    def _on_concat_metaxpress_summaries(self) -> None:
        """Select multiple MetaXpress summaries and concatenate them with all headers."""

        def _concat(selected_files: list[str], output_file: str) -> None:
            with open(output_file, "w") as outfile:
                for index, input_file in enumerate(selected_files):
                    with open(input_file, "r") as infile:
                        outfile.write(infile.read())
                        if index < len(selected_files) - 1:
                            outfile.write("\n")

        self._run_metaxpress_summary_export(
            select_title="Select MetaXpress Summary Files to Concatenate (Keep All Headers)",
            save_title="Save Concatenated Summary As",
            default_filename="concatenated_metaxpress_summary.csv",
            success_title="Concatenation Complete",
            success_message=lambda files, out: (
                f"Successfully concatenated {len(files)} summaries (with all headers) into:\n{out}"
            ),
            failure_title="Concatenation Failed",
            failure_action="concatenate summaries",
            export=_concat,
        )

    def _on_run_experimental_analysis(self) -> None:
        """Select an experimental analysis directory and run analysis."""
        analysis_dir = QFileDialog.getExistingDirectory(
            self,
            "Select Experimental Analysis Directory",
            "",
            QFileDialog.Option.ShowDirsOnly,
        )
        if not analysis_dir:
            return

        analysis_path = Path(analysis_dir)
        engine = ExperimentalAnalysisEngine()
        analysis_config = engine.config
        config_file = analysis_path / analysis_config.config_file_name
        results_file = analysis_path / analysis_config.results_file_name

        if not config_file.exists():
            QMessageBox.warning(
                self,
                "Config File Missing",
                f"Expected {analysis_config.config_file_name} not found in:\n{analysis_dir}",
            )
            return

        if not results_file.exists():
            QMessageBox.warning(
                self,
                "Results File Missing",
                f"Expected {analysis_config.results_file_name} not found in:\n{analysis_dir}",
            )
            return

        try:
            compiled_results = (
                analysis_path / analysis_config.compiled_results_file_name
            )
            raw_results = analysis_path / analysis_config.raw_results_file_name
            heatmaps = analysis_path / analysis_config.heatmap_file_name
            engine.run_directory(analysis_path)
            QMessageBox.information(
                self,
                "Analysis Complete",
                f"Experimental analysis complete!\n\n"
                f"Compiled results: {compiled_results.name}\n"
                + (
                    f"Raw results: {raw_results.name}\n"
                    if analysis_config.export_raw_results
                    else ""
                )
                + (
                    f"Heatmaps: {heatmaps.name}"
                    if analysis_config.export_heatmaps
                    else "Heatmap export disabled"
                ),
            )
        except Exception as error:
            logger.error("Failed to run experimental analysis: %s", error, exc_info=True)
            QMessageBox.critical(
                self,
                "Analysis Failed",
                f"Failed to run experimental analysis:\n\n{error}",
            )

    def _apply_available_update(self, update: DesktopUpdate) -> None:
        session = None
        try:
            runtime = DesktopRuntimeEnvironment.current()
            session = OpenHCSDesktopRestartSession.capture(self)
            started = start_openhcs_update(
                self.desktop_update_service,
                update,
                runtime=runtime,
                session=session,
            )
        except DesktopRestartError as exc:
            if session is not None:
                session.discard()
            logger.warning("Automatic OpenHCS update is unavailable: %s", exc)
            self.desktop_update_presenter.show_warning(
                f"OpenHCS could not start the automatic update.\n\n{exc}",
            )
            return
        except Exception as exc:
            if session is not None:
                session.discard()
            logger.exception("Failed to prepare the OpenHCS update")
            self.desktop_update_presenter.show_warning(
                f"OpenHCS could not save and start the update.\n\n{exc}",
            )
            return
        if not started:
            session.discard()
            self.desktop_update_presenter.show_warning(
                "OpenHCS could not start the background updater. The current "
                "application and session are unchanged.",
            )
            return

        self.status_message.emit("OpenHCS update prepared; restarting…")
        self.close()

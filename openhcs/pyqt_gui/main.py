"""OpenHCS PySide6 Main Window specializing ArrayPipeMainWindow."""

from __future__ import annotations

import logging
from pathlib import Path

from arraypipe.config.pipeline_config import GlobalPipelineConfig
from arraypipe.execution.session_events import (
    ExecutionStateChanged,
    ServerCompatibilityObserved,
)
from arraypipe.qt.main_window import ArrayPipeMainWindow, MainWindowUiServices
from arraypipe.qt.session_rendering import GuiRenderer, OperationPresenter
from formbridge.bridge.contracts import UiOwnedStateSurfaceDeclaration
from formbridge.bridge.identities import UiLiveOverviewStateSurfaceIdentityDeclaration
from formbridge.contracts import AgentError
from objectstate import get_live_global_config
from PySide6.QtGui import QAction
from PySide6.QtWidgets import QFileDialog, QMenu, QMessageBox

from openhcs.authoring.session.openhcs_session import OpenHCSSession
from openhcs.authoring.session.operations.application import (
    CheckForUpdates,
    ExitApplication,
    RestartApplication,
)
from openhcs.desktop.restart import DesktopSessionRestart
from openhcs.desktop.update import (
    DesktopRestartSession,
    DesktopRuntimeEnvironment,
    DesktopUpdateCheckFailure,
    DesktopUpdateCheckResult,
    DesktopUpdateDialogPresenter,
    DesktopUpdateError,
    DesktopUpdateService,
    ExplicitUpdateCheck,
    StartupUpdateCheck,
)
from openhcs.desktop.zmq_version_restart import (
    ZMQVersionRestartDialogPresenter,
    ZMQVersionRestartWorkflow,
)
from openhcs.processing.backends.analysis.consolidate_analysis_results import (
    consolidate_analysis_results,
)
from openhcs.processing.backends.analysis.consolidate_plate_summaries import (
    consolidate_multi_plate_summaries,
)
from openhcs.processing.backends.experimental_analysis import ExperimentalAnalysisEngine
from openhcs.pyqt_gui.config import ShortcutConfig, UIConfig
from openhcs.pyqt_gui.services.main_window_workflows import build_main_window_specs
from openhcs.pyqt_gui.services.open_hcs_ui_bridge_composition_root import (
    OpenHCSUiBridgeCompositionRoot,
)
from openhcs.pyqt_gui.services.ui_window_ids import OpenHCSUiWindowId
from openhcs.pyqt_gui.services.window_handlers import register_openhcs_window_handlers
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget
from openhcs.pyqt_gui.windows.synthetic_plate_generator_window import (
    SyntheticPlateGeneratorWindow,
)

logger = logging.getLogger(__name__)


class OpenHCSMainWindow(ArrayPipeMainWindow):
    """Main OpenHCS PySide6 application window backed by ArrayPipeMainWindow."""

    dataset_manager_class = PlateManagerWidget
    ui_config_type = UIConfig
    shortcut_config_type = ShortcutConfig
    session_class = OpenHCSSession
    ui_bridge_composition_root_class = OpenHCSUiBridgeCompositionRoot

    UI_STATE_SURFACE_DECLARATIONS = (
        UiOwnedStateSurfaceDeclaration(
            identity=UiLiveOverviewStateSurfaceIdentityDeclaration,
            title="UI live overview",
            payload_schema="openhcs.ui.live_overview_state.v1",
        ),
    )

    def _init_domain_services(
        self,
        main_window_services: MainWindowUiServices,
    ) -> None:
        self.desktop_update_service = DesktopUpdateService(self)
        self.desktop_update_presenter = DesktopUpdateDialogPresenter(
            main_window_services,
        )
        self.zmq_version_restart_presenter = ZMQVersionRestartDialogPresenter(
            main_window_services,
        )
        self.desktop_update_service.check_completed.connect(
            self._on_update_check_completed
        )
        self.desktop_update_service.check_failed.connect(self._on_update_check_failed)

    def _init_post_status_bar_workflows(self) -> None:
        self.zmq_version_restart_workflow = ZMQVersionRestartWorkflow(
            main_window=self,
            client_service=self.session.client,
            execution_state=lambda: self.session.execution_state,
            execute_async=self.service_adapter.execute_async_operation,
            publish_status=self.status_message.emit,
            presenter=self.zmq_version_restart_presenter,
        )

    def _get_window_specs(self):
        return build_main_window_specs()

    def _register_window_handlers(self) -> None:
        register_openhcs_window_handlers()

    def _connect_system_monitor_extras(self) -> None:
        self.system_monitor.show_test_plate_generator.connect(
            self.show_synthetic_plate_generator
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

    def _populate_help_menu_extras(self, help_menu: QMenu) -> None:
        help_action = QAction("&Knowledge Base", self)
        help_action.triggered.connect(self.show_help)
        help_menu.addAction(help_action)
        self.shortcut_lifecycle.bind_menu_action(
            lambda config: config.show_help,
            help_action,
        )

        help_menu.addSeparator()

        self.check_for_updates_action = QAction("Check for &Updates…", self)
        self.check_for_updates_action.triggered.connect(self.check_for_updates)
        help_menu.addAction(self.check_for_updates_action)

        help_menu.addSeparator()

        about_action = QAction("&About OpenHCS", self)
        about_action.triggered.connect(self.show_about)
        help_menu.addAction(about_action)

    def _start_domain_background_services(self) -> None:
        self._check_for_updates_on_startup()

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
                consolidation_config=global_config.analysis_consolidation_config,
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

    def _on_merge_metaxpress_summaries(self) -> None:
        """Select multiple MetaXpress summaries and merge them by concatenating rows."""
        file_dialog = QFileDialog(self)
        file_dialog.setFileMode(QFileDialog.FileMode.ExistingFiles)
        file_dialog.setNameFilter("MetaXpress CSV (*.csv)")
        file_dialog.setWindowTitle(
            "Select MetaXpress Summary Files to Merge (Concat Rows)"
        )
        if not file_dialog.exec():
            return

        selected_files = file_dialog.selectedFiles()
        if not selected_files:
            return

        output_file, _ = QFileDialog.getSaveFileName(
            self,
            "Save Merged Summary As",
            "merged_metaxpress_summary.csv",
            "CSV Files (*.csv)",
        )
        if not output_file:
            return

        try:
            plate_names = [Path(path).parent.name for path in selected_files]
            consolidate_multi_plate_summaries(
                summary_paths=selected_files,
                output_path=output_file,
                plate_names=plate_names,
            )
            QMessageBox.information(
                self,
                "Merge Complete",
                f"Successfully merged {len(selected_files)} summaries into:\n{output_file}",
            )
        except Exception as error:
            logger.error("Failed to merge summaries: %s", error, exc_info=True)
            QMessageBox.critical(
                self, "Merge Failed", f"Failed to merge summaries:\n\n{error}"
            )

    def _on_concat_metaxpress_summaries(self) -> None:
        """Select multiple MetaXpress summaries and concatenate them with all headers."""
        file_dialog = QFileDialog(self)
        file_dialog.setFileMode(QFileDialog.FileMode.ExistingFiles)
        file_dialog.setNameFilter("MetaXpress CSV (*.csv)")
        file_dialog.setWindowTitle(
            "Select MetaXpress Summary Files to Concatenate (Keep All Headers)"
        )
        if not file_dialog.exec():
            return

        selected_files = file_dialog.selectedFiles()
        if not selected_files:
            return

        output_file, _ = QFileDialog.getSaveFileName(
            self,
            "Save Concatenated Summary As",
            "concatenated_metaxpress_summary.csv",
            "CSV Files (*.csv)",
        )
        if not output_file:
            return

        try:
            with open(output_file, "w") as outfile:
                for index, input_file in enumerate(selected_files):
                    with open(input_file, "r") as infile:
                        outfile.write(infile.read())
                        if index < len(selected_files) - 1:
                            outfile.write("\n")
            QMessageBox.information(
                self,
                "Concatenation Complete",
                f"Successfully concatenated {len(selected_files)} summaries (with all headers) into:\n{output_file}",
            )
        except Exception as error:
            logger.error("Failed to concatenate summaries: %s", error, exc_info=True)
            QMessageBox.critical(
                self,
                "Concatenation Failed",
                f"Failed to concatenate summaries:\n\n{error}",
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

    def show_help(self) -> None:
        """Open the source-backed OpenHCS knowledge browser."""
        self.show_window(OpenHCSUiWindowId.knowledge_base, hide_if_startup=False)

    def show_about(self) -> None:
        """Open the package-owned OpenHCS identity and version window."""
        self.show_window(OpenHCSUiWindowId.about, hide_if_startup=False)

    def session_restart_available(self) -> bool:
        return DesktopSessionRestart.available(self)

    def restart_session(self) -> None:
        """Restart through the session/history-preserving desktop lifecycle."""
        DesktopSessionRestart.request(self)

    def check_for_updates(self) -> None:
        """Start an explicit, asynchronous stable-release check."""
        if not self.desktop_update_service.check_for_updates(ExplicitUpdateCheck):
            return
        self.check_for_updates_action.setEnabled(False)
        self.status_message.emit("Checking for OpenHCS updates…")

    def _check_for_updates_on_startup(self) -> None:
        """Start one quiet update check after the desktop UI is ready."""
        if not self.runtime_context.ui_config.check_for_updates_on_startup:
            return
        if self.desktop_update_service.check_for_updates(StartupUpdateCheck):
            self.check_for_updates_action.setEnabled(False)

    def _on_update_check_completed(
        self,
        result: DesktopUpdateCheckResult,
    ) -> None:
        self.check_for_updates_action.setEnabled(True)
        update = result.update
        if not update.update_available:
            result.origin.handle_on_update_check_completed(self, update)
            return

        self.status_message.emit(f"OpenHCS {update.latest_version} is available")
        if not self.desktop_update_presenter.confirm_update(update):
            return
        session = None
        try:
            runtime = DesktopRuntimeEnvironment.current()
            session = DesktopRestartSession.capture(self)
            started = self.desktop_update_service.start_update(
                update,
                runtime=runtime,
                session=session,
            )
        except DesktopUpdateError as exc:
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

    def _on_update_check_failed(self, failure: DesktopUpdateCheckFailure) -> None:
        self.check_for_updates_action.setEnabled(True)
        failure.origin.answer_quiet(failure, self, logger)

    def on_server_compatibility_observed(
        self,
        event: ServerCompatibilityObserved,
    ) -> None:
        self.zmq_version_restart_workflow.observe_compatibility(event.compatibility)

    def on_execution_state_changed(self, event: ExecutionStateChanged) -> None:
        self.zmq_version_restart_workflow.observe_execution_state(event.state)


class CheckForUpdatesPresenter(OperationPresenter):
    operation = CheckForUpdates

    def present(self, renderer: GuiRenderer, request) -> None:
        del request
        renderer.main_window.check_for_updates()

    def unavailable_reason(self, renderer: GuiRenderer, request) -> AgentError | None:
        del request
        if renderer.main_window.check_for_updates_action.isEnabled():
            return None
        return AgentError(
            code="update_check_in_progress",
            message="An OpenHCS update check is already in progress.",
        )


class RestartApplicationPresenter(OperationPresenter):
    operation = RestartApplication

    def present(self, renderer: GuiRenderer, request) -> None:
        del request
        renderer.main_window.restart_session()

    def unavailable_reason(self, renderer: GuiRenderer, request) -> AgentError | None:
        del request
        if renderer.main_window.session_restart_available():
            return None
        return AgentError(
            code="session_restart_unavailable",
            message=(
                "Finish dataset initialization, compilation and execution, and "
                "recover any pending restart first."
            ),
        )


class ExitApplicationPresenter(OperationPresenter):
    operation = ExitApplication

    def present(self, renderer: GuiRenderer, request) -> None:
        del request
        renderer.main_window.exit_action.trigger()

    def unavailable_reason(self, renderer: GuiRenderer, request) -> AgentError | None:
        del request
        if renderer.main_window.exit_action.isEnabled():
            return None
        return AgentError(
            code="application_exit_unavailable",
            message="The OpenHCS Exit action is not currently available.",
        )

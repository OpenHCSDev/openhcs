"""OpenHCS dataset manager widget specializing ArrayPipeDatasetManagerWidget."""

from __future__ import annotations

from arraypipe.agent.dto.knowledge import KnowledgeBaseDocumentTarget
from arraypipe.authoring.session.operations.datasets import ShowLiveResults
from arraypipe.authoring.session.views import DatasetListView
from arraypipe.authoring.ui_identities import (
    DatasetListStateSurfaceIdentity,
    DatasetLiveMeasurementsStateSurfaceIdentity,
)
from arraypipe.qt.widgets.dataset_manager import ArrayPipeDatasetManagerWidget
from formbridge.bridge.contracts import UiOwnedStateSurfaceDeclaration


import logging
from arraypipe.dataset_sources.interfaces import MetadataHandler
from arraypipe.qt.windows.dataset_viewer_window import DatasetViewerWindow
from PySide6.QtWidgets import QHBoxLayout, QMessageBox, QPushButton
from openhcs.agent.ui_bridge_identities import ImageBrowserWindowIdentity
from openhcs.processing.backends.analysis.consolidate_analysis_results import (
    consolidate_results_directories,
)
from enum import Enum
from typing import Self
from formbridge.services.tab_identity import TabLabelDeclarationMixin

class PlateViewerTab(TabLabelDeclarationMixin, str, Enum):
    """Plate-viewer tabs with declaration-owned public labels."""

    def __new__(cls, value: str, label: str) -> Self:
        member = str.__new__(cls, value)
        member._value_ = value
        member.label = label
        return member

    IMAGE_BROWSER = ("image_browser", "Image Browser")
    METADATA = ("metadata", "Metadata")


logger = logging.getLogger(__name__)

class PlateViewerWindow(DatasetViewerWindow):
    """Tabbed microscopy plate viewer adding MetaXpress result consolidation."""

    scope_segment = "plate_viewer"
    window_title_prefix = "Plate Viewer"
    header_label_prefix = "Plate"
    browser_tab_label = PlateViewerTab.IMAGE_BROWSER.label
    metadata_tab_label = PlateViewerTab.METADATA.label
    browser_scope_segment = ImageBrowserWindowIdentity.require_value()

    def _populate_header_actions(self, tab_row: QHBoxLayout) -> None:
        consolidate_btn = QPushButton("Consolidate Results")
        consolidate_btn.clicked.connect(self._consolidate_results)
        consolidate_btn.setToolTip(
            "Generate MetaXpress-style summary CSV from analysis results"
        )
        consolidate_btn.setStyleSheet(self.color_scheme.styles.generate_button_style())
        tab_row.addWidget(consolidate_btn)

    def _consolidate_results(self) -> None:
        """Manually trigger analysis results consolidation."""
        try:
            plate_path = self.orchestrator.dataset_root
            metadata_handler: MetadataHandler = (
                self.orchestrator.source_handler.metadata_handler
            )
            results_dirs = [
                result_directory.path
                for result_directory in metadata_handler.at(
                    plate_path
                ).analysis_result_directories()
            ]

            if not results_dirs:
                QMessageBox.warning(
                    self,
                    "No Results Found",
                    f"No analysis results directories are declared for {plate_path}.",
                )
                return

            if not self.orchestrator.pipeline_config:
                QMessageBox.warning(
                    self,
                    "No Pipeline Config",
                    "No pipeline configuration found. Please ensure the orchestrator is properly initialized.",
                )
                return

            effective_config = self.orchestrator.get_effective_config()
            analysis_consolidation_config = (
                effective_config.analysis_consolidation_config
            )
            plate_metadata_config = effective_config.plate_metadata_config

            successful_dirs, failed_dirs = consolidate_results_directories(
                results_dirs=results_dirs,
                plate_path=plate_path,
                analysis_consolidation_config=analysis_consolidation_config,
                plate_metadata_config=plate_metadata_config,
                filename_parser=self.orchestrator.source_handler.parser,
            )

            if not successful_dirs and not failed_dirs:
                QMessageBox.warning(
                    self,
                    "No CSV Files",
                    "No CSV files found in any results directories. Nothing to consolidate.",
                )
            elif successful_dirs and not failed_dirs:
                msg = (
                    f"Successfully consolidated {len(successful_dirs)} results directories:\n"
                    + "\n".join(f"  ✓ {d}" for d in successful_dirs)
                )
                if len(successful_dirs) > 1:
                    msg += f"\n\n✅ Global summary created: {analysis_consolidation_config.global_summary_filename}"
                QMessageBox.information(self, "Consolidation Complete", msg)
            elif successful_dirs and failed_dirs:
                QMessageBox.warning(
                    self,
                    "Partial Success",
                    f"Consolidated {len(successful_dirs)} of {len(results_dirs)} directories.\n\n"
                    f"Successful:\n"
                    + "\n".join(f"  ✓ {d}" for d in successful_dirs)
                    + "\n\n"
                    "Failed:\n" + "\n".join(f"  ✗ {d}: {e}" for d, e in failed_dirs),
                )
            else:
                QMessageBox.critical(
                    self,
                    "Consolidation Failed",
                    f"All {len(failed_dirs)} directories failed to consolidate:\n\n"
                    + "\n".join(f"  ✗ {d}: {e}" for d, e in failed_dirs),
                )

        except Exception as error:
            logger.exception("Failed to consolidate results")
            QMessageBox.critical(
                self,
                "Consolidation Failed",
                f"Failed to consolidate results:\n\n{error!s}",
            )



class PlateManagerWidget(ArrayPipeDatasetManagerWidget):
    """OpenHCS Plate Manager specializing DatasetManagerWidget with PlateViewerWindow."""

    UI_STATE_SURFACE_DECLARATIONS = (
        UiOwnedStateSurfaceDeclaration(
            identity=DatasetListStateSurfaceIdentity,
            title="Plate manager state",
            payload_schema="openhcs.ui.plate_manager_state.v1",
            related_action_ids=tuple(
                operation.operation_id for operation in DatasetListView.operations
            ),
        ),
        UiOwnedStateSurfaceDeclaration(
            identity=DatasetLiveMeasurementsStateSurfaceIdentity,
            title="Live measurement results",
            payload_schema="openhcs.ui.live_measurements_state.v1",
            related_action_ids=(ShowLiveResults.operation_id,),
        ),
    )
    HELP_KNOWLEDGE_TARGET = KnowledgeBaseDocumentTarget(
        document_id="openhcs_basic_interface",
        section_id="plate-manager",
    )
    HELP_BUTTON_OBJECT_NAME = "plate_manager_help_button"
    dataset_viewer_window_class = PlateViewerWindow

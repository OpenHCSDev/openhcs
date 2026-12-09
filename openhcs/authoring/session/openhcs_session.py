"""OpenHCS's session: the kernel session plus OpenHCS's example pipeline and batch summaries."""

from __future__ import annotations

import logging

from arraypipe.session.session import Session

import openhcs.demo.basic_pipeline as basic_pipeline
from openhcs.authoring.session.result_summaries import consolidate_batch_results

logger = logging.getLogger(__name__)


class OpenHCSSession(Session):
    """Loads OpenHCS's basic pipeline as the example and writes the MetaXpress-style global summary."""

    example_pipeline = basic_pipeline

    def summarize_finished_batch(self, completed_count: int) -> str:
        if completed_count < 2 or not self.global_config.analysis_consolidation_config.enabled:
            return ""
        try:
            consolidate_batch_results(self.global_config, self.batch)
        except Exception as error:
            logger.error("Failed to create global summary: %s", error, exc_info=True)
            return ". Global summary failed."
        return ". Global summary created."

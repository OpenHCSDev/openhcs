"""Combine the per-dataset analysis summaries of a finished batch."""

from __future__ import annotations

import logging
from pathlib import Path

from openhcs.processing.backends.analysis.consolidate_analysis_results import (
    consolidate_multi_plate_summaries,
)

from openhcs.authoring.session.execution_batch import ExecutionBatchRuntime
from openhcs.core.config.pipeline_config import GlobalPipelineConfig

logger = logging.getLogger(__name__)


def consolidate_batch_results(
    config: GlobalPipelineConfig, batch: ExecutionBatchRuntime
) -> None:
    """Write one global summary over every completed dataset's summary."""

    path_config = config.path_planning_config
    analysis_config = config.analysis_consolidation_config
    summary_paths: list[str] = []
    names: list[str] = []
    for scope_id, status in batch.terminal_items():
        status.collect_consolidation_summary(
            scope_id, config, summary_paths, names, logger
        )

    if len(summary_paths) < 2:
        return
    global_output_dir = (
        Path(path_config.global_output_folder)
        if path_config.global_output_folder
        else Path(summary_paths[0]).parent.parent.parent
    )
    global_summary_path = global_output_dir / analysis_config.global_summary_filename
    logger.info(
        "Consolidating %d summaries to %s", len(summary_paths), global_summary_path
    )
    consolidate_multi_plate_summaries(
        summary_paths=summary_paths,
        output_path=str(global_summary_path),
        plate_names=names,
    )

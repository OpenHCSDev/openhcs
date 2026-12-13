"""OpenHCS's execution server: ArrayPipe's catalog server plus OpenHCS's catalog and registry."""

from __future__ import annotations

from arraypipe.runtime.zmq.function_catalog_server import FunctionCatalogExecutionServer

import openhcs.processing.func_registry as func_registry_module
from openhcs.agent.services.function_catalog_service import FunctionCatalogService


class OpenHCSExecutionServer(FunctionCatalogExecutionServer):
    """Add OpenHCS's CellProfiler catalog summary and legacy registry projection hook."""

    function_catalog_type = FunctionCatalogService

    def prepare_pipeline_source(self, pipeline_code: str) -> None:
        """Load OpenHCS's processing-function registry when the source imports from it."""
        if func_registry_module.pipeline_source_requires_import_projection(pipeline_code):
            func_registry_module.initialize_registry()

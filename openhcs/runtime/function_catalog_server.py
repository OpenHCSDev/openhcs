"""OpenHCS's execution server: ArrayPipe's catalog server plus OpenHCS's catalog."""

from __future__ import annotations

from arraypipe.runtime.zmq.function_catalog_server import FunctionCatalogExecutionServer

from openhcs.agent.services.function_catalog_service import FunctionCatalogService


class OpenHCSExecutionServer(FunctionCatalogExecutionServer):
    """Add OpenHCS's CellProfiler catalog summary onto ArrayPipe's catalog server."""

    function_catalog_type = FunctionCatalogService

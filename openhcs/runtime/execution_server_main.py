"""Process entry point of OpenHCS's execution server (``OpenHCS.execution_launcher_module``)."""

from arraypipe.runtime.zmq.zmq_execution_server_launcher import main

from arraypipe.runtime.zmq.function_catalog_server import FunctionCatalogExecutionServer
from openhcs.agent.services.function_catalog_service import FunctionCatalogService


class OpenHCSExecutionServer(FunctionCatalogExecutionServer):
    """Add OpenHCS's CellProfiler catalog summary onto ArrayPipe's catalog server."""

    function_catalog_type = FunctionCatalogService


if __name__ == "__main__":
    main(execution_server_type=OpenHCSExecutionServer)

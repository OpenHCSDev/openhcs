"""Process entry point of OpenHCS's execution server (``OpenHCS.execution_launcher_module``)."""

from openhcs.runtime.function_catalog_server import OpenHCSExecutionServer
from openhcs.runtime.zmq.zmq_execution_server_launcher import main

if __name__ == "__main__":
    main(execution_server_type=OpenHCSExecutionServer)

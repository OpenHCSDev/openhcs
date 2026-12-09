"""Process entry point of OpenHCS's execution server (``OpenHCS.execution_launcher_module``)."""

from arraypipe.runtime.zmq.zmq_execution_server_launcher import main

from openhcs.runtime.function_catalog_server import OpenHCSExecutionServer

if __name__ == "__main__":
    main(execution_server_type=OpenHCSExecutionServer)

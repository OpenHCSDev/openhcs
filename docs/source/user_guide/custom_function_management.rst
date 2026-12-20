Managing custom functions
=========================

Choose **Tools > Custom Functions > Manage Functions** to inspect, create,
edit, or remove persisted custom functions. Changes refresh the function
catalog used by the Pipeline Editor and local MCP authoring tools. Refresh
invalidates the shared endpoint projection and requests the updated catalogue
asynchronously, so the Function Selector remains responsive while the execution
server exposes the new declaration.

After an MCP agent registers a function on the same execution endpoint, reopen
the Function Selector to read its current catalogue. This also works when the
desktop prepared its catalogue before registration. Registry discovery remains
owned by the execution server. Closing a selector does not cancel another
consumer's shared request.

.. openhcs-gallery:: ui-custom-function-manager

``CustomFunctionManager`` owns persisted source and coordinates create, load,
replace, and delete transactions. It stores source under the platform-specific
OpenHCS data directory, checks source structure, executes the declaration code,
and validates the decorated callable before publication. A supported memory
decorator is required and conflicting names are rejected. This is executable
Python, not a sandbox.

The process-local ``CustomFunctionRuntimeRegistry`` serializes registry metadata
reads with declaration and public-export publication. Registry readers receive
complete metadata snapshots. Reloading persisted source keeps process-only
declarations whose names are not replaced; conflicting
source identities are rejected. A source that fails to load remains listed with
its error while valid sources can load. Do not edit runtime projections,
registry caches, or generated catalogue data directly.

Custom-function changes are published as a headless domain event. The desktop
loads a Qt signal adapter for that event, while local MCP and execution-server
processes use the same manager without importing Qt. Event subscriptions hold
weak callback references. Destroying the Qt adapter cancels its own event
subscription; the headless manager does not own the adapter's lifetime.

Programmatic registration is available for tooling:

.. code-block:: python

   import openhcs
   from arraypipe.array_callable.custom_functions.manager import CustomFunctionManager

   manager = CustomFunctionManager()
   functions = manager.register_from_code(source_text, persist=True)

Treat registered source as executable code. Review it before loading, and use
the desktop editor's validation result to resolve rejected imports, missing
decorators, signature problems, or collisions.

See :doc:`custom_functions` for the callable contract and
:doc:`../development/callable_artifact_authoring` for runtime-bound parameters
and artifacts.

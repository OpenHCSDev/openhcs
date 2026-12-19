GPU resource management
=======================

GPU requirements originate in callable contracts owned by ArrayPipe and
populated from ArrayBridge declarations. OpenHCS contributes microscopy
callables and its application process policy. Memory decorators declare
input, output, and execution frameworks. Compilation validates the exact
declared footprint and records framework-local device bindings on
``CompiledStepPlan``.

Declaration-owned discovery
---------------------------

ArrayBridge's registered ``ArrayLibrary`` declarations (reached through
``MemoryType.<NAME>.library``) own optional-framework import policy,
child-process import environments, device discovery, device scopes, and
allocator cleanup; ``MemoryType`` itself is an enum view over those registered
library names. ArrayPipe requests those capabilities from the declarations
rather than maintaining a second framework registry or a framework-specific
library-path builder. Device resolution imports only frameworks present in the
compiled pipeline. Catalogue preparation may import backend modules to discover
their callables; worker execution resolves transported callables directly
instead of preparing the complete catalogue.

Fresh catalogue-preparation and execution-server processes receive
``ArrayLibrary.child_environment()``. That projection combines each library's
declared import defaults and library-owned native-library paths before the child
imports any framework, so parent and child admission do not depend on which GPU
library happened to be imported first in the parent.

The desktop ``--no-gpu`` option and ``OPENHCS_CPU_ONLY=true`` reject a GPU
footprint before optional frameworks are imported.

Compile-time assignment
-----------------------

Compilation collects the distinct GPU frameworks declared by every callable
contract. ``resolve_framework_devices`` in ArrayPipe's compiler receives that
footprint and queries the corresponding ArrayBridge capabilities;
``assign_framework_devices`` projects the resulting bindings onto each plan.
Each distinct GPU-backed framework receives one framework-local device binding
or compilation fails. Identifiers
from different frameworks are not treated as proof that they refer to one
physical device.

``WorkerStartExecutionFacts`` projects only worker-start-relevant facts from
the typed plans. ``resolve_worker_start_context`` then enforces a CUDA-safe
start method.

Runtime boundary
----------------

Workers ask the compiled plan for the target framework's device during
conversion and for the execution framework's device scope during invocation.
Process-isolated and inline workers clean their compiled framework/device
footprint after each context. Thread-backed lanes share process-global storage
and allocator caches, so the parent cleans their merged footprint only after all
lanes have joined. ArrayPipe owns compilation and worker lifecycle; OpenHCS
uses that implementation rather than copying ArrayBridge's framework table or
inspecting concrete array classes in a domain compiler.

CPU-only discovery is selected with ``OPENHCS_CPU_ONLY=true`` or, for the
desktop application, ``--no-gpu``. A GPU-only pipeline must fail explicitly
when the capability is unavailable.

See :doc:`../guides/memory_type_integration` and
:doc:`../development/pyclesperanto_simple_implementation`.

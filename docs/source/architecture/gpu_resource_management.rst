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
library-path builder. Device resolution asks the library declarations in the
compiled GPU footprint for their available devices. Catalogue preparation may
import backend modules to discover
their callables; worker execution resolves transported callables directly
instead of preparing the complete catalogue.

Fresh catalogue-preparation and execution-server processes receive
``ArrayLibrary.child_environment()``. That projection combines each library's
declared import defaults and library-owned native-library paths before the child
imports any framework, while preserving explicit environment values. It does
not repair import-time settings of frameworks already initialized in the parent;
``prepare_import`` warns when defaults arrived too late.

The desktop ``--no-gpu`` option enables the active process's CPU-only policy
before the launcher's dependency checks and application construction.
``OPENHCS_CPU_ONLY=true`` selects the same OpenHCS policy. When the device
resolver receives a GPU footprint with GPU imports disabled, it fails before
importing those required frameworks. This boundary does not assert that every
optional package is absent from the application.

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
the typed plans. The ordinary compiled-plan route forces GPU work to ``spawn``;
:doc:`concurrency_model` describes the platform rules and the direct resolver's
separate unsafe override.

Runtime boundary
----------------

The compiler projects each plan's assignment into its
``CompiledFunctionInvocation``. Runtime input conversion uses that invocation's
input device; ``FunctionCoreExecutor.invoke`` enters its
``execution_device_scope`` around the callable. This device scope is distinct
from the plan's semantic axis/dataset ``execution_scope``.

At ordinary context teardown, process-isolated and inline routes request
backend and loaded-allocator cleanup for the compiled device footprint.
Thread-backed lanes share process-global storage and allocator caches, so the
parent requests their merged cleanup after the lanes have joined. Cleanup
attempts and failures belong to those owners; they do not guarantee that every
live array or device allocation has disappeared. Forced process termination can
bypass child Python finalizers. ArrayPipe owns compilation and worker lifecycle;
OpenHCS uses that implementation rather than copying ArrayBridge's framework
table or inspecting concrete array classes in a domain compiler.

CPU-only discovery is selected with ``OPENHCS_CPU_ONLY=true`` or, for the
desktop application, ``--no-gpu``. A GPU-only pipeline must fail explicitly
when the capability is unavailable.

See :doc:`../guides/memory_type_integration` and
:doc:`../development/pyclesperanto_simple_implementation`.

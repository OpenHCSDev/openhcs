Repository and module ownership
===============================

OpenHCS integrates microscopy-specific behavior with reusable first-party
packages. ArrayPipe owns the processing kernel; OpenHCS supplies its application
and microscopy declarations.

OpenHCS-owned areas
-------------------

``openhcs/application`` and ``openhcs/domains/microscopy``
  The application identity, launch and transport choices, microscopy axes,
  source matching, ROI behavior, and microscopy configuration sections.
  Importing ``openhcs`` activates these declarations before the kernel uses them.

``openhcs/processing``
  Processing-library registrations and native and CellProfiler-compatible
  processing implementations. Shared callable contracts and registry mechanics
  belong to ArrayPipe.

``openhcs/interop``
  Translation boundaries such as CellProfiler parsing, module declarations,
  settings binding, and public lowering.

``openhcs/microscopes``
  Microscope-specific plate layout and metadata integration.

``openhcs/pyqt_gui``
  The OpenHCS main-window specialization, microscopy windows, image-browser
  and synthetic-plate actions, and product presentation. Shared dataset-manager,
  pipeline-editor, and workflow implementations belong to ArrayPipe over
  formbridge and pyqt-reactive.

``openhcs/runtime`` and ``openhcs/agent``
  Application-specific local/remote execution wiring and agent/UI services over
  the generic ZMQRuntime/MCP foundations.

``benchmark``
  Comparison command declarations, adapters, typed run receipts, result
  artifacts, and reporting helpers. The Python code, CLI, and MCP extension
  ship in the wheel; the Official30 manifest and repository fixture/result data
  require the source checkout. Expert local MCP capabilities discover selected
  manifest cases, finalize evidence from a completed ordinary job, and inspect
  or report existing authorised run directories through these contracts; they
  do not own pipeline execution or live job status.

Extracted foundations
---------------------

The submodules under ``external/`` own reusable behavior:

- ArrayPipe — pipeline and callable declarations, source/artifact semantics,
  compilation, typed execution plans and runtime values, contexts, orchestration,
  progress, and shared agent/Qt integration
- ObjectState — lazy config and state/provenance
- ArrayBridge — array conversion, callable memory metadata, child import
  environments, and framework-local device and execution mechanics
- PolyStore — storage, formats, ROI, and virtual workspace
- metaclass-registry — generic nominal registry mechanics and logging-safe
  discovery imports
- formbridge — toolkit-neutral reactive forms, preview formatting, services,
  protocols, and running-UI bridge contracts
- pyqt-reactive — PySide6 reactive forms, widgets, managers, and window
  infrastructure over formbridge
- python-introspect — callable/signature analysis and declaration projection
- ZMQRuntime — generic execution and transport protocols
- pycodify — Python-source serialization

The root ``pyproject.toml`` declares their published distributions. Development
checkouts install the submodules explicitly; see
:doc:`../development/repository_setup`.

Dependency direction
--------------------

Generic interfaces must not hard-code OpenHCS domain dependencies. The OpenHCS
application entry point selects its domain declarations, and OpenHCS adapters
import generic interfaces to implement those declarations. PolyStore owns the
canonical ``OMEROPlaneAddress``, ``OMEROPlaneFilenameTemplate``, and
``OMEROWellAddress`` values; ``OMEROFilenameParser`` projects their nominal
component/value pairs into the OpenHCS parser family. Generic core code must not
import a concrete processing backend merely to discover module names, features,
or behavior.

Registration
------------

Many nominal roots register subclasses through ``AutoRegisterMeta`` at import or
discovery time. Consumers query the root registry or a shared strategy mixin.
OpenHCS does not use a central ``initialize()`` call or a manually synchronized
``registries/`` directory.

Public declarations
-------------------

The primary pipeline boundary is ``PipelineConfig`` from
``arraypipe.config.pipeline_config`` plus ``list[FunctionStep]`` from
``arraypipe.array_steps.function_step``. Import ``openhcs`` first when using the
microscopy application so the active application and axis family are selected.
Not every internal module is a stable public API. Use the documented declaration
and integration surfaces; owner-package internals are documented by the owning
package.

See :doc:`../architecture/nominal_ownership` and
:doc:`../architecture/external_foundations`.

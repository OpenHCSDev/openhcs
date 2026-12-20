Extracted-package ownership
===========================

OpenHCS depends on ArrayPipe and nine supporting first-party packages extracted
from formerly generic subsystems. ArrayPipe owns the reusable pipeline and
application kernel; OpenHCS declares the microscopy axes, source integrations,
processing backends, CellProfiler translation and product identity. Supporting
packages own the mechanisms composed by that kernel.

Ownership catalog
-----------------

ArrayPipe
  Owns pipeline/session declarations, callable and artifact contracts, source
  planning, compilation, execution, measurements/equivalence, generic MCP
  binding, and shared Qt workflows. Its ``Application`` declaration receives
  OpenHCS's product names, transport, processing catalogue, knowledge and brand
  adapters. It consumes the supporting packages below. See the
  `ArrayPipe repository <https://github.com/OpenHCSDev/arraypipe>`_ and
  :doc:`system_overview` for the OpenHCS composition boundary.

ObjectState
  Owns lazy configuration types, context resolution, ObjectState editing,
  snapshots, provenance, history restoration, and generic projection/composition. ArrayPipe
  owns the generic configuration hierarchy and compiler resolution boundary;
  OpenHCS adds microscopy configuration sections and UI/code policy.
  See :external+objectstate:doc:`ObjectState documentation <index>`.

ArrayBridge
  Owns memory-type taxonomy, callable memory metadata and decorators (including
  input, output, and execution memory), device-neutral array geometry, array
  conversion, stack utilities, device streams, OOM behaviour, and the child-
  process environment required to import each framework consistently. ArrayPipe
  projects those declarations into callable contracts and process launches, and
  owns semantic image shape roles, compiled conversion and framework-device
  plans, worker resource lifecycle, and resource policy. See
  :external+arraybridge:doc:`ArrayBridge documentation <index>`.

metaclass-registry
  Owns ``AutoRegisterMeta``, ``RegistryConfig``, ``RegistryFamily``, discovery
  (including recursive and selected discovery), generic caching, shared
  strategy-selection mixins (``metaclass_registry.strategies``), and discovery
  imports that preserve host-owned root logging. ArrayPipe owns generic
  pipeline roots; OpenHCS owns its microscopy roots, declarations and
  domain-specific strategy families. See
  :external+metaclass-registry:doc:`metaclass-registry documentation <index>`.

PolyStore
  Owns ``FileManager``, backend registration and lifecycle, generic storage
  formats, ROI, virtual-workspace references, storage/streaming primitives,
  canonical OMERO well/plane addressing, the generic ImageJ runtime
  declaration, Zarr compressor and chunk strategy, TIFF codec/axis
  configuration, and backend configuration declarations. ArrayPipe owns
  source-binding semantics, ``ImageFileFormat`` pixel/intensity metadata,
  artifact materialisation plans, and registration subtypes of PolyStore's
  ``ZarrConfig`` and ``TiffConfig``. OpenHCS contributes microscope decoders
  and source declarations. See
  :external+polystore:doc:`PolyStore documentation <index>`.

formbridge
  Owns toolkit-neutral reactive form models (``DeclaredField``, parameter info,
  value contracts, and form service), toolkit-neutral services (help documents,
  function-pattern code documents, scope tokens, pattern data manager, path
  cache, log discovery and streaming, system metrics, ZMQ server scanning,
  window snapshot requests and observation receipts, and
  ``main_thread_dispatch``), application protocol registries, and the
  running-UI bridge contracts, DTOs, and ZMQ transport/server
  (``UiBridgeApplication``). Headless dispatch and snapshot contracts stay in
  this toolkit-neutral layer; Qt event-loop dispatch and pixel capture belong
  to pyqt-reactive. ArrayPipe
  supplies generic workflow providers and bridge composition; OpenHCS supplies
  its application identity and microscopy-specific providers. See the
  `formbridge repository <https://github.com/OpenHCSDev/formbridge>`_.

pyqt-reactive
  Owns PySide6 reactive form widgets, widget protocols and strategies, Qt
  managers, previews, animations, Qt-backed services and event-loop dispatch,
  live Qt-window discovery and infrastructure, Qt window/widget bridge
  introspection, and Qt-rendered window snapshots layered over ``formbridge``.
  ArrayPipe owns shared dataset-manager, pipeline-editor and application-window
  workflows over those mechanisms. OpenHCS specializes the main window,
  microscopy browser/generator actions, brand and application identity. See
  :external+pyqt-reactive:doc:`pyqt-reactive documentation <index>`.

python-introspect
  Owns callable/signature analysis, wrapped-target resolution, parameter
  metadata, callable-declaration projection, and analyzer extensions. OpenHCS
  contributes domain exclusions; ArrayPipe owns callable contracts and
  step-editor consumption. See
  the `python-introspect repository
  <https://github.com/OpenHCSDev/python-introspect>`_.

ZMQRuntime
  Owns generic process lifecycle, exact spawned-process ownership groups,
  automatic child reaping, request/status/progress protocols, typed connection
  and operation cancellation, and viewer-control transport.
  ArrayPipe maps compiled execution, declared axes, runtime observations and
  application services onto those protocols. OpenHCS supplies its transport
  identity and microscopy declarations. See the `ZMQRuntime repository
  <https://github.com/OpenHCSDev/zmqruntime>`_.

pycodify
  Owns Python-source serialization, formatter registration, import construction,
  and collision handling. ArrayPipe owns generic pipeline/callable formatters;
  OpenHCS contributes its microscopy domain declarations. See the
  `pycodify repository <https://github.com/OpenHCSDev/pycodify>`_.

Integration-page standard
-------------------------

An OpenHCS integration page should contain:

1. the external owner and its responsibility;
2. the exact OpenHCS declaration or adapter surface;
3. the end-to-end integration sequence;
4. cross-package invariants and failure boundaries;
5. the compatibility constraint from ``pyproject.toml`` and canonical owner
   documentation.

It should not reproduce the external package's internal class architecture.

Migration policy
----------------

When a generic OpenHCS page moves to an owner package:

- publish and validate the owner page;
- update owned navigation and cross-references to the owner narrative/API through
  first-party intersphinx inventories in the same change;
- keep the separate OpenHCS integration page for product-specific declarations
  and boundaries;
- remove the superseded generic page after migrating its owned references,
  rather than retaining a transition page or a second copy of the narrative.

Links into ``external/...`` are checkout-local and must not appear in published
documentation.

OMERO boundary
--------------

OpenHCS owns the packaged local deployment and instance lifecycle;
``omero_openhcs`` owns its alpha OMERO.web application. Generic OMERO storage,
ROI, address resolution, and backend behavior belong to PolyStore.

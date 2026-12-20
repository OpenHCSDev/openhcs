Microscope handler integration
==============================

ArrayPipe's ``DatasetSource`` is the nominal root for dataset-specific
behaviour. OpenHCS supplies the microscopy axis family and vendor/source
leaves. Concrete sources self-register under their ``source_name`` through
``AutoRegisterMeta`` and are loaded by domain package discovery.
``DatasetSourceChoice.open`` (on ``AutoDetectedSource`` or a concrete
``DatasetSource`` subclass, resolved by ``DatasetSourceChoice.named`` when
starting from a name) selects a source explicitly or through ordered detection
using ``DatasetSource.detection_order()``. Nonempty source bindings can redirect
that selection to the declared-file source when the selected role permits it.
``PreparedWorkspaceSource`` disables that replacement.

Owned declarations
------------------

A dataset source owns:

- its ``source_name`` identity, ``SourceSelectionRole``, and detection behaviour;
- filename parsing and ``metadata_handler_class``;
- virtual-workspace root and source projection;
- compatible storage backends;
- viewer metadata required for component-aware display.

The ``DatasetSource`` registry is the source of truth. Consumers obtain source
classes from the registry or ``DatasetSourceChoice.choices()`` rather than a
copied microscope list. Registry-owned discovery imports kernel members and
the extension modules declared by the active axis family and application;
``Microscopy.extension_modules`` declares ``openhcs.microscopes``. Generic
consumers must not repeat that discovery or name concrete microscope modules.

``DatasetSourceChoice.choices()`` yields ``AutoDetectedSource`` (``"auto"``)
followed by every registered ``DatasetSource`` class, and
``DatasetSourceChoices`` projects those same choices into configuration fields
such as ``PipelineConfig.dataset_source``. This keeps user-facing choices, agent
discovery, and runtime construction on one declaration set rather than a
parallel enum.

``DatasetSourceChoice.open`` binds ``dataset_root`` uniformly after a registered
leaf is created. Leaf-specific factory construction belongs on that leaf's
``create`` hook; selection does not dispatch on concrete source names.

Source and compiler boundary
----------------------------

The orchestrator passes its source's current metadata handler and source
bindings to ``WorkspaceSourceProjections``. ``CompilationSession`` holds the
resolved projection, which ``PipelineCompiler`` validates. Artifact planning
compiles named-source binding plans against the session's realised source
metadata and records source-universe decisions alongside artifact input and
output maps. PolyStore owns the underlying source references, virtual paths,
and backend I/O.

Persisting a workspace does not universally replace the active metadata
handler. ``BioFormatsHandler._prepare_workspace`` switches to
``WorkspaceMetadataHandler`` after source preparation.
``SourceBindingsSource`` uses that workspace handler from construction and
refreshes it after materialisation. The vendor-layout
``VirtualMappingSource.initialize_workspace`` retains its vendor handler.
``WorkspaceSourceProjections`` asks that handler's
``workspace_metadata_handlers`` method for the active provider and any eligible
workspace overlay. It uses the first available typed projection, applying
source bindings when supplied, rather than merging coordinate dictionaries.
``WorkspaceMetadataHandler`` already reads the workspace document and returns
itself as the sole provider.

``MetadataHandler.component_value_set()`` returns one complete
``MetadataComponentValueSet`` keyed by the axes of the active ``AxisFamily``.
Metadata handlers implement that single projection; generic consumers
iterate the family instead of calling one handler method per concrete
axis. Viewer and serialized mappings receive string keys only at their explicit
boundary.

The persisted workspace records the source declaration that produced its
backing references. When ArrayPipe's ``WorkspaceDatasetSource`` selects a
persisted workspace mapping, it looks up that registered ``DatasetSource``
class and calls ``register_workspace_backends`` at the resolved workspace root.
That class registers its decoder backends and the dataset's virtual-workspace
backend. Replay therefore follows the original declaration without
reconstructing a configuration-dependent ingestion instance.
``WorkspaceDatasetSource.create`` also retains source bindings when explicitly
supplied; reopening is not a promise that every later bound
source query can discard them.

Extension boundary
------------------

A new microscope integration is a registered ``DatasetSource`` leaf with its
parser, metadata handler, identity, ``SourceSelectionRole``, detection policy,
and backend compatibility at the owning domain module. Dataset-specific
ordinary-file layouts whose selection and axes can be declared with
``SourceBindingsConfig`` use ``SourceBindingsSource`` (the ``DeclaredFileSource``
fallback); the dataset name is not registered as a microscope source. Generic
discovery and compilation consume the resulting declaration.
The extension procedure and verification cases are in
:doc:`../development/source_binding_extension`; the ownership rule is expanded
in :doc:`nominal_ownership`.

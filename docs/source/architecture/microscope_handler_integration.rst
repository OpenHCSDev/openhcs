Microscope handler integration
==============================

ArrayPipe's ``DatasetSource`` is the nominal root for dataset-specific
behaviour. OpenHCS supplies the microscopy axis family and vendor/source
leaves. Concrete sources self-register under their ``source_name`` through
``AutoRegisterMeta`` and are loaded by domain package discovery.
``DatasetSourceChoice.open`` (on ``AutoDetectedSource`` or a concrete
``DatasetSource`` subclass, or via ``DatasetSourceChoice.named``) selects an
explicit source or performs ordered detection through ``DatasetSource.detection_order()``.

Owned declarations
------------------

A dataset source owns:

- its ``source_name`` identity, ``SourceSelectionRole``, and detection behaviour;
- filename parsing and ``metadata_handler_class``;
- virtual-workspace root and source projection;
- compatible storage backends;
- viewer metadata required for component-aware display.

The ``DatasetSource`` registry is the source of truth. Generic discovery,
compiler, and UI code iterate ``DatasetSource.__registry__.values()`` or
``DatasetSourceChoice.choices()``. Kernel modules must not maintain a copied
microscope list or import concrete domain/microscope packages to inspect names.

``DatasetSourceChoice.choices()`` yields ``AutoDetectedSource`` (``"auto"``)
followed by every registered ``DatasetSource`` class, and
``DatasetSourceChoices`` projects those same choices into configuration fields
such as ``PipelineConfig.dataset_source``. This keeps user-facing choices, agent
discovery, and runtime construction on one declaration set without a parallel
enum or orphaned entries.

``DatasetSourceChoice.open`` binds ``dataset_root`` uniformly after a registered
leaf is created. Leaf-specific initialisation belongs on that leaf's ``create``
hook; selection does not dispatch on concrete source names.

Source and compiler boundary
----------------------------

After initialisation, the dataset source supplies plate metadata and source
files to the source-workspace projection. The compiler uses that projection to
construct source universes, execution-axis values, main-flow dependencies, and
named source bindings. PolyStore owns the underlying references, virtual paths,
and backend I/O.

A source may use a decoder-owned metadata handler while discovering exact
source planes. Once it persists the canonical virtual workspace, its active
``metadata_handler`` becomes the workspace metadata owner
(``WorkspaceMetadataHandler`` in ArrayPipe). Consumers therefore read one
post-initialisation authority instead of conditionally combining raw store
coordinates with
projected workspace coordinates.

``MetadataHandler.component_value_set()`` returns one complete
``MetadataComponentValueSet`` keyed by the axes of the active ``AxisFamily``.
Metadata handlers implement that single projection; generic consumers
iterate the family instead of calling one handler method per concrete
axis. Viewer and serialized mappings receive string keys only at their explicit
boundary.

The persisted workspace records the source declaration that produced its
backing references. When ArrayPipe's ``WorkspaceDatasetSource`` reopens it, that
registered ``DatasetSource`` class re-registers its decoder backends together
with the plate-specific virtual-workspace backend via
``register_workspace_backends``. Replay therefore follows the original
declaration without reconstructing a configuration-dependent ingestion
instance. ``WorkspaceDatasetSource.create`` may also retain source bindings
when explicitly supplied; reopening is not a promise that every later bound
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
The task-oriented procedure and required tests are in
:doc:`../development/source_binding_extension`; the ownership rule is expanded
in :doc:`nominal_ownership`.

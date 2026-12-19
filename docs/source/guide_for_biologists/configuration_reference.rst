Configuration and inheritance
=============================

OpenHCS configuration is hierarchical. Global defaults can be overridden for a
plate/pipeline, and step-level nested configurations can override the relevant
parts again. The desktop forms show the same ObjectState-backed declarations
used by generated Python code.

.. openhcs-gallery:: global-configuration-editor

The mental model
----------------

There are three declaration scopes, followed by one resolution boundary:

.. code-block:: text

   GlobalPipelineConfig        concrete application/session defaults
              |
              v
   PipelineConfig              lazy per-pipeline overrides
              |
              v
   FunctionStep nested config  lazy per-step overrides
              |
              v
   ObjectState resolution at compile time
              |
              v
   resolved step declarations and typed compiled plans

.. openhcs-gallery:: ui-pipeline-configuration

``None`` in a lazy field normally means *inherit*, not *disable*. Enableable
configs have a separate ``enabled`` field; resetting a lazy field returns it to
inheritance. Compilation resolves the hierarchy once. Runtime workers consume
the resolved snapshots and plans and never reinterpret the live forms.

Scope precedence is only one axis. Config dataclass inheritance is the other:
it determines which related policies share a default. The filter-provenance
branches are:

.. code-block:: text

   PartitionFilterConfig                 pipeline execution domain
      |-- PathPlanningConfig        automatic output-plate persistence
      `-- StepPartitionFilterConfig      step-policy default
             |-- StepMaterializationConfig
             `-- StreamingDefaults
                    `-- registered Napari/Fiji streaming config

``StepMaterializationConfig`` also inherits ``PathPlanningConfig`` for path
fields. Its explicit filter-provenance branch is ``StepPartitionFilterConfig``;
the diagram above describes filter inheritance, not its complete MRO.

The broad pipeline ``partition_filter_config`` is applied before per-well contexts
compile, so it reduces image loading, memory use, and processing. Descendant
step policies inherit that selection unless explicitly narrowed. Sibling
overrides remain isolated: changing ``path_planning_config.partition_filter`` changes
automatic main-flow persistence, not viewer eligibility.

The root configuration dataclasses and their generated lazy counterparts are
the authority for names, types, defaults, enum values, and help text. Through
MCP, call ``openhcs_describe_config_schema`` for ``global``, ``pipeline``, or
``step``; the no-prefix response is the current top-level family map. The step
root is reflected from the config-bearing keyword-only parameters declared by
``AbstractStep`` rather than a copied list. Call the tool again with a returned
``path_prefix`` to retrieve that family's generated dotted nested paths, field
help, enum and registry values, inheritance markers, declaring type, default
origin, and nested-schema route without returning the entire field tree in one
response. For a live field in the running UI, call
``openhcs_ui_describe_object_state_field`` with its dotted ``field_path``; supply
``object_state_scope_id`` when that path is not unique. Its field summary
separates raw/resolved value previews, inheritance/provenance, dirty state, and
differences from the declared signature default. The structured help response
also includes accepted declaration-derived enum input strings; a member name is
used when its stored value is not itself a string. Ordinary parameter tooltips
are a separate display of the parameter's generated documentation.

Common groups
-------------

``GlobalPipelineConfig``
  Concrete application and execution-environment defaults: worker/process
  policy, results location, output auto-add behavior, and the concrete default
  instance of every nested config family.

``PipelineConfig``
  The inheritable pipeline form generated from the same config declarations.
  Its nested ``Lazy*Config`` values carry only pipeline overrides; omitted
  values resolve from the surrounding global/ObjectState scope.

Processing and callable data
~~~~~~~~~~~~~~~~~~~~~~~~~~~~

``ProcessingConfig``
  Step processing semantics: ``variable_components``, ``group_by``, and
  ``input_source``. Respectively, they own the assembled array axis,
  post-assembly partitioning, and the previous-step versus pipeline-start
  main-flow choice. A separately named source is declared through the callable's
  artifact inputs and step source bindings, not another ``input_source`` value.
  These controls are independent of source discovery, dtype conversion,
  persistence, and viewer display.

``SourceBindingsConfig`` and ``StepSourceBindingsConfig``
  Pipeline source declarations and named semantic inputs for a step.

``DtypeConfig``
  Native-output versus preserve-input dtype behavior for decorated callables.

Sources and execution shape
~~~~~~~~~~~~~~~~~~~~~~~~~~~

``SequentialProcessingConfig``
  Chooses plate-component combinations processed in order within each partition.
  Each combination gets a fresh execution context; its image caches and runtime
  store are cleared before the next combination. Returned observations have a
  separate retention policy, so this does not bound all retained result memory.
  It does not replace ``variable_components`` or ``group_by``.

``PartitionFilterConfig`` and ``StepPartitionFilterConfig``
  Reusable include/exclude selection for pipeline operations and individual
  steps. Step filtering changes which wells execute; it is not an image-source
  selector.

Storage, paths, and persistence
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

``VFSConfig`` and ``ZarrConfig``
  Read, intermediate, and persistent storage choices plus Zarr compression and
  chunking.

``TiffConfig``
  Optional lossless compression for disk-backed TIFF output, including saved
  main-flow images and named image artifacts. The default is uncompressed;
  enabling ``DEFLATE`` does not affect Zarr, other file formats, or viewer
  streaming. The codec and level are resolved with the pipeline configuration
  before execution.

``PathPlanningConfig``
  Output workspace/root placement, directory naming, and which processed wells
  seed the automatic main-flow output plate. In the default include mode,
  ``partition_filter=0`` keeps that automatic output runtime-only; in exclude
  mode, zero excludes nothing. It does not disable explicitly requested step
  checkpoints or named-artifact materialization. Compiled plan inspection
  includes ``main_flow_axis_persistence_enabled`` in each returned step summary,
  so that summary's effective scope is visible before execution rather than
  inferred from the output plate. Inspection is bounded and reports how many
  axes and steps it omitted.

``StepMaterializationConfig``
  Explicit per-step persistent copy of that step's ordinary main-flow result.
  Intermediate runtime flow is separate and does not imply a saved result. Its
  path and well-filter behavior compose through the owning config inheritance
  hierarchy. It does not mean "persist every named artifact".

Named artifact materialization
  Callable artifact outputs enter typed runtime dataflow independently of
  persistence. Explicit or compiler-added artifact materialization plus the
  compiled runtime-artifact materialization plan decides whether named images,
  labels, measurements, tables, or files persist. Inspect the compiled artifact
  plan rather than inferring persistence from a return value or filename.

``CompilationDebugConfig``
  Optional compiler-diagnostic bundle output. It is for debugging compilation,
  not normal result materialization.

Viewers
~~~~~~~

``StreamingDefaults``
  Shared viewer enablement, well filtering, persistence, host and listen host,
  and transport behavior.

``NapariStreamingConfig`` and ``FijiStreamingConfig``
  Per-step streaming plus viewer-specific display configuration and ports.
  ``NapariDisplayConfig`` and ``FijiDisplayConfig`` provide inherited display
  defaults. Supported viewer config families come from the
  ``StreamingConfig`` registry; generic code does not maintain a viewer-name
  table. To display one exact step, leave viewer enablement false at broader
  scopes and override ``enabled=True`` only on that step's selected viewer
  config, optionally with a bounded ``partition_filter`` and ``persistent=True``;
  then compile again.

Viewer-specific fields remain part of the typed configuration even when the
configuration form hides them. ``StreamingConfig`` declares those sections
hidden; the shared ``StreamingDefaults`` section remains a separate policy.
For a per-step viewer override, use the Step Editor's **Code** button to edit the
step's typed configuration, apply the document, and compile again. Hidden fields
still inherit and resolve through ObjectState; absence from the form does not
disable them.

.. openhcs-gallery:: ui-step-settings-editor

The **Function Pattern** tab reveals the selected callable's typed parameters
within the owning step. Nested function values participate in the same
ObjectState inheritance and saved-state workflow as the surrounding step.

.. openhcs-gallery:: ui-function-configuration

Post-run analysis and metadata
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

``AnalysisConsolidationConfig``
  Optional post-plate consolidation, including MetaXpress-style formatting,
  included extensions, exclude patterns, and output filenames.

``PlateMetadataConfig``
  Plate identity and acquisition metadata used by compatible consolidated
  outputs.

The standalone ``ExperimentalAnalysisEngine`` accepts an
``ExperimentalAnalysisConfig`` directly. That engine is not part of pipeline
execution, so these options are intentionally absent from Global Configuration.

How scopes interact
-------------------

Pipeline-level nested configs provide defaults for every step. A
``FunctionStep`` can override the step-relevant families: processing, dtype,
named sources, step well filtering, materialization, shared streaming defaults,
and Napari/Fiji streaming. Root-only execution and post-run settings stay on
``GlobalPipelineConfig`` or ``PipelineConfig``.

Use reviewed Python when several related fields must change together. A config
document contains one typed config object. A pipeline document requires
``pipeline_steps`` and resolves an omitted ``pipeline_config`` as
``PipelineConfig()``. In a running desktop session, apply the relevant UI-owned
code document so the visible ObjectState, snapshots, and revision tokens remain
authoritative.

How inheritance behaves
-----------------------

An inherited field is resolved once when the pipeline compiles. A later global
or UI edit does not mutate already compiled contexts; compile again to apply the
new declaration. The form preview and provenance controls show where a value is
coming from when a nested setting inherits.

For exact fields and defaults, use :doc:`../reference/configuration`, the
tooltips generated from the current dataclasses, ObjectState field help, or
``openhcs_describe_config_schema`` for the installed version. Do not copy an
old field list into a prompt. See :doc:`../concepts/pipelines_and_steps`,
:doc:`image_sources`, :doc:`../user_guide/dtype_conversion`, and
:doc:`../architecture/code_ui_interconversion`.

Analysis consolidation system
=============================

Analysis consolidation is a post-plate operation over materialised tabular
artifacts. It is separate from callable execution and does not reopen an output
path to rediscover content already recorded by the runtime.

``AnalysisConsolidationConfig`` and ``PlateMetadataConfig`` are microscopy
configuration sections bound at compile time into ``AnalysisConsolidationHook``,
an OpenHCS leaf of ArrayPipe's registered ``PostExecuteHook`` family. During
execution,
``AnalysisConsolidationHook.observe_saved_outputs`` projects the exact CSV
content directly from each writer's already-saved persistent ``Output``
instances without re-rendering artifacts, while ``observe_reused_outputs`` reads
exact historical CSV text for explicitly reused debug outputs. After a compiled
plate finishes successfully, ``PostExecuteHook.combine_all`` groups those
observations by materialisation directory and ``AnalysisConsolidationHook.run``
delegates to ``consolidate_runtime_analysis_table_output_groups``. Each
directory retains its compiled persistent destination. Consolidation therefore
neither scans a results directory nor treats a virtual backend address as a host
file.

Saved and reused output paths are filtered by
``analysis_file_path_is_included`` before their content is requested. For an
included saved output, ``Output.require_text_content()`` returns its retained
text; for an included reused output, the FileManager loads its historical text
from the selected backend. Excluded outputs trigger neither text operation.
The resulting content iterator remains lazy: disabled consolidation or
``TerminalMaterializationSpec`` leaves it unconsumed. An included saved output
that is not declared as text still fails explicitly. No writer is re-run.

The generic consolidation layer reads ``AnalysisTableSource`` values and writes
through an ``AnalysisSummaryWriter`` ABC. Local desktop consolidation uses a
filesystem writer. Compiled execution uses a FileManager writer bound to the
exact persistent backend and obtains save context through that backend's
``DataSink`` declaration. Per-result summaries use their owning step's storage
context, including step-specific output subdirectories. When more than one
result group produces a summary, their global table is merged in memory and
written beneath the compiled output plate root using the shared main-flow
storage context.

Ownership
---------

- callable or module declarations own artifact production semantics;
- the compiler owns artifact satisfaction and materialisation plans;
- the runtime records typed addresses and values produced by the exact
  execution;
- each ``DataSink`` owns contextual persistence arguments for its backend;
- the consolidation layer owns well extraction, exclusions, merging, summary
  rendering, and summary filenames.

Compiled consolidation never infers missing artifacts from step names and does
not mutate compiled plans. A source or destination failure is reported as a plate
execution failure rather than logged and discarded.

The desktop plate viewer's **Consolidate Results** action uses the same summary
functions with a filesystem writer. It discovers matching files in the selected
plate's metadata-declared results directories. Its global-summary path is rooted
at that selected plate, unlike the compiled hook's output-root binding.

See :doc:`artifact_contract_system` and
:doc:`../user_guide/analysis_consolidation`.

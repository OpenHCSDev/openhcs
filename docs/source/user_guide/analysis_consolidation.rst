Analysis consolidation
======================

OpenHCS can consolidate tabular analysis artifacts after plate execution or as
an explicit desktop task.

From the desktop application, use **Tools > Analysis Consolidation** to:

- consolidate a results directory;
- merge MetaXpress-style summaries;
- concatenate summaries while preserving headers;
- run configured experimental analysis.

The **Run Experimental Analysis** action selects a directory rather than
individual files and creates an engine with the default
``ExperimentalAnalysisConfig``. That directory must contain ``config.xlsx`` and
``metaxpress_style_summary.csv``. A successful run writes
``compiled_results_normalized.xlsx``, ``compiled_results_raw.xlsx``, and a
conditionally formatted ``heatmaps.xlsx`` plate-grid workbook beside them. The
workbook contract is documented in
:doc:`../reference/experimental_config_syntax`.

Automatic post-plate consolidation is controlled by
``AnalysisConsolidationConfig`` on the pipeline. It selects whether
consolidation is enabled, MetaXpress-style formatting, file extensions,
filename exclusions, and output names. This automatic route consumes
materialized analysis artifacts through a post-execution hook after successful
execution; it is not an image-processing ``FunctionStep`` and does not
reconstruct compiler state.

For automatic consolidation, the configured file filters run before text
extraction for both saved and reused outputs. An included output must still
supply text table content; filtering does not convert a non-text export into a
table. Review the exact materialization boundary in
:doc:`../architecture/analysis_consolidation_system` when combining tables with
other output kinds.

Keep analysis tables as explicit materialized outputs. Automatic consolidation
uses their compiled output plans and execution records, including recorded well
identities rather than well names inferred from filenames. Results-directory
groups with no included records are skipped. Each group that is consolidated
successfully receives its own summary; when at least two summaries have been
written, their well rows are merged into a summary at the output plate root. A failed group or
plate-wide summary causes the automatic hook to report an error.

Manual desktop consolidation reads matching files directly in the directory you
select, not its subdirectories. The manual summary-merge action stacks readable
plate-summary rows and saves a plain CSV, rather than joining wells across
plates. Header-preserving concatenation copies the selected files' complete
text, including their headers. See
:doc:`../architecture/analysis_consolidation_system`.

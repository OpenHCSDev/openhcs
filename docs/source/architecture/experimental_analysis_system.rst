Experimental analysis system
============================

Experimental analysis is a standalone post-processing workflow over a
materialised measurement summary and an experimental layout workbook. It joins
measurements to plate annotations, optionally applies control-based
normalisation, and emits analysis tables and visual summaries. This declared
workflow is separate from pipeline compilation and execution.

Current ownership
-----------------

``ExperimentalAnalysisConfig`` (in ``openhcs.domains.microscopy.config``) owns
the standalone engine options and all five filenames used by the directory
workflow. It is deliberately not a global or pipeline configuration.
``ExperimentalAnalysisEngine`` owns format selection and orchestration; its
``run_directory`` projection derives every input and output path from that
configuration. The desktop action constructs the engine with its default
configuration and calls the same ``run_directory`` boundary rather than
restating those filenames or calling the lower-level analysis helpers directly.

``NormalizationMethod`` owns the fold-change, control z-score, and
percentage-of-control leaf calculations. In the default well-averaging mode,
the shared analysis module retains the original replicate keys and uses them to
select control references. Per-well mode independently numbers wells, so those
keys can lose their original control association; see the limitations below.

``ExperimentalResultFormatStrategy`` subclasses own the CX5 (``EDDU_CX5``) and
MetaXpress (``EDDU_metaxpress``) result readers,
registered by ``scope_name`` and selected from the workbook's ``Scope``
declaration via ``ExperimentalResultFormatStrategy.for_scope``. This family
lives with the standalone engine in
``openhcs.processing.backends.experimental_analysis.unified_analysis_engine``;
it is distinct from analysis-consolidation strategies. The same module owns
layout parsing, exclusion projection, and table/plate-grid export.

The main results workbook uses the optional normalisation result. Optional raw
tables use the pre-normalisation experiment values; heatmaps use raw per-plate
values after their own exclusion projection.

Current identity limitations
----------------------------

Condition/control exclusions and heatmap exclusions do not retain the same
identity. Condition and control filtering compares uppercased well names within
a replicate and discards the exclusion's plate-group identifier. Excluding
``A01`` in one group can therefore remove ``A01`` from other groups in that
replicate. Heatmap projection instead selects the declared plate group and
removes the well by its literal key.

Per-well mode also renames wells ``N1``, ``N2``, and so on across the original
replicates within each condition. When controls are configured, normalisation
still selects references using those new labels against the original
replicate keys. A row can consequently select another replicate's controls or
have no control reference, producing missing normalised values. Do not
interpret this mode as preserving biological-replicate control identity.
When parsed control positions are absent (``None``), the engine returns the
unnormalised values instead.

Pipeline boundary
-----------------

This layer runs after image processing. It does not define pipeline axes,
``group_by`` behaviour, callable locality, or artifact satisfaction. Those
remain compiler and runtime concepts. Its input is a stable materialised table
so the statistical transformation can be reproduced and audited.

See :doc:`analysis_consolidation_system` and
:doc:`../user_guide/experimental_layouts`.

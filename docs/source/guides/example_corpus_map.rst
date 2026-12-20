OpenHCS Example Corpus Map
==========================

Use this page when an agent needs practical starting material for a scientist
or imaging expert. The repository contains CellProfiler recipes, native OpenHCS
examples, benchmark material, and documentation. The knowledge-package
projection selects manifest-declared documentation and native ``.cppipe``
sources; dataset images and native reference outputs remain external inputs,
not part of that recipe resource closure. Find the closest source-backed example, then check its inputs
and validation scope.

CellProfiler Pipeline Corpus
----------------------------

The repository includes several CellProfiler-oriented sources that can anchor a
conversation with a domain expert:

* ``benchmark/cellprofiler_pipelines/`` contains in-tree ``.cppipe`` fixtures,
  not a parallel checked-in set of converted OpenHCS Python scripts. Use the
  current recipe manifest to identify a case's actual upstream source.
* ``benchmark/native_refs/official30_scoped_rows/`` contains local archived
  native-reference variants, including scoped subsets. Inspect each retained
  run's scope and receipts before using it as parity evidence; these trees are
  not the portable manifest's input contract or installed recipe resources.
* ``docs/pics/examples/`` is a repository illustration location, not the
  manifest-selected input dataset or a parity receipt.
* ``local/muecs_cp/`` may contain local CellProfiler pipeline sequences in
  developer checkouts. Treat local paths as optional evidence, not a portable
  public contract.

Use existing CellProfiler pipelines to identify the requested biological
operation, module order, measurements, and outputs. That upstream description
is not proof that conversion preserves every setting or result. Compare the
current imported declarations and case-specific parity evidence before making
a preservation claim. Use the conversion, artifact-plan, runtime, inventory,
and viewer capabilities exposed by the current checkout.

CellProfiler To OpenHCS Translation
-----------------------------------

CellProfiler's named images, objects, measurements, module order, and export
modules are useful starting vocabulary. The importer maps supported
declarations into OpenHCS source bindings, ``FunctionStep`` declarations,
artifact contracts, runtime values, and materialization plans.

Use this translation map while reading examples:

* Supported executable CellProfiler modules lower into ordinary OpenHCS
  ``FunctionStep`` declarations backed by functions and runtime adapters.
  Lowering can group compatible module runs; it is not a one-module/one-step
  identity. Unsupported module or setting declarations can fail conversion.
* CellProfiler setup modules such as ``Images``, ``Metadata``, and
  ``NamesAndTypes`` contribute source filters, metadata rules, and named source
  bindings rather than ordinary processing steps.
* CellProfiler image/object/measurement names become OpenHCS semantic artifact
  contracts and runtime values.
* CellProfiler ``SaveImages``, ``ExportToSpreadsheet``, and
  ``ExportToDatabase`` become explicit executable steps. The dataset-scoped
  spreadsheet/database exporters consume runtime artifact batches and declare
  file bundles.

For the implementation boundary, use MCP architecture topic
``cellprofiler_translation``. For current authoring, use the
``authoring-context`` capability command or its catalog-advertised MCP tool,
then verify with artifact-plan, runtime, inventory, and viewer inspection tools.

Native OpenHCS Examples
-----------------------

The checked-in MFD preset authority is
``openhcs/processing/presets/mfd_specs.py``. It owns the
``MfdPresetDefinition`` variant declarations, shared step templates,
materializers, and ``build_mfd_preset``. These four small modules are current
materialization wrappers over that authority:

* ``openhcs/processing/presets/pipelines/10x_mfd_crop_analyze.py``
* ``openhcs/processing/presets/pipelines/10x_mfd_crop_analyze_dapi-fitc-cy5.py``
* ``openhcs/processing/presets/pipelines/10x_mfd_stitch_ashlar_cpu.py``
* ``openhcs/processing/presets/pipelines/10x_mfd_stitch_gpu.py``

The crop variants declare
``templates/mfd_96_sobel_10x_whole_device.tif`` as a dataset-relative
``DatasetInputFile`` argument. Supply the matching template under the plate
root before compilation, or edit the declaration for a different plate layout.
Inspect the compiled argument when adapting the example.

For loose Opera Phenix TIFF exports without the plate ``Index.xml``, use
``openhcs/processing/presets/pipelines/loose_operaphenix_neurite_outgrowth.py``.
It is a parameterized CellProfiler-backed example with exact configured
Hoechst, optional MAP2, and SMI312 source identities and a one-well filter. It
declares the following outputs and checkpoints for review:

* neuronal body labels from MAP2 when supplied, otherwise the SMI312 signal;
* SMI312 signal, foreground, and skeleton checkpoints;
* a per-neuron skeleton/topology measurement step;
* a ``UnifiedNeurons`` secondary-object label step for reviewing body/outgrowth
  association; and
* an explicit spreadsheet-export step.

The compact counterpart,
``openhcs/processing/presets/pipelines/loose_operaphenix_neurite_outgrowth_metaxpress.py``,
uses the same source/configuration owner and exposes the analysis as one
MetaXpress-style ``FunctionStep``. Its callable delegates to the CellProfiler
neurite engine, which publishes a unified mask assembled from body labels and
owned outgrowth labels. MetaXpress-style controls are not a claim of equivalence
to the vendor's segmentation or of biological acceptance.

Review the actual unified labels and per-seed table alongside the intermediate
checkpoints; their declaration is not a scientific acceptance result. The
compact callable uses physical-unit settings: provide the copied TIFFs' source
voxel spacing rather than treating the default uncalibrated input as measured
micrometer metadata. A complete Opera Phenix plate with ``Index.xml`` should
use its native microscope handler rather than this exact-file SourceBindings
example.

The MCP knowledge renderer derives a ``Native Example Source Index`` from the
Python paths declared in this section, so agents can inspect owning source and
thin wrappers without copying preset names or implementation into this page.

The larger, source-backed current corpus is
``openhcs_official30_benchmark_recipes``. Its thirty cases each have an
``OpenHCS Python`` section converted lazily through the public CellProfiler
importer. Use the returned section ID rather than constructing one from a case
name. Request that exact source section with
``max_chars=50000``, then check its errors and ``truncated`` flag before treating
the response as complete. Missing sources and failed conversion are reported
as errors; a catalog entry alone does not supply executable Python.

Treat these as source-backed benchmark recipes, not unconditional validation
or runnable-input guarantees. For a matching case, inspect its native
CellProfiler reference, converted OpenHCS declarations, input/channel
assumptions, settings, and available case-specific parity evidence. Parity
validates the compared outputs within that benchmark's source and measurement
scope. It does not establish
biological acceptance for a new assay: review its raw pixels and output overlay
at matched coordinates, then preserve that new validation and any failures
before promoting an adapted recipe. The portable acceptance boundary and
required parity receipts are described in
:doc:`../architecture/measurement_equivalence_system` and
``benchmark/manifests/README.md``; do not infer a particular case passed from
its presence in the recipe catalogue alone.

Other benchmark and preset scripts can be migration or backend evidence.
Before using one as a current API example, compare its imports and public
declaration shape with the current owners. A filename or passing historical
test alone does not establish that comparison. See :doc:`../getting_started/getting_started` and
:doc:`../concepts/function_patterns` for the supported declaration and callable
patterns.

Operator Workflow
-----------------

When a scientist says "I have a folder of images, help me set this up", use the
examples as a retrieval and validation ladder:

1. Identify the source family: microscope layout, OMERO, Bio-Formats, native
   OpenHCS layout, or existing CellProfiler project.
2. Search the example corpus for the closest biological task: nuclei
   segmentation, illumination correction, colocalization, translocation,
   quality control, neurite outgrowth, worm analysis, wound healing, or
   CellProfiler-style measurement export.
3. Use CellProfiler examples to understand task semantics and expected outputs.
4. Retrieve the closest Official30 ``OpenHCS Python`` section to inspect the
   current imported declarations; use the typed MFD authority when that preset
   family is the match.
5. Build the smallest useful subset pipeline and inspect the artifact plan
   before running the full plate.
6. Validate outputs through structured status and viewer tools before relying on
   screenshots or subjective visual inspection.

MCP Search Terms
----------------

These searches should lead an agent to examples before it concludes that the
workflow needs to be invented from scratch:

``CellProfiler examples``, ``CellProfiler cppipe``, ``ExampleHuman``,
``ExampleFly``, ``official30``, ``OpenHCS Python``,
``native CellProfiler reference``, ``native OpenHCS examples``,
``benchmark recipes``, ``MFD preset``,
``current examples``, ``complete examples``, ``nuclei segmentation``,
``illumination correction``, ``colocalization``, ``translocation``,
``quality control``, ``neurite outgrowth``.

Live Data Inspection
--------------------

Examples are semantic starting points, not substitutes for inspecting the
scientist's actual plate. Before authoring or running a pipeline, use the
``inspect-dataset`` and ``query-dataset-files`` capability commands for explicit
dataset roots. With a connected desktop and exactly one dataset-manager row
selected, use ``selected-dataset-images`` and ``selected-dataset-files``.
These are command names; discover their application-qualified tool names in
the current MCP catalog.

Read the returned handler diagnostics, component metadata, bounded file
records, warnings, and errors rather than assuming every source exposes every
microscopy axis. Dataset contents remain read-only, but inspection may prepare
a reader runtime or write its runtime cache.

Selected-row review can target ``selected``, ``source``, or ``output``.
``source`` uses a related source root when supplied and otherwise the selected
root; ``output`` needs a declared output root. A failed selection or missing
output relationship is an error, not permission to inspect another row. Use
these inventories to check an example's input layout before relying on artifact
plans, viewer streaming, or measurement summaries.

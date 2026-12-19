OpenHCS Example Corpus Map
==========================

Use this page when an agent needs practical starting material for a scientist
or imaging expert. OpenHCS already ships CellProfiler examples, native OpenHCS
examples, benchmark fixtures, and production-oriented docs. The agent-facing
task is to find and apply them, not to assume the project lacks examples.

CellProfiler Pipeline Corpus
----------------------------

The repository includes several CellProfiler-oriented sources that can anchor a
conversation with a domain expert:

* ``benchmark/cellprofiler_pipelines/`` contains the in-tree ``.cppipe``
  fixtures used by the current benchmark adapter. It does not contain a
  parallel checked-in set of converted OpenHCS Python scripts.
* ``benchmark/native_refs/official30_scoped_rows/`` contains thirty scoped
  native CellProfiler reference runs. These include CellProfiler tutorials,
  example pipelines, sample image subsets, native outputs, and
  ``native_cellprofiler_headless/*.cppipe`` files.
* ``docs/pics/examples/`` contains captured CellProfiler example-page material
  and representative images for published example workflows.
* ``local/muecs_cp/`` may contain local CellProfiler pipeline sequences in
  developer checkouts. Treat local paths as optional evidence, not a portable
  public contract.

Treat existing CellProfiler pipelines as first-choice semantic evidence. They
describe the biological operation, module order, measurements, and expected
artifacts that OpenHCS preserves through compiler/runtime compatibility. A
missing high-level MCP shortcut should not be interpreted as missing
CellProfiler compatibility; use the current conversion, artifact-plan, runtime,
inventory, and viewer tools exposed by the checkout.

CellProfiler To OpenHCS Translation
-----------------------------------

Agents should assume CellProfiler knowledge is directly useful in OpenHCS. A
CellProfiler pipeline's named images, objects, measurements, module order, and
export modules describe the semantic workflow that OpenHCS compiles into its
own source bindings, ``FunctionStep`` declarations, artifact contracts, runtime
values, and materialized outputs.

Use this translation map while reading examples:

* CellProfiler modules become OpenHCS ``FunctionStep`` declarations backed by
  absorbed or native functions and runtime adapters.
* CellProfiler setup modules such as ``Images``, ``Metadata``, and
  ``NamesAndTypes`` become typed source bindings and virtual-workspace names.
* CellProfiler image/object/measurement names become OpenHCS semantic artifact
  contracts and runtime values.
* CellProfiler ``SaveImages``, ``ExportToSpreadsheet``, and
  ``ExportToDatabase`` become explicit executable steps. Plate-wide exporters
  consume merged typed runtime observations and emit declared file bundles.

For the implementation boundary, use MCP architecture topic
``cellprofiler_translation``. For current authoring, use
``openhcs_get_authoring_context`` and then verify with artifact-plan, runtime,
inventory, and viewer inspection tools.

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

The crop variants author
``templates/mfd_96_sobel_10x_whole_device.tif`` as a plate-relative input.
Compilation resolves that path against each plate directory, independently of
the process working directory. Place the matching template at that location or
edit the relative path in the declaration for a different plate layout.

For loose Opera Phenix TIFF exports without the plate ``Index.xml``, use
``openhcs/processing/presets/pipelines/loose_operaphenix_neurite_outgrowth.py``.
It is a parameterized CellProfiler-backed example that reconstructs exact
Hoechst, MAP2, and SMI312 source identities, bounds loading to one well, and
produces all of the following review evidence:

* MAP2 neuronal seed/body labels;
* SMI312 signal, foreground, and skeleton checkpoints;
* per-seed neurite length, trunk, non-trunk branch, and branch-end measurements;
* one unified neuron label result in which each body and its assigned neurites
  share an object identity, from which the viewer derives a stable color; and
* a schema-bearing spreadsheet export.

The compact counterpart,
``openhcs/processing/presets/pipelines/loose_operaphenix_neurite_outgrowth_metaxpress.py``,
queries the same source/configuration owner and exposes the analysis as one
MetaXpress-style ``FunctionStep`` backed by the same CellProfiler-compatible
segmentation and skeleton leaves.

The intermediate layers diagnose the workflow; the unified neuron labels and
per-seed table are the final result a user needs to review. A complete Opera
Phenix plate with ``Index.xml`` should use its native microscope handler rather
than this exact-file SourceBindings example.

The MCP knowledge renderer derives a ``Native Example Source Index`` from the
Python paths declared in this section, so agents can inspect owning source and
thin wrappers without copying preset names or implementation into this page.

The larger, source-backed current corpus is
``openhcs_official30_benchmark_recipes``. Its thirty
``<case>-openhcs-python`` sections are converted lazily through the public
CellProfiler importer. Request source sections with ``max_chars=50000``; many
complete recipes are larger than the default bounded response.

Treat these as first-class validated benchmark examples, not arbitrary runnable
snippets. For a matching case, inspect its native CellProfiler reference,
converted OpenHCS declarations, input/channel assumptions, settings, and the
available case-specific parity evidence. Parity validates the compared outputs
within that benchmark's source and measurement scope. It does not establish
biological acceptance for a new assay: review its raw pixels and output overlay
at matched coordinates, then preserve that new validation and any failures
before promoting an adapted recipe. The portable acceptance boundary and
required parity receipts are described in
:doc:`../architecture/measurement_equivalence_system` and
``benchmark/manifests/README.md``; do not infer a particular case passed from
its presence in the recipe catalogue alone.

Other scripts under the benchmark and preset-pipeline trees can still be useful
migration or backend evidence. They are not current API
examples unless a current test explicitly validates their imports and public
declaration shape. See :doc:`../getting_started/getting_started` and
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
scientist's actual plate. Before authoring or running a pipeline, use
``inspect-dataset`` and ``query-dataset-files`` for explicit plate roots, or
``selected-dataset-images`` and ``selected-dataset-files`` when the Plate Manager is
open and a single row is selected. These tools report discovered wells, sites,
channels, Z planes, timepoints, files, virtual paths, source paths, handler
confidence, and warnings.

For UI-owned work, selected-plate review tools can target the selected, source,
or output plate row. Use those live inventories to validate whether an example
pipeline matches the user's data layout before relying on artifact plans,
viewer streaming, or measurement summaries.

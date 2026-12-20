Domain Expert Onboarding
========================

Use this page when a scientist or imaging expert asks whether OpenHCS fits a
high-content microscopy workflow and what to try first.

When OpenHCS Fits
-----------------

OpenHCS is a good fit when the work is organized around microscopy plates,
wells, sites or fields of view, fluorescence channels, Z planes, or timepoints,
and the goal is a reproducible image-analysis pipeline rather than a one-off
manual viewer session.

It is especially useful for:

* high-content screening experiments with many wells or many images;
* plate-based fluorescence microscopy with multiple channels;
* workflows that need preprocessing, illumination correction, segmentation,
  cell counting, morphology, intensity measurement, or neurite-style analysis;
* workflows authored through the same public pipeline declarations in the GUI
  and Python;
* workflows that need configurable parallel execution, declared CPU/GPU
  backends, zarr storage, or optional Napari/Fiji visualization.

OpenHCS is usually not the first tool for purely manual inspection, one
single-image notebook experiment, or a workflow where the plate layout and
image metadata cannot be described.

First Questions To Ask
----------------------

Before building a pipeline, collect these facts from the experiment:

* What is the plate root directory or OMERO source?
* Which acquisition system and source interface are involved: for example,
  ImageXpress or Opera Phenix files, an OMERO server, a Bio-Formats reader, or
  the native OpenHCS layout?
* How are wells, sites, fluorescence channels, Z planes, and timepoints encoded
  in filenames or metadata?
* Which channels correspond to biology, such as DAPI nuclei, GFP neurites,
  RFP marker intensity, or brightfield reference images?
* Which output is needed first: processed images, segmentation masks, ROI zip
  files, CSV/JSON measurements, or a quick visualization check?
* Can the first test use one or two wells from a representative subset instead
  of the full screen?

First Workflow
--------------

Start with a small representative plate subset. Running it performs the
analysis and can write outputs; choose its output location before starting.
Bound the pipeline's execution well filter for the first run. A viewer-only
filter does not reduce the images processed.

1. Confirm the plate root and microscope/source type.
2. Confirm that OpenHCS can discover wells, sites, channels, Z planes, and
   timepoints from the data.
3. Build the smallest useful pipeline:

   * normalize or correct illumination;
   * optionally smooth or filter;
   * segment nuclei/cells or run the first biological measurement;
   * materialize outputs only where they are useful for inspection.

4. Compile the bounded workflow, then inspect its available artifact plan
   before running the full screen.
5. Run one or two wells, inspect images and measurements, then scale up.

The pipeline concepts to read next are:

* :doc:`../guides/example_corpus_map` for existing CellProfiler pipelines,
  native OpenHCS examples, benchmark references, preset pipelines, and
  production example docs;
* :doc:`../concepts/data_dimensions` for plate, well, site, channel, Z, and
  timepoint grouping;
* :doc:`../concepts/pipelines_and_steps` for ``PipelineConfig``, ordered
  ``FunctionStep`` declarations, and compilation;
* :doc:`../concepts/function_patterns` for channel-specific routing;
* :doc:`../concepts/function_library` for segmentation, preprocessing, and
  measurement functions;
* :doc:`../user_guide/real_time_visualization` for Napari and Fiji streaming;
* :doc:`../user_guide/experimental_layouts` for well-to-condition mapping.

Agent And MCP Path
------------------

Follow the first MCP session sequence in
:doc:`../architecture/quick_start`. Its built-in operating guides choose the
next task route and point to current capabilities, schemas and source-backed
examples. Reuse the matching guide when resuming work or moving from authoring
to execution and result review.

Choose UI-visible or headless ownership before creating a pipeline. When the
scientist should see or continue editing the work in the desktop, use tools
that explicitly own its UI state. Treat headless drafts and jobs as separate
workflow state; confirm the UI-owned state surface before expecting the work in
Plate Manager. Discover the capabilities exposed by the current profile before
following a guide, and validate a representative bounded run before scaling up.

CellProfiler Mental Model
-------------------------

If the scientist or agent already knows CellProfiler, start there. For
supported modules, the importer maps ordered processing modules, named images,
named objects, measurements, and exports into OpenHCS source bindings,
``FunctionStep`` declarations, artifact contracts, runtime values, and
materialization. These declaration mappings do not establish numerical or
biological equivalence between engines; define the required comparison before
validating results on your data.

The translation is:

* Supported executable CellProfiler modules lower to ordinary OpenHCS
  ``FunctionStep`` declarations whose public callables remain visible to the
  GUI and code transport.
* CellProfiler ``Images``, ``Metadata``, and ``NamesAndTypes`` setup maps to
  OpenHCS source bindings, metadata rules, and virtual workspace projections.
* CellProfiler image names map to semantic source bindings or runtime image
  inputs.
* CellProfiler object names map to object-label runtime values or artifact
  contracts.
* CellProfiler measurement modules declare measurement artifacts and typed
  runtime values through their callable/module contracts.
* CellProfiler ``SaveImages`` and export modules become explicit steps;
  plate-wide exporters declare plate execution scope and materialized outputs
  directly.

Use CellProfiler examples to understand biological intent, module order, named
images/objects, measurements, and expected artifacts. Then compile and validate
the OpenHCS projection with artifact-plan, runtime, inventory, and viewer tools.
Over MCP, ``openhcs_explain_architecture`` with topic
``cellprofiler_translation`` provides the detailed internal map.

CellProfiler And Existing Pipelines
-----------------------------------

If the scientist already has a CellProfiler pipeline, treat it as valuable
semantic evidence. Check that its required modules and settings have a
supported OpenHCS projection.

OpenHCS reports modules that require unsupported interactive desktop input
rather than silently omitting them. Replace such a step with an approved
noninteractive alternative, or remove it only after confirming that its
scientific role is unnecessary. Removing a step changes the analysis, not just
the import procedure.

Do not start from a blank slate. The source-backed Official30 knowledge document
maps thirty CellProfiler recipes to lazily generated public OpenHCS declarations.
Search by biological task, ``official30``, and ``OpenHCS Python``; request the
matching source section with ``max_chars=50_000``. Check returned errors and the
``truncated`` flag before using its content; choose a narrower section when
necessary. The typed MFD preset definitions provide named native builders. Use
:doc:`../guides/example_corpus_map` to choose the closest documented workflow and
to distinguish current examples from older migration/reference scripts.

For a reviewed comparison run, maintainers can use the packaged
``openhcs-benchmark`` command. An agent using the expert ``full`` MCP surface
can inspect the receipt, progress, rerun invocation, and structured artifacts
of an existing readable run directory or request a bounded report of its
typed observations. Those routes are read-only and do not start, resume,
cancel, or establish the scientific validity of a run.

Practical Search Terms
----------------------

These terms should lead an agent to the right knowledge-base area:

``microscopy``, ``high-content``, ``screen``, ``plate layout``, ``plate root``,
``well``, ``site``, ``field``, ``channel``, ``fluorescence``, ``Z plane``,
``timepoint``, ``segmentation``, ``cell counting``, ``measurement``,
``getting started``, ``FunctionStep``, ``variable components``, ``group_by``,
``Napari``, ``Fiji``, ``zarr``, ``CellProfiler``, ``CellProfiler examples``,
``cppipe``, ``official30``, ``OpenHCS Python``, ``native OpenHCS examples``,
``MFD preset``.

---
bibliography: ../openhcs_references.json
csl: ../styles/elsevier-vancouver.csl
reference-section-title: References
link-citations: true
link-bibliography: true
---

# OpenHCS supplementary material

Additional methods, figures, tables and data packages describe pipeline execution, cross-platform reliability checks, processing times and autonomous analysis evaluation. Supplementary Data 1–5 retain the measurements, agent instructions, final pipelines and source definitions.

## Supplementary Figure 1. Diagram of pipeline grouping, stacking and compilation {#supplementary-figure-1.-pipeline-preparation-and-execution}

![Array grouping, named results, scheduling and preparation.](../figures/slas/supp_workflow_infrastructure.png){width=6.5in}

::: {custom-style="ImageCaption"}
**Supplementary Figure 1. Diagram of pipeline grouping, stacking and compilation.** **(I, A)** Schematic of image stacking along the site axis for stitching (with tile coordinates) or along the Z axis for volumetric processing while non-stacked acquisition coordinates remain fixed. **(I, B)** Assignment of distinct processing-function chains to separate channel groups. **(I, C)** Passing named object detections from segmentation steps to downstream measurement steps. **(I, D)** Sequential execution across timepoints and parallel assignment across wells. **(II)** Structure of the compiled execution bundle containing frozen processing plans, prepared functions and worker assignments. Corresponding editing and runtime components are shown in Figures 1–2.
:::

## Supplementary Figure 2. Quantification of multi-worker execution scaling in OpenHCS {#supplementary-figure-2.-processing-speed-with-additional-workers}

![Measured OpenHCS execution scaling at a fixed twelve-sample workload.](../figures/slas/submission_benchmark_schedule.png){width=6.5in}

::: {custom-style="ImageCaption"}
**Supplementary Figure 2. Quantification of multi-worker execution scaling in OpenHCS.** Ratio of measured one-worker execution time to measured execution time with one, two, three or four OpenHCS workers across twelve copies of one source sample for each of 30 workflows, shown for processing time alone. Each dot represents one workflow, horizontal black lines mark medians, the dashed line marks equal runtime, and numerical labels give minimum, median and maximum scaling ratios. Timing procedures are described in Methods: Performance measurement.
:::

## Supplementary Figure 3. Orthogonal volumetric views and matched residual segmentation error regions {#supplementary-figure-3.-segmentation-errors-in-matched-image-regions}

![Orthogonal nuclear localization, retinal borders and unsupported cell-body growth.](../figures/slas/supp_morphology_checks.png){width=6.5in}

::: {custom-style="ImageCaption"}
**Supplementary Figure 3. Orthogonal volumetric views and matched residual segmentation error regions.** **(A–C)** Orthogonal XY, XZ and YZ planes displaying detected nuclear centers from an independent three-dimensional H002 volume analysis. **(D–F)** Matched raw image, initial outlines and revised cell-body outlines from a second R0010 retinal region adjacent to an acquisition border. **(G–I)** Matched raw BBBC007 DNA signal, final nuclear labels and overlay in a region containing a closely spaced pair of faint nuclei. **(J–L)** Matched raw BBBC007 DNA/actin image, cell-body labels and overlay around a nuclear seed without actin-supported cell-body extension. Panels derive from separate analyses; display windows are 0–42 (D–F), 0–151 (G–I) and 0–104 (J–L) with gamma 1. Scale bars: voxel-index units (A–C, physical spacing unverified), 20 µm (D–F) and 10 pixels (G–L). Source records: Supplementary Data 4.
:::

## Supplementary Figure 4. Quantification of nuclear-segmentation, cell-boundary and 3D localization evaluations {#supplementary-figure-4.-nuclear-detection-and-cell-boundary-measurements}

![Independent nuclear analyses and prospective held-out assays.](../figures/slas/supp_nuclear_instances.png){width=6.5in}

::: {custom-style="ImageCaption"}
**Supplementary Figure 4. Quantification of nuclear-segmentation, cell-boundary and 3D localization evaluations.** **(A)** Per-field F1 scatter comparison of nuclear-detection analyses 2 and 3 across 200 BBBC039 fields. **(B)** Quantification of pooled precision, recall and F1 for analyses 2 and 3 across the same 200 fields. **(C)** Quantification of per-field object F1 and foreground Dice for earlier nuclear-detection analysis 1 evaluated on 50 prospectively withheld BBBC039 fields. **(D)** Quantification of predicted cell-boundary pixels within two pixels of manual outlines for earlier cell-boundary analysis 1 on 12 prospectively withheld BBBC007 fields. **(E)** Quantification of mean center-to-center distance error among matched H002 3D nuclear detections across evaluation radii, with count labels denoting matches among 15 partially distributed manual centers and a dashed vertical line indicating the prespecified 30-voxel matching radius. Source records and withheld-set definitions: Supplementary Data 4.
:::

### Nuclear-detection errors

Across all 200 fields, nuclear detection analyses 2–4 gave pooled F1 of 0.898–0.906. In the retrospective 175-field image-unviewed subset, 117–121 fields per analysis reached F1 of at least 0.90. Missed nuclei accounted for 73–78% of the three agents' errors on the 175 BBBC039 fields not viewed by any of them. For each agent, misses outnumbered false detections in 171–173 fields. All three scored below F1 0.80 on the same six fields; these were mostly less crowded than average, with a median of 59 nuclei against 126 across all 175 fields. On the hardest field, F1 was 0.23–0.27 and 57–59 of 69 nuclei were missed. Between analyses 2 and 3 on all 200 fields, per-field F1 mostly differed by less than 0.03. A correction in analysis 2 on three inspected fields recovered 14 missed nuclei and raised F1 from 0.908 to 0.934, while increasing split reference nuclei from 28 to 43. That correction was not evaluated separately across all fields. The [error summary](task_only_analysis/nuclear_error_summary.csv) and [per-field measurements](task_only_analysis/bbbc039-uninspected-fields.csv) identify the affected images.

## Supplementary Figure 5. Quantification of cytoplasmic eligibility and withheld-well protein translocation {#supplementary-figure-5.-protein-translocation-measurements-and-cytoplasmic-segmentation}

![Full-plate eligibility fractions and independent held-out translocation endpoints.](../figures/slas/supp_translocation.png){width=6.5in}

::: {custom-style="ImageCaption"}
**Supplementary Figure 5. Quantification of cytoplasmic eligibility and withheld-well protein translocation.** **(A–B)** Quantification of the fraction of detected nuclei with measurable cytoplasm across 96 BBBC013 wells in protein-translocation analysis 2, plotted separately for LY294002 (A) and Wortmannin (B); dots show individual wells and horizontal bars with whiskers show mean ± SD across four wells per dose (including four development wells). **(C–D)** Quantification of nuclear-to-cytoplasmic GFP ratios from earlier protein-translocation analysis 1 evaluated on 92 prospectively withheld wells for LY294002 (C) and Wortmannin (D), showing positive- and negative-control means ± SD (four control wells per condition). Analysis 1 used mean cell-level GFP ratios, whereas analysis 2 used well-median log2 ratios (Supplementary Data 4).
:::

## Supplementary Figure 6. Quantification of complementary neurite endpoints and full-endpoint MetaXpress correlations from three blind analyses {#supplementary-figure-6.-neurite-measurements-from-three-blind-analyses}

![Complementary neurite endpoint responses and full 9-endpoint correlations from the three blind analyses.](../figures/slas/supp_neurite_autonomous_endpoints.png){width=6.5in}

::: {custom-style="ImageCaption"}
**Supplementary Figure 6. Quantification of complementary neurite endpoints and full-endpoint MetaXpress correlations from three blind analyses.** Each paired row plots normalized well measurements for FC-A (left) and Y27632 (right) alongside MetaXpress across 180 fields in 20 wells: **(A–B)** detected cells, **(C–D)** total outgrowth, **(E–F)** mean cell process length and **(G–H)** total branches. Curves are normalized to each method's drug-specific vehicle mean; dots represent two technical wells per dose and whiskers indicate between-well SD without control-mean uncertainty. Doses are evenly spaced for display with no fitted concentration–response curve. **(I–J)** Quantification of Pearson correlation coefficients (r) against MetaXpress across all nine morphological endpoints for FC-A (I) and Y27632 (J), each computed across ten absolute well measurements per treatment (correlation measures linear association, not agreement in absolute magnitude). Complete dose curves and tables for all nine endpoints are archived in Supplementary Data 4.
:::

Complete dose-response tables for all nine endpoints, baseline and effect-size checks, and the separate scientist-assisted comparison are retained in [Supp. Data 4](neurite_comparison_details.md). High correlations coexist with smaller absolute branching responses; neither method supplies tracing ground truth.

## Supplementary Methods

### Analysis scoring {#supplementary-methods-analysis-scoring}

Precision was the fraction of detections matched to reference nuclei; recall was the fraction of reference nuclei detected. F1 was their harmonic mean, ranging from 0 to 1. One-to-one BBBC039 nuclear matches required IoU ≥ 0.5: overlapping area had to cover at least half the combined area of the two outlines. Pooled F1 combined object counts across fields before scoring; mean per-image F1 gave each field equal weight. Dice measured overlap of detected and reference areas, from 0 to 1; splitting and merging were evaluated separately. Signed count error was the detected count minus the reference count. Split and merge checks identified reference nuclei detected as several objects, or several nuclei detected as one.

For comparison with Caicedo et al. [@Caicedo2019], their released `compute_af1_results` evaluator was applied (revision `b33debf5503cdf0926072c740eec4d4fc626c156`) to the finalized predictions on the official 50-image test partition. It uses strict IoU > threshold at nine thresholds generated by `np.arange(0.5, 0.95, 0.05)`, averages F1 across images and then thresholds, and retains the original `1e-9` denominator offset. The released-evaluator scores were 0.804, 0.792 and 0.823 for nuclear detection analyses 2, 3 and 4, respectively, computed directly from the archived predictions alongside their single-threshold IoU ≥ 0.5 scores. [Per-image and per-threshold results](task_only_analysis/bbbc039-caicedo-retained-results.json) archive the full scores and references. Figure 5A pairs these values with the [published comparator values](task_only_analysis/bbbc039-caicedo-published-test50.csv): CellProfiler basic 0.790, CellProfiler advanced 0.811, Random Forest 0.840, DeepCell 0.858 and U-Net 0.898 [@Caicedo2019]. All use the official test split and nine-threshold metric; the published methods used training images for configuration or supervised learning, whereas the agents developed their pipelines without reference labels.

The [viewing chronology](task_only_analysis/bbbc039-official-test-view-chronology.json) records when each agent first viewed an official test image relative to pipeline finalization. Analysis 2 viewed one official test field (`20585_F14_7`) before finalizing its pipeline; analyses 3 and 4 viewed none. On six other occasions, an agent first viewed a test image after finalizing its pipeline, during result review. As a supplementary robustness check, removing all six distinct test fields viewed by any of the three agents during development or later review left 44 fields and 5,109 reference nuclei. Per-image mean F1 at IoU ≥ 0.5 was 0.898, 0.892 and 0.895 for analyses 2–4, respectively. This retrospective 44-field subset complements the full-50 comparison; the [subset calculation](task_only_analysis/bbbc039-official50-secondary44.json) retains its exact IDs and scores.

Excluding the one official-test field viewed by nuclear detection analysis 2 before pipeline finalization left 49 fields containing 5,602 reference nuclei. Mean per-image F1 was 0.9023 at IoU ≥ 0.5 and 0.8037 with Caicedo et al.'s released nine-threshold evaluator, compared with 0.9026 and 0.8036, respectively, for all 50 fields. These summaries use the same archived predictions; the [49-field record](task_only_analysis/bbbc039-fresh612-test49-summary.json) retains exact image IDs, scores and aggregation.

Protein translocation analysis 2 measured cytoplasm around 14,631 of 17,320 nuclei (84.5%); this fraction varied with treatment. The earlier analysis 1 obtained Z′ of 0.554 for LY294002 and 0.751 for Wortmannin on 92 wells withheld before development (Supp. Data 4). The analyses used different well summaries and evaluation sets.

Protein translocation analysis 2 used each well's median log2 nuclear-to-cytoplasmic GFP ratio across cells with measurable cytoplasm. On this log2 scale, 0 means equal nuclear and cytoplasmic intensity, and 1 means twice the intensity in the nucleus.

Control separation was quantified by Z′: 1 minus three times the sum of the positive and negative control groups' sample standard deviations, divided by the absolute difference between their means. Each drug had four positive and four negative control wells. Z′ of 1 indicates ideal separation with no within-group variation; values above 0.5 indicate an excellent screening assay. SD describes variation among wells.

For drug responses, fold change is the measurement divided by its DMSO control mean: 1 means no change, 2 means double and 0.5 means half. Pearson's correlation coefficient, r, describes whether two methods' measurements rise and fall together across wells. It ranges from −1 to 1; values near 1 indicate a strong positive linear relationship, independently of absolute magnitude agreement.

Bright-object detection analysis 1 matched first and final detections one-to-one to computational reference labels from a notebook-derived image. Three-dimensional nuclear localization analysis 1 matched centers one-to-one to partial manual annotations within a predeclared 30-voxel radius. A voxel is a three-dimensional image pixel; lower center-to-center distances indicate more accurate localization.

### Neurite morphometry {#supplementary-methods-neurite-morphometry}

FC-A or Y27632 was added when the initial Dulbecco's modified Eagle medium containing fetal bovine serum was replaced with supplemented Neurobasal medium. Images were acquired on an ImageXpress Micro Confocal using a 10× Plan Apo Lambda objective (0.45 NA) and 2 × 2 camera binning, giving a pixel size of 1.3556 µm. The nuclear stain was DAPI. Each channel was recorded as a 1024-by-1024-pixel image at one Z position and one timepoint; calcein-labeled neurons were recorded in the FITC channel.

For Figure 6A–E and Supplementary Figure 6, all three pipelines finalized during blind development (OpenHCS 0.8.7, commit `2b404bdf`) were executed on the complete 180-field dataset using the released neurite-tracing implementation (commit `e2f55b0d` on checkout `ff31dda5`, incorporating post-unblinding general crossing/branch-ownership and centerline-geometry repairs rather than assay-specific tuning), while preserving each agent's preprocessing steps, parameters, custom function logic and 1.3556 µm calibration unchanged. [Execution records, source hashes and comparison tables](personal_neurite_reanalysis_20261116/README.md) archive both the released-engine outputs (Pearson r = 0.950–0.997 for outgrowth, 0.813–0.995 for branching) and the earlier development-run evaluations (r = 0.954–0.997 and 0.797–0.995) alongside the scientist-assisted comparison (Supp. Data 4). The representative microscopy overlay in Figure 6F–H and its full-resolution copy in Supp. Data 4 retain the original frozen analysis 1 output.

To compare treatment responses across wells, each well's measurement was calculated as the unweighted mean of its nine fields. For process length, each field first averaged per-cell means or medians, including zero for cells without processes; missing measurements were not replaced with zero. Overlapping fields were not deduplicated. Total outgrowth and cell counts therefore describe mean field totals rather than a unique whole-well census.

OpenHCS process lengths include connected daughter branches assigned to a soma-adjacent root. Branch counts require at least three same-neuron paths with distinct image-supported arms; resolved crossings do not automatically count as branches. The [MetaXpress guide](https://www.moleculardevices.com/sites/default/files/en/assets/training-material/dd/img/metaxpress-6-software-application-modules-neurite-outgrowth.pdf) defines primary processes as outgrowths attached to cell bodies and branches as junctions, without specifying crossing resolution. These differences in segmentation and measurement definitions limit comparisons of absolute values; neither method supplies manual tracing ground truth.

The separate scientist-assisted settings, repair history and comparison are retained with their [source measurements and diagnostics in Supp. Data 4](neurite_comparison_details.md).

### Execution-time estimates {#supplementary-methods-execution-time-estimates}

Figure 3C compares measured OpenHCS times on twelve copies of one source sample with a fixed serial CellProfiler estimate for the same workload. Methods: Performance measurement defines the timing protocol, intervals and exclusions.

For N samples processed serially, CellProfiler time was estimated as:

`Estimated time = T8_first + (N − 8) × median(T8_warm)/8`

`T8_first` is the measured first eight-sample batch; `T8_warm` is a later batch after initialization. Setup-plus-processing adds the measured first-batch pre-pipeline overhead once. Figure 3C uses N = 12 and holds this estimate fixed for all four OpenHCS worker counts.

[Calibration](../../benchmark/results/matched_worker_sweep_20261008_latestproduction/calibration/cold_first/cold-first-model-validation.json) covered three workflows with 8, 12 and 16 samples. Maximum absolute prediction error was 7.06% for the same-session eight-sample model, compared with 5.21% for a two-sample model; an earlier-session eight-sample model underpredicted by up to 14.03%. Twelve samples lie within the examined batch-size range, but validation covered only three workflows, not the full corpus.

## Supp. Table 1. Reusable software libraries {#supplementary-table-1.-reusable-software-libraries}

These nine libraries were developed to connect analysis editing, processing, storage and inspection. Each performs a shared job so that developers can add compatible components without rebuilding the surrounding analysis tools. Main Figures 1–2 show how these jobs connect within OpenHCS.

ArrayBridge supports NumPy, CuPy, PyTorch, TensorFlow, JAX and pyclesperanto. Processing functions available in OpenHCS include illumination correction through a version of BaSiCPy maintained by OpenHCS and Noise2Void 2 (N2V2) denoising in PyTorch with Compute Unified Device Architecture (CUDA), NVIDIA's GPU-computing platform.

| Library | Role in the analysis |
|:--------------------------|:------------------------------------------------------------------------|
| [metaclass-registry](https://github.com/OpenHCSDev/metaclass-registry) | Discovers classes implementing a shared interface. |
| [python-introspect](https://github.com/OpenHCSDev/python-introspect) | Reads function parameters, types, defaults and documentation. |
| [ObjectState](https://github.com/OpenHCSDev/objectstate) | Stores editable settings, shared defaults and local overrides. |
| [formbridge](https://github.com/OpenHCSDev/formbridge) | Provides toolkit-neutral form models, help and code documents, and the running-UI bridge used by desktop and headless MCP workflows. |
| [pyqt-reactive](https://github.com/OpenHCSDev/pyqt-reactive) | Dynamically generates the user interface and updates it when analysis settings change. |
| [pycodify](https://github.com/OpenHCSDev/pycodify) | Writes analysis steps and settings as editable Python and reads edited values back. |
| [ArrayBridge](https://github.com/OpenHCSDev/arraybridge) | Converts image arrays between libraries and manages computing resources. |
| [PolyStore](https://github.com/OpenHCSDev/PolyStore) | Reads and writes local files, memory, Zarr and OMERO. |
| [ZMQRuntime](https://github.com/OpenHCSDev/zmqruntime) | Coordinates process communication, startup, shutdown and progress. |

## Supp. Table 2. Timing boundaries {#supplementary-table-2.-timing-boundaries}

Table: Main Methods: Performance measurement defines repetitions, exclusions and batch sizes.

| Application | Processing | Setup plus processing |
|:--------------|:--------------------------------------------|:---------------------------------------|
| CellProfiler | Immediately before the pipeline first runs → batch completion, including internal initialization, image-group preparation, processing, output steps and measurement-file closure. | Before initial output-directory and measurement setup → the same batch completion. |
| OpenHCS | Server execution-job start → job completion, including saving results and plate-level exports. | Sum of four client intervals: submit compilation, wait for compilation, submit execution and wait for execution. Server time falls within these client intervals and is not added again. |

## Supp. Table 3. Evaluation design {#supplementary-table-3.-evaluation-design}

Table: Pipelines were finalized before reference comparisons, without reference labels or score feedback during development. The quantitative rows used gpt-6.1-sol; complete per-task records, including repair-continuation model identities where recorded, are archived in Supp. Data 4. IoU is intersection over union; F1 combines precision and recall. Caicedo F1 averages per-image F1 over nine thresholds from 0.50 to 0.90, requiring IoU strictly greater than each; pooled F1 combines object counts across fields. Original instructions, finalization records and scores: Supp. Data 4.

| Analysis and images | Development access | Comparison population | Reference | Measure and scope |
|:-----------------|:--------------------|:----------------------|:------------------|:------------------|
| Nuclear detection 2–4; BBBC039, 200 fields | Before pipeline finalization: analysis 2 viewed one official-test field; analyses 3–4 viewed none | Official 50-field test split; retrospective 175-field subset excluding 25 fields viewed at any time (44 official-test fields overlap) | Manual instance masks [@Caicedo2019] | Test: per-image F1 at IoU ≥ 0.5 and Caicedo F1. Subset: pooled F1 at IoU ≥ 0.5 |
| Protein translocation 2; BBBC013, 96 wells | Four development wells | All 96 wells, including those four | Positive and negative control treatments | Z′ from well-median log2 nuclear / cytoplasmic GFP; control separation, not segmentation accuracy |
| Neurite drug-response analyses 1–3; 20 wells × nine fields | Six, four and eight fields, respectively. Treatment identities released after finalization | All 180 fields, summarized by well | MetaXpress measurements | Fold change from vehicle; Pearson r. Algorithm comparison, not manual tracing accuracy |
| Cell-boundary analyses 2–3; BBBC007, 16 fields | Analysis 2: 12 development fields, four held out by the agent. Analysis 3: all 16 available | All 16 fields | Manual outlines | Predicted borders between cells within two pixels of reference; not the fraction of reference borders recovered |
| 3D nuclear localization 1; H002 volume | Whole volume | Whole volume after finalization | 15 manual centers in part of the volume | Matches within 30 voxels; matched-center error. No false-detection rate from this partial reference |
| Repairs: H001, BBBC007 DNA, R0010, H002 | Same development image/volume for each first/final pair | Fixed first/final outputs; no held-out population | Computational labels (H001); image inspection (others) | Local before/after repair, not whole-dataset accuracy. H002 repair and localization are separate |

## Supplementary Data Files {#supplementary-data}

1. **OpenHCS workflows, editing records and public NeuronCyto analysis.** [Advanced-segmentation and 3D-monolayer CellProfiler imports](complex_cellprofiler_workflows.md), [graphical/Python/agent editing records](analysis_records.md#figure-assembly-and-interface-records), and [input images, outputs and reference definitions for the NeuronCyto II comparison](analysis_records.md#supplementary-data-7-public-neuroncyto-demonstration-and-references) [@NeuronCytoII].
2. **CellProfiler workflow equivalence and module coverage.** [Comparison protocols, source files, exported-file counts, eight added image exports, software versions and measurement-database outputs](analysis_records.md#supplementary-data-2-cellprofiler-workflow-comparison) [@Jones2008], [archived cross-platform 30-workflow parity receipts across Linux, Windows and macOS on Python 3.12 and 3.14](ci_official30_20261207/README.md), and [per-module evidence across 85 imported modules](../figures/slas/benchmark-publication/reference-layout/reference_module_coverage.csv).
3. **Computational performance and worker scaling.** [Measured and estimated values for Figure 3](../figures/slas/submission_benchmark_summary_projection.csv), [complete workflow timing tables and charts](analysis_records.md#supplementary-data-4-timing-methods-and-additional-charts), and [benchmark protocol](../../benchmark/results/matched_worker_sweep_20261008_latestproduction/README.md).
4. **Autonomous agent analyses, records and withheld-image validation.** [Complete task, model and protocol inventory](analysis_protocols.md), [20 task-level analysis records](analysis_records.md#analysis-index), [H001 four-attempt repair trajectory](task_only_analysis/h001-fresh586-author-trajectory.md), [fixed-code neurite re-evaluation records and all nine morphological endpoint tables](personal_neurite_reanalysis_20261116/README.md), and [prospectively withheld-image evaluations for nuclear detection 1, cell-boundary 1 and protein translocation 1](independent_validation/README.md).
5. **Software reliability and compatibility checks.** [Automated user-task coverage table](software_check_coverage.md), [hosted cross-platform 30-workflow parity artifacts (Linux, Windows and macOS × Python 3.12 and 3.14, 180/180 equivalent)](ci_official30_20261207/README.md), [earlier OpenHCS 0.8.5 release parity archive](ci_official30_085/README.md), and [revision-pinned Python-generation, step-validation and catalog-revision test records](analysis_records.md#supplementary-data-8-workflow-regression-tests).

The [software-resource inventory](software_resources.md) supplies the extension and training-resource tables, with source links and counting rules. [Detailed analysis records](analysis_records.md) provide additional per-analysis measurements and image sources.

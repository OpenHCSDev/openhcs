---
bibliography: ../openhcs_references.json
csl: ../styles/elsevier-vancouver.csl
---

# Analysis protocols and source files

## Supplementary Data 1. Complex workflow imports

The [workflow report](complex_cellprofiler_workflows.md) lists imported steps and editable Python for the advanced-segmentation and 3D-monolayer tutorials. It checks that function identities and settings survive Python export and reload. These are import/editing checks; Supplementary Data 2 separately reports execution and output agreement.


### Figure assembly and interface records

Figure source files specify the images, measurements and display settings. The [figure generator](../figures/build_slas_supplement.py) and accompanying source records identify crops, display choices and original files. Lucide icons retain their [licence](../figures/assets/lucide/LICENSE).

Figure 1 is one composite. Its enlarged overview and two detail crops use the same [native dark-theme capture](../figures/slas/figure1_dark_whole_cell_native_20261103/capture_evidence.json): both dataset rows and all nine imported Human pipeline rows were expanded through the native preview-disclosure owner. Native `visualItemRect` bounds identify the complete first dataset cell in C and first two analysis cells in B, rather than arbitrary fragments of those rows. Dark mode was selected through the application's theme manager, not by recolouring the screenshot. Active configuration previews are visible, while full dataset paths remain hidden. Panel D retains the [original custom-function form recording](../figures/slas/custom_extension_live_evidence.json) and uses a [matching-palette native code capture](../figures/slas/figure1_matched_code_native_20261102/capture_evidence.json). The function-definition artwork and actual editor both derive background, ordinary text, keyword, string, number and comment colours from the existing figure palette; the editor records its observed lexer colours, which the figure builder checks. No colour inversion is applied to this code capture. Its two-line import retains the same Python syntax tree; gain 1.2 and offset 0.0 identify the unchanged function. Both new captures used private settings/endpoints and an owned isolated display on source revision `ff31dda5b7425432d8d8eb6400bd5e151e46142f`; no assay was initialized, compiled or executed. The preceding [light-theme expanded view](../figures/slas/figure1_expanded_ui_native_20261102/capture_evidence.json) and earlier [workspace](../figures/slas/figure1_two_plate_native_20261007/capture_evidence.json), [three-crop](../figures/slas/figure1_three_region_native_20261102/capture_evidence.json), [larger-code](../figures/slas/figure1_large_code_native_20261102/capture_evidence.json) and [Python readback](../figures/slas/custom_extension_live_code_document.json) records remain unchanged. The separate [interaction record](../figures/slas/authoring_verified_roundtrip_provenance.json) documents parameter changes propagating between Python and graphical controls.

## Supplementary Data 2. CellProfiler workflow comparison

### What was compared

The 30-workflow collection contains 22 official CellProfiler examples, seven tutorials and one workflow from the CellProfiler 4 performance study [@CellProfilerExamples; @CellProfilerTutorials; @Stirling2021]. The [benchmark report](../../benchmark/results/matched_min3_integrated_main_20261007/README.md) identifies pipelines, images and reference outputs.

Every declared image, comma-separated values (CSV) table and database export matched in one warmup and three measured repetitions: 120 OpenHCS observations. This coverage describes exported files, not every internal image or measurement column. The [per-workflow file counts](README_before_readability_20261015.md#declared-exported-file-coverage) retain the complete inventory.

The recorded thirty-workflow benchmark used OpenHCS on Python 3.12.14 with NumPy 2.5.3, SciPy 1.18.1 and scikit-image 0.26.0. Its [per-workflow environment records](../../benchmark/results/matched_min3_integrated_main_20261007/data/singlewell/summary_custody.json) identify these versions for all 30 workflows and native CellProfiler on Python 3.9.25 with NumPy 1.24.4 and SciPy 1.9.0. These are the October benchmark's recorded environments, not inferred versions for the September runs.

Five workflows had no file exports. We appended terminal image or label exports without changing their processing settings, producing eight additional native CellProfiler references listed in the [export manifest](../../benchmark/manifests/official30_value_completion_20260914.json). All five label images matched exactly after removing singleton dimensions. All three numerical images matched within absolute and relative tolerances of `1e-6`; maximum absolute difference was `2.9802322387695312e-8`. The [comparison table](../../benchmark/results/official30_value_completion_20260914/label_aware_exact_commit_run/artifact_comparisons.csv) lists each output.

The separate [five-workflow export-audit environment](../../benchmark/results/official30_value_completion_20260914/label_aware_exact_commit_run/run_environment.json) was OpenHCS on Python 3.12.3, NumPy 2.1.3 and SciPy 1.18.0, against CellProfiler 4.2.8.1 on Python 3.9.25, NumPy 1.24.4 and SciPy 1.9.0. A subsequent [unified run](../../benchmark/results/official30_unified_value_comparison_20260916/README.md) re-executed all 30 workflows and reported zero selected-reference differences. Its [inventory](../../benchmark/results/official30_unified_value_comparison_20260916/reference_inventory.csv) contains 21 CSV, three SQLite and six image/array-only profiles. That run's environment was not recorded; the earlier audit's versions cannot establish it.

The output collection comprised 21 workflows with CSV tables, three with SQLite measurement databases and six with image/array outputs only. Across seven workflows, image comparisons checked individual-object label images, calculated pixel values and the translocation overlay showing cellular GFP distribution alongside its database measurements. The five workflows with added image-saving steps overlap these categories: their eight added outputs were five label images and three numerical images.

### Database exports and automated checks

Imported `ExportToDatabase` steps run once per plate and produce a SQLite measurement database plus properties files for compatibility with CellProfiler Analyst (CPA), which supports downstream exploration of image-based measurements [@Jones2008]. These comparisons did not execute CPA. Non-SQLite databases, custom filters, workspace generation and some historical aggregation options remain unsupported.

The [integration workflow](../../.github/workflows/integration-tests.yml) executes Linux, Windows and macOS checks across Python versions, storage types, microscope inputs, live viewers and installed desktop paths. The [30-workflow comparison](../../tests/integration/test_cellprofiler_official30_zmq.py) runs through ZeroMQ against retained native values. The [hosted cross-platform parity archive](ci_official30_20261207/README.md) preserves all six passing OS × Python 3.12/3.14 Official30 parity artifacts (180/180 equivalent, zero differences) from full passing workflow run 47754972256 (44/44 jobs passed at commit `caed37c09c9161c835c32e315759d863dd5f7528`), complementing the earlier [OpenHCS 0.8.5 release record](ci_official30_085/README.md).

## Supplementary Data 3. Module coverage

Main Figure 3A assigns each of 85 modules its strongest available test: 54 in complete workflows, 29 in individual tests and two tested only through shared code. For these two modules, test coverage is limited to shared supporting code. The [module table](../figures/slas/benchmark-publication/reference-layout/reference_module_coverage.csv) identifies the evidence for every module.

Older [module](../../benchmark/results/labmeeting_20260513/official30_well_throughput/figures/module_coverage_cppipe_modules.csv), [setting](../../benchmark/results/labmeeting_20260513/official30_well_throughput/figures/module_coverage_cppipe_settings.csv) and [registration](../../benchmark/results/labmeeting_20260513/official30_well_throughput/figures/module_coverage_absorbed_modules.csv) inventories are historical, not a current compatibility matrix. Registration and supported-setting categories are not output-equivalence tests, and their overlapping counts must not be added.

## Supplementary Data 4. Timing methods and additional charts

### Measured times

Main Figure 3B shows the one-sample, one-worker speedups for all 30 workflows, both for processing alone and with pipeline setup included. The [publication values](../figures/slas/benchmark-publication/benchmark_claims.json) give medians and minima; the individual workflow times are linked below.

Supp. Table 3 defines the timing intervals; Methods: Performance measurement gives the repetitions, exclusions, CPU allocation and batching protocol.

A separate measured eight-sample comparison also favoured OpenHCS for every workflow, both for processing alone and with pipeline setup included, using two workers against one serial CellProfiler process. The variable-batch records below retain this comparison separately from the fixed twelve-sample worker experiment.

With twelve samples held fixed, every workflow ran faster with two, three and four OpenHCS workers than with one, for processing alone and with setup included. These are measured times throughout (Supplementary Figure 2).

### Estimated CellProfiler times

Main Figure 3C compares one fixed serial CellProfiler twelve-sample estimate with measured OpenHCS twelve-sample times at one, two, three and four workers. The [execution-time methods](README.md#supplementary-methods-execution-time-estimates) give the serial estimation formula, define the measured first and post-initialization batches, and report the three-workflow calibration and prediction errors.

The CellProfiler estimate includes initialization; setup-plus-processing adds the measured first-batch pre-pipeline overhead once. Its value is identical across all OpenHCS worker counts for each workflow and timing interval. The measured CellProfiler batch used one numerical thread with access to CPUs 2–5. OpenHCS batch workers could also use those four CPUs, with one numerical-library thread per worker. This is a serial-reference comparison, not matching CPU allocations. Combined memory use was not measured.

### Data and chart links

- [Benchmark protocol](../../benchmark/results/matched_worker_sweep_20261008_latestproduction/README.md), [measured one- and eight-sample CellProfiler calibration](../figures/slas/benchmark-publication/native_actual1_actual8_calibration/actual_native_batch_calibration.csv), and [Figure 3 measured/estimated values](../figures/slas/submission_benchmark_summary_projection.csv).
- Individual workflow timings and ratios, including the measured eight-sample/two-worker comparison: [processing](../figures/slas/benchmark-publication/may/execution/first_use_workflow_metrics.csv) and [setup plus processing](../figures/slas/benchmark-publication/may/total/first_use_workflow_metrics.csv).
- Fixed serial CellProfiler twelve-sample comparison and measured OpenHCS times: [processing](../figures/slas/benchmark-publication/fixed12/execution/first_use_workflow_metrics.csv) and [setup plus processing](../figures/slas/benchmark-publication/fixed12/total/first_use_workflow_metrics.csv). The Figure 3 CSV contains 240 workflow/scope/worker rows; its columns distinguish estimated serial CellProfiler seconds, measured OpenHCS seconds and their ratio.
- Twelve-sample OpenHCS scaling: [processing](../figures/slas/benchmark-publication/fixed12/execution/scaling/derived_workflow_metrics.csv) and [setup plus processing](../figures/slas/benchmark-publication/fixed12/total/scaling/derived_workflow_metrics.csv).
- Additional serial CellProfiler comparisons: [all retained batch configurations](../figures/slas/supp_benchmark_assignments.png). These varying workloads are separate from the fixed twelve-sample worker comparison in main Figure 3C.
- One-worker charts: [processing speedup](../figures/slas/benchmark-publication/serial_batch/execution/serial_cp_relative_speedup_log.png), [seconds per sample](../figures/slas/benchmark-publication/serial_batch/execution/serial_seconds_per_sample_log.png) and [reduction from batching](../figures/slas/benchmark-publication/serial_batch/execution/serial_amortization_factor.png). Corresponding [setup-plus-processing charts](README_before_readability_20261015.md#supplementary-figure-6-continued-one-worker-batch-comparisons) are retained separately.

In the one-worker twelve-sample charts, CellProfiler times are estimated from measured eight-sample batches; OpenHCS times are measured. The single-sample and batch runs allowed different processor cores, so these comparisons do not isolate initialization alone.

## Supplementary Data 5. Agent-developed analyses

### Source definitions

BBBC identifiers refer to the Broad Bioimage Benchmark Collection. H003 denotes the BBBC007v1 DNA/actin fields, H004 the public NeuronCyto II image 1, and P001 the laboratory DAPI/calcein neurite fields. Public neurite tracing used paired TIFFs from NeuronCyto II image 1 [@NeuronCytoII]; coordinate-level manual traces and verified physical calibration were unavailable. Separate laboratory tracing used nine DAPI/calcein fields from one coded well, distinct from the 20-well drug-response cohort.

### Analysis index

Use the following linked records to match each named analysis to its result, instructions, selected pipeline and available resources. The 20 task-level result rows include a repair and a grouped three-agent cohort; they are not 20 independent trials. H001 and H002 retain their original task aliases, and repairs remain part of the same analysis rather than receiving a new quality rank.

- [Results](task_only_analysis/analysis_results.csv): analysis name/dataset, model, evaluation inputs, endpoint and result. The [complete task/model/protocol table](analysis_protocols.md) maps tasks, models and protocols; main Table 1 summarizes the evaluation design. The CSV also retains earlier held-out analyses and image-review demonstrations.
- [Instructions and available pipeline sources](#instructions-and-reproducibility): original briefs, guide/software provenance, selected source files and supporting functions, including the [original brief archive](task_only_analysis/original_task_briefs.json).
- [Trial resources](task_only_analysis/trial_resources.csv) and their [timing/usage definitions](task_only_analysis/trial_resource_tables.md): recorded task durations and computational use, distinct from final-pipeline runtime. These records do not supply missing values for unrelated analyses.
- [Principal neurite cohort](personal_neurite_autonomous/cohort.json): the three blind drug-response analyses, distinct from the separate nine-field laboratory tracing and scientist-assisted continuation.
- [Detailed neurite comparisons](neurite_comparison_details.md): complete baseline, effect-size and aggregation checks, additional scientist-assisted plots and original reporting distinctions.
- [Full-resolution nuclear localization views](../figures/slas/supp_nuclear_localisation.png): the final XY, XZ and YZ views summarized in main Figure 5D.

### Results and reference types

**Held-out** inputs were withheld before development and released only after the method was fixed. The **retrospective image-unviewed subset** comprises BBBC039 fields for which none of the three agents was shown a field image or crop during development or result review after their methods were fixed. The shared 175-field subset and supplementary 44-field official-test robustness check use this definition. Before their methods were finalized, two analyses viewed no official test field and the third viewed one. **Development** results may include images used to choose the method.

Object scores use computational labels for bright-object detection analysis 1 and independent nuclear annotations for BBBC039. BBBC007 uses manual outlines; nuclear localization analysis 1 has partial manual centre annotations. Retinal and neurite demonstrations without spatial ground truth are evaluated by paired raw/result review, not an accuracy percentage.

### Reference coverage and detection errors

Eleven predictions in 3D nuclear localization analysis 1 had no matching annotation. Because the annotations cover only some centres, these cannot be classified as false detections from this reference alone. The 3D split-cell repair in main Figure 4D is a separate analysis (H002_FRESH22_89), not nuclear localization analysis 1 (H002_FRESH15_89). Retinal examples include uncertain borders, and paired DNA/actin examples include a faint merged pair and a nuclear seed without supported cell-body growth (Supplementary Figure 3).

The [3D repair report](task_only_analysis/h002-fresh22-postfreeze-localisation.rst) binds candidate01 → candidate02_retry. Figure 4D displays the same Z = 36 slice and native crop after an exact 90° counterclockwise rotation of raw pixels and both saved label planes. The intensity window, overlay opacity and 10-voxel scale length are unchanged; scale-bar text is drawn upright after rotation. The [figure provenance](../figures/slas/submission_analysis_repairs_provenance.json) records the native and display regions. This is a display change, not another analysis. The [retinal repair provenance](../figures/slas/retina_fresh16_repair_provenance.json) binds R0010_FRESH16_88, a retained continuation after an interrupted CLI, not fresh retinal analyses 1–2; its model is not recorded for this continuation. The [nuclear repair source proof](task_only_analysis/h003-native-source-proof.json) binds H003_POSTPAUSE_88, distinct from the Fresh26 paired-channel result below. We identify the exact runs for the additional image checks in Supplementary Figure 3. The separate scientist-assisted drug-response [comparison record](personal_neurite_repaired_morphometry/source_evidence.json) does not specify an agent model; it does not inherit the blind cohort's model.

The [nuclear-error data table](task_only_analysis/nuclear_error_summary.csv) and [per-field table](task_only_analysis/bbbc039-uninspected-fields.csv) provide the three agents' scores, missed nuclei and false detections on the 175 BBBC039 fields not viewed by any of them. The [nuclear-detection error analysis](README.md#nuclear-detection-errors) describes their shared difficult fields and the three-field repair, including increased splitting and the absence of a separate evaluation across all fields.

A further [paired-channel analysis](task_only_analysis/h003-fresh26-qualified-completion.rst) recovered three crowded nuclear omissions and removed two cells without actin-supported growth, leaving 56 nuclei and 54 cells. [Cell-boundary analysis 3](task_only_analysis/bbbc007-fresh26-final-candidate.rst) produced 1,428 nuclear and cell IDs across sixteen fields, with remaining merge/boundary uncertainty. Retinal source images were laboratory-prepared R0010 whole-mount retina images stained for RNA-binding protein with multiple splicing (RBPMS) and counterstained with Hoechst; retinal repair-panel scale bars derive from original CZI metadata. The [acquisition metadata](task_only_analysis/r0010-acquisition-metadata.json), read from the unchanged original CZI through the existing Bio-Formats reader, identifies an Axio Observer.Z1 / 7 stand, an LSM 800 system and the image's Plan-Apochromat 20×/0.8 M27 air objective. Species remains unconfirmed. A detector entry is labelled LSM 900; the original system and detector labels are both retained. DNA/actin images were BBBC007v1 A02 from the Sabatini laboratory, Whitehead Institute (CC0).

### Blind-cohort image comparison {#blind-cohort-image-comparison}

Figure 6F–H and the [full-resolution raw/detection/overlay comparison](../figures/slas/blind_neurite_example.png) show the original A02/site-2 output from blind drug-response analysis 1 (P001_GRAPHICAL_114), not the separate nine-field demonstration. Its [source record](../figures/slas/blind_neurite_sources/source-receipt.json) binds the copied raw plane, cell labels and graph-path archive to the unchanged original payload manifest and [final freeze](../figures/slas/blind_neurite_sources/final-freeze.json). The manifest SHA256 is `3768f5566ccddc8080aa610038d2fb14c6f21581e6180c0211f67d6489243bd5`, and the selected pipeline matches analysis 1's source in the cohort record. The field was already reviewed after method freeze; its original report notes a missed dim extension. The linear display window reproduces the recorded raw 0th–95th-percentile setting (72–2140), with inverted grayscale for the printed raw image. Detection arrays and path coordinates are unchanged. The existing calibration owner supplies a round 200 µm bar from the recorded 1.3556 µm/pixel spacing; no analysis or scoring was rerun.

The [assisted nine-field mosaic](../figures/slas/p001_stitched_dev13_native.png) is development work, not another fresh autonomous trial. Its [continuation](task_only_analysis/p001-allchannel25-qualified-completion.rst) reported 1,740 soma candidates and 123,054 µm of computed outgrowth, but overlapping fields, uncertain ownership and absent spatial ground truth prevent interpreting those totals as a unique biological census.

### Instructions and reproducibility

The [original instruction archive](task_only_analysis/original_task_briefs.json), [trial resource table](task_only_analysis/trial_resources.csv) and [neurite cohort record](personal_neurite_autonomous/cohort.json) identify briefs, model/software versions, timing and retained outputs. Nuclear detection analyses 2–4 received different guide revisions; the three drug-response analyses received the same revision. Guide versions and original instruction files were not retained for the three earlier held-out analyses.

The evaluation used biological briefs supplemented, in some trials, with technical guidance: source bindings and allowed catalogue tracks, nuclear/cytoplasmic GFP measurement, seeded cell segmentation or channel hints. An archived retinal brief mentions inherited conversation, but launch records for retinal analyses 1–2 show fresh sessions with memory disabled; other trials attached to that brief were not checked. The current guide includes later improvements and must not be treated as the exact guide given to earlier agents. The [earlier supplement](README_before_readability_20261015.md#scientific-instructions-supplied-to-authors) summarizes all sixteen briefs.

| Analysis | Final pipeline |
|---|---|
| Bright-object detection 2 | [Source](task_only_analysis/pipelines/h001-fresh25.py) |
| 3D nuclear localization 2 | [Source](task_only_analysis/pipelines/h002-fresh23.py) |
| Paired nuclear/cell detection | [Source](task_only_analysis/pipelines/h003-fresh26.py) |
| Retinal cell detection 2 | [Source](task_only_analysis/pipelines/retina-fresh26.py) |
| Public-image neurite tracing | [Source](task_only_analysis/pipelines/h004-fresh20.py) |
| Protein translocation 2 | [Source](task_only_analysis/pipelines/bbbc013-fresh23.py) |
| Nuclear detection 2 | [Source](task_only_analysis/pipelines/bbbc039-fresh612.py) |
| Nuclear detection 3 | [Source](task_only_analysis/pipelines/bbbc039-fresh10.py) |
| Nuclear detection 4 | [Original final source recovered byte-for-byte](task_only_analysis/pipelines/bbbc039-fresh13.py) |
| Cell-boundary analysis 3 | [Source](task_only_analysis/pipelines/bbbc007-fresh26.py) |

All three final nuclear pipelines use classical minimum-cross-entropy thresholding, shape-based seed/watershed separation and size filtering, with no learned-model or training step. Analysis 4's [source-recovery record](task_only_analysis/bbbc039-fresh13-source-recovery.json) retains the complete original pipeline readback, its closing SHA256 check and the recorded equality of candidate05/final/QA scientific declarations. The recovered 6,687-byte source has SHA256 `1e3cf2fb760dd04a44d0fa9ebb902440236d67a6064d73619019e2f8813446bd`; only the originally recorded technical changes to output destination and viewer emission distinguish it from the selected scientific candidate. No analysis or scoring was rerun to recover it.

The [nine-field neurite pipeline](task_only_analysis/pipelines/p001-fresh13.py) is also supplied. These are the agents' selected sources, unchanged by reference scoring. Reproduction requires the recorded software and inputs; relocate file destinations and viewer endpoints without changing scientific settings.

Additional supplied dependencies are the BBBC039 [image metadata](task_only_analysis/pipelines/bbbc039/source_manifest.csv) and [source binding](task_only_analysis/pipelines/bbbc039/source_bindings.py), BBBC007 [paired-field metadata](task_only_analysis/pipelines/bbbc007/source_sets.csv), 3D [centre-detection function](task_only_analysis/pipelines/h002-fresh23/custom_function.py), and translocation [compartment measurements](task_only_analysis/pipelines/bbbc013-fresh23/bbbc013_compartment_qc_v4.py), [statistics](task_only_analysis/pipelines/bbbc013-fresh23/bbbc013_assay_statistics_v1.py) and [dose summary](task_only_analysis/pipelines/bbbc013-fresh23/bbbc013_dose_response_v2.py). Register custom functions under their recorded names before validation and execution. The original records identify which trial each source supports; the retinal and 3D sources above are not the distinct trials shown in Supplementary Figure 3 and main Figure 5, respectively.

The [detailed trial records](README_before_readability_20261015.md) retain original reports, individual analysis versions and source inventories.


### Matched repair and validation panels

The following panel descriptions retain the complete source/run and evaluation distinctions behind the integrated figure. Layout changes do not rerun analyses or change selected regions, windows, scales or detections.

In main Figure 5, independent analyses were checked against reference labels and assay controls.
**(A)** Nuclear detection analyses 2–4 on the official 50-image BBBC039 test partition, scored with Caicedo et al.'s released nine-threshold evaluator. The [retained results](task_only_analysis/bbbc039-caicedo-retained-results.json) give 0.8035939143, 0.7923863210 and 0.8232632797, respectively. The [published comparator table](task_only_analysis/bbbc039-caicedo-published-test50.csv) supplies CellProfiler basic and advanced, Random Forest, DeepCell and U-Net values from the same test partition and metric [@Caicedo2019]. Baselines are published rounded values, not newly evaluated predictions. Development access differs: published methods used training images for configuration or supervised learning; agents received no reference labels or score feedback. The separate single-threshold pooled scores across 200 fields and 175 retrospective image-unviewed fields remain in the [per-field record](task_only_analysis/bbbc039-uninspected-fields.csv), not this plot.
**(B)** Cell-boundary analyses 2–3, 16 BBBC007 fields each. Dots give the per-field fraction of predicted borders between touching cells within two pixels of manual outlines; horizontal lines pool border pixels. This does not measure recovery of every manual border.
**(C)** Protein translocation analysis 2, 96 BBBC013 wells including four development wells. Dots are well medians of cell-level log2 nuclear/cytoplasmic green fluorescent protein (GFP) ratios; marks and whiskers show mean ± sample SD of four wells per dose. Drug panels share vertical limits. Z′ compares controls (four positive and four negative wells); values above 0.5 indicate excellent separation.

In main Figure 4, matched images show separate repair records.

**(A)** First and final views from four recorded versions of bright-object detection analysis 1 on one development image (H001_FRESH586_96). Correcting an initially split object temporarily lost a neighbouring pair, recovered in the final version. F1 against computational reference labels rose from 0.929 to 0.944; 1 denotes perfect agreement with those labels, not established biological accuracy. Matched raw, first-result and final-result crops show the same region. Elapsed times start when the agent was asked to read its brief: approximately 14 min to first completed execution and 45 min for the whole task, including inspection, corrections, reporting and cleanup. **(B)** Matched BBBC007 DNA-stained region from H003_POSTPAUSE_88: raw image, first nuclear detections and final separation of a merge. This is not the Fresh26 paired nuclear/cell result. Scale bar, 10 pixels. Colours distinguish detections within a view, not identities across versions.

**(C)** Matched retinal regions from the R0010_FRESH16_88 continuation: raw RBPMS signal and first and final detections over the raw image. The final analysis reduces fragmented outlines while preserving a neighbouring pair; this is image-review evidence, not measured accuracy or a fresh repeat. Scale bar, 20 µm, from original CZI metadata. **(D)** A continuous body initially divided between multiple detections in the separate H002_FRESH22_89 analysis. The same XY region at Z = 36 is shown as raw signal, first labels, final labels and final labels over raw signal. This is sampled split-repair evidence before reference evaluation, not a withheld-volume or whole-volume boundary validation. Scale bars are in voxel-index units, not calibrated physical lengths. Image panels are matched within each comparison; colours do not track identities across versions. Final-only views of nuclear localization analysis 1 are in main Figure 5D and the [full-resolution data image](../figures/slas/supp_nuclear_localisation.png). Its matched-centre error curve is in Supp. Figure 4E: labels give matches among 15 partial manual centres, and the dashed line is the predeclared 30-voxel matching radius. Partial annotations prevent a false-detection estimate.
## Supplementary Data 6. Earlier held-out analyses

Each fresh gpt-5.6-sol agent used four development fields or wells, then fixed its method before receiving the held-out inputs. [Final pipelines and scores](independent_validation/README.md) and the [validation report](independent_agent_validation.md) preserve that prospective design.

| Analysis | Held-out data | Result |
| --- | --- | --- |
| Nuclear detection 1 | 50 BBBC039 fields | 4,733 of 5,720 reference nuclei matched; precision 0.680, recall 0.827, F1 0.746; mean field Dice 0.935. |
| Cell-boundary analysis 1 | 12 BBBC007 fields | 29,450 of 43,875 predicted border pixels within two pixels of a manual outline: 0.671. |
| Protein translocation 1 | 92 BBBC013 wells | 14,262 cells measured; Z′ 0.751 for Wortmannin and 0.554 for LY294002. |

Precision is the fraction of detections matched to references; recall is the fraction of references found. F1 balances both, and Dice measures area overlap; 1 is best for each. Nuclear matching required intersection over union ≥ 0.5. The nuclear analysis predicted 6,964 objects and often split reference nuclei, despite high area overlap.

Boundary agreement checks only predicted borders between touching cells; it does not show that every manual border was recovered or that cells match one-to-one. The cell-boundary analysis predicted 1,274 nuclei and 1,273 cells; every nucleus overlapped a cell. Manual outlines enclosed 1,082 closed nuclear interiors, excluding 12 open/frame-connected regions.

Protein translocation analysis 1 used each well's mean cell-level nuclear/cytoplasmic GFP ratio. Positive/negative control means were 7.235/0.915 for Wortmannin and 7.219/1.127 for LY294002. Z′ measures their separation relative to well variation; both exceeded 0.5. BBBC013 has no manual masks for segmentation scoring. Analysis 2 used median log2 ratios on 96 wells including development. The analyses used different well summaries and evaluation sets.

## Supplementary Data 7. Public NeuronCyto demonstration and references

The [original gpt-5.6-sol demonstration](../../website/assets/agent/cold-start-workflow-record.json) used a method-directed brief specifying normalization, segmentation and neurite assignment. It produced nine neurons, ten nuclei, eight branches, 25 graph paths and 1,982 pixels of outgrowth. It demonstrates authoring and inspection, not unassisted method selection or manual-reference accuracy. A [later OpenHCS 0.8.5 replay](current_neurite_replay_summary.md) is recorded separately.

The NeuronCyto II publication [@NeuronCytoII] provides eight manually traced cell entries for image 1, aggregate length 3,832.601 in unspecified units, and three crossovers, of which its algorithm resolved two. Our two input TIFFs match the public image files byte-for-byte. Manual trace coordinates were not located; cell correspondence, length definitions and units remain unaligned.

A separate [image-1 comparison](neuroncyto_length_evaluation/conclusion.rst) found 4,085.1925 pixels of rooted outgrowth in the first H004 prediction. This is not an accuracy ratio against the published total. The [reference audit](neuroncyto_reference_audit.md) and [unit checks](neuroncyto_length_evaluation/unit_followthrough.rst) retain the evidence. The final attempted repair extended beyond the intended main-shaft target, which was clarified only after that run. The comparison below shows the initial result, not the later revision.

The public comparison below and the separate nine-field laboratory tracing use full-resolution raw arrays and saved paths identified by the [source manifest](../figures/slas/frozen_neurite_views.json). The blind drug-response cohort's retained image comparison has its own source record above. The published algorithm reference is an unmodified embedded JPEG from the article, cropped to 450 pixels and attributed in the [source record](../figures/slas/neuroncyto_published_reference/source.json).

![Matched public field, initial OpenHCS prediction and published algorithm comparison.](../figures/slas/public_neurite_initial_comparison.png){width=6.5in}

::: {custom-style="ImageCaption"}
**(A–C)** Public NeuronCyto II field: raw image, initial OpenHCS analysis and published NeuronCyto II algorithm output [@NeuronCytoII] (CC BY-NC 4.0), shown at the same field scale. The published output, including its red circles and arrow, is an algorithm comparison, not manual ground truth. Scale bars in A–B are in image pixels. The final attempted repair extended beyond principal shafts; the shaft-only target was clarified after that run. These images retain the original initial-result comparison and do not represent a new trial.
:::

## Supplementary Data 8. Workflow regression tests

The [complete software-check coverage table](software_check_coverage.md) retains all seven user tasks, expected outcomes, configured environments and pinned source links.

The [Python-generation](https://github.com/OpenHCSDev/openhcs/blob/7a7d21fee726905b87b9020cebf0bdfc350631f4/tests/unit/test_pycodify_formatters.py), [function-validation](https://github.com/OpenHCSDev/openhcs/blob/7a7d21fee726905b87b9020cebf0bdfc350631f4/tests/unit/test_funcstep_contract_validator.py) and [catalogue-revision](https://github.com/OpenHCSDev/openhcs/blob/7a7d21fee726905b87b9020cebf0bdfc350631f4/tests/unit/test_function_catalog_zmq.py) tests cover inherited settings, reconstruction, invalid image dimensions/memory types and stale catalogue requests. These files are pinned to a revision unchanged from OpenHCS 0.8.5. The [test job](https://github.com/OpenHCSDev/openhcs/actions/runs/34870874969/job/104066142788) passed. Focused checks complement the complete-workflow comparisons in Data 2.

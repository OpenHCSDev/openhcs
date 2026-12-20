Your first plate workflow
=========================

In this tutorial you will generate a bounded synthetic microscopy plate, use
the pipeline supplied with it, compile the analysis, and inspect the completed
result. You do not need your own data or a separately written Python pipeline;
you will enable one viewer setting in Pipeline Editor's generated code.

Before you begin
----------------

Install the desktop application with Napari support. The Windows and macOS
installers include it. For a manual Python installation, use
``python -m pip install "openhcs[gui,napari]"``.

Launch ``openhcs``. The default workspace places Plate Manager on the left
and Pipeline Editor on the right; a saved desktop layout may differ.

Generate the example plate
--------------------------

1. Choose **View > Generate Synthetic Plate**.
2. Leave the generated parameters at their defaults and leave **Output
   Directory** set to ``<temp directory>``.
3. Select **Generate Plate**.

After successful generation, the new plate appears in Plate Manager. Select
its row before checking Pipeline Editor for the supplied eight-step workflow.
The first step is **Image Enhancement Processing** and the final step is
**Cell Counting**. These names identify the example pipeline rather than a
previously selected plate; initialisation checks its source metadata next.

.. openhcs-gallery:: ui-synthetic-plate-generator

Initialise the source data
--------------------------

1. Select the generated plate row.
2. Select **Init** in Plate Manager.
3. Wait for initialisation to finish.

Successful initialisation makes the plate eligible for compilation. The
execution endpoint must also be ready. Select **Viewer**, then its **Metadata**
tab, to review the discovered source and dimensions before continuing.

.. openhcs-gallery:: ui-plate-metadata

Inspect the supplied pipeline
-----------------------------

Read the Pipeline Editor from top to bottom. The workflow normalises the source
images, combines channels, projects Z planes, computes tile positions,
assembles the sites, and counts cells. Select any step to see its declared
function and configuration. Leave the processing values unchanged.

Enable the final viewer
-----------------------

A fresh configuration leaves viewer streaming disabled. The supplied final step
selects Napari display handling but does not explicitly enable streaming.

1. Keep the generated plate selected and select **Code** in Pipeline Editor.
2. Find the final **Cell Counting** step's existing
   ``napari_streaming_config`` declaration and add ``enabled=True`` to that
   constructor. Leave the other steps and settings unchanged.
3. Apply the code document and confirm that all eight steps remain listed.

This changes the final step's display configuration without changing the
cell-counting algorithm or its parameters.

Compile the workflow
--------------------

1. Keep the generated plate selected.
2. If the control reads **Connect**, select it to prepare the execution
   endpoint. Wait while it reads **Connecting…** and continue when it reads
   **Compile**.
3. Select **Compile**.
4. Wait for compilation to finish.

Compilation prepares the selected eight-step workflow for execution. With the
endpoint ready, a successfully compiled plate can be run with **Run**. Resolve
any reported compilation error before continuing; compilation does not verify
the biological accuracy of the cell counts.

.. openhcs-gallery:: first-plate-workflow

Run and inspect the result
--------------------------

1. Select **Run**.
2. Watch the status and progress surfaces while the plate is processed.
3. Wait for the run to complete and for the Napari window to settle.
4. Inspect the final-step image output in Napari.
5. Back in OpenHCS, select **Results** to inspect the available measurement
   snapshot; the streamed image is not the measurement table.

.. openhcs-gallery:: ui-live-measurement-results

You have now completed the same lifecycle used for real data: add a source,
initialise it, inspect its pipeline, compile, run, and review the result.

Continue with your own data
---------------------------

- Use :doc:`domain_expert_onboarding` to collect the source and biological
  facts needed for a real workflow.
- Use :doc:`image_sources` to map your files and dimensions.
- Use :doc:`../user_guide/real_time_visualization` to choose which scientific
  results should be streamed for review.
- Read :doc:`../concepts/data_dimensions` when adapting the example's site,
  channel, or Z behaviour.

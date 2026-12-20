Desktop interface
=================

The OpenHCS main window organizes plate, pipeline, configuration, diagnostics,
and analysis workflows. A ``?`` control beside a field opens help derived from
the current declaration when available.

Interface map
-------------

The desktop is a set of ObjectState-backed workflow windows, not one giant form:

.. code-block:: text

   Main window
       |- Plate Manager          datasets, selection, init/compile/run
       |- Pipeline Editor        PipelineConfig + ordered FunctionStep list
       |    `- Step editors      callable pattern + step-local config
       |- Global Configuration   application/session defaults
       |- Image/metadata tools   source and output inspection
       |- Log/progress/debug     operation status and diagnostics
       `- Analysis/tools         consolidation, layouts, custom functions

The Plate Manager is the operational hub. Other windows edit or inspect the
selected plate, pipeline, step, source projection, or application config. A
Napari or Fiji viewer is a separate runtime window launched only when requested.
In the default PySide6 workspace, Plate Manager and the ZMQ process manager
occupy the left side, Pipeline Editor occupies the right side, and the system
monitor is docked above them. A saved desktop layout can restore a different
arrangement. Managed editors, configuration windows, logs, and tools open or
focus around that embedded workspace. The PySide6 desktop shell is the
supported MCP-attached UI.

Plate Manager
-------------

Plate Manager is the starting point for a dataset. Add a local or configured
remote plate, initialize it, and select the plate before editing or running its
pipeline. Initialization discovers the microscope/source format and component
metadata. Compile and run actions are disabled until their prerequisites are
met.

When the execution endpoint is disconnected, the Compile button becomes
**Connect**. Click it to prepare the endpoint; it shows **Connecting…** while
startup is in progress and returns to **Compile** once connected. You can
connect before adding or initialising a plate.

**Run** requires both a compiled selection and a connected execution endpoint.
It is disabled during startup or disconnection, even if a compiled plate remains
selected. During execution, the same control provides **Stop**; stopping controls
remain available if the endpoint becomes unavailable.

Plate Manager code mode records whether its document represents all plates or
only the current selection. Applying a selected document preserves unselected
dataset rows. Its global configuration still applies across the session, so
editing that part can also affect unselected plates. Read a new document if you
need to change which plates the edit covers.

While one plate runs, you can initialise another plate, edit its configuration
or pipeline, and submit it for compilation. Compilation can wait in the server's
queue until the running job finishes. Initialization and compilation temporarily
protect the affected plate's declaration; other plates remain editable. The
running plate's progress remains visible while you work on another plate.

Pipeline Editor
---------------

The editor shows the ordered steps for the selected plate. Add, remove, reorder,
or edit a step; open the function-pattern editor to choose callables and
parameters. The code projection contains the same ``PipelineConfig`` and
``FunctionStep`` declarations and can be used to inspect or share the workflow.

The Pipeline Editor code document is a complete ``PipelineDocument``.
``pipeline_steps`` is required. ``pipeline_config`` may be omitted when the
default ``PipelineConfig()`` is sufficient. An individual step or config editor
has its own smaller nominal code document. Code mode is not a parallel script
format; applying it updates the same live ObjectState-backed object shown by the
forms. Applying a complete pipeline document synchronises that declaration.
Unchanged and unambiguously edited steps retain their live history while added
and omitted steps update the collection. Applying the document also advances
the saved baseline for the reconciled pipeline, steps, and nested function
parameters; the Pipeline Editor does not require a separate Save action.

The function browser and local MCP authoring tools read the same callable
catalogue from the execution endpoint. After the initialized main window
appears, the desktop prepares that endpoint and begins loading its catalogue in
the background. If loading is still in progress when the browser opens, it
displays the request state while the catalogue is prepared asynchronously.
Selecting a function transfers only its exact callable reference to the
authoring process; it does not rebuild the catalogue there.

.. openhcs-gallery:: ui-function-selector

List previews
-------------

The ``list_previews`` section of UI configuration controls the Plate Manager
and Pipeline Editor summaries. It sets the default wrapping behaviour, includes
or hides detail lines and modified settings, and shows collections compactly
or in detail. Saving applies the same display policy to both panels immediately.

Click the arrow beside a plate or step to switch that row between wrapping to
the panel width and horizontal scrolling. This choice overrides the shared
default for that row and survives list refreshes and reordering. Changing the
shared default leaves explicitly chosen rows as they are. Indented guide marks
repeat beside each wrapped line of the settings summary to keep it visually
attached to its plate or step.

The editors and code mode retain the full values regardless of how compact the
preview is. Exact fields and defaults are listed in
:doc:`../reference/configuration`.

Image and metadata browsing
---------------------------

The Image Browser filters source and output references by discovered plate
components. Its viewer tabs come from registered streaming configurations.
Using a Napari or Fiji action also needs that integration's optional dependencies
and runtime; a visible button does not establish that the runtime is ready.
Metadata views show the source projection used by compilation; fix incorrect
source metadata before running a pipeline.

Configuration and diagnostics
-----------------------------

Global Configuration sets application defaults. Plate/pipeline and step forms
can override inheritable fields. The Log Viewer, progress surfaces, debug
inspector, and optional system monitor help distinguish initialization,
compilation, and execution failures.

Tools
-----

The Tools menu includes custom-function management and analysis consolidation.

Agent navigation
----------------

An attached MCP agent should navigate semantically:

1. list running windows and ObjectState scopes;
2. read the Plate Manager state surface to identify selected/source/output rows;
3. open or focus the relevant window/scope;
4. list its code documents or fields rather than guessing widget labels;
5. validate code, then apply with the current revision token;
6. dispatch semantic init/compile/run actions and poll operation/state surfaces.

To select a manager item through MCP, use that manager's window identity and
the item identity from its state surface, then check the current selection
before invoking an action. Opening a plate's configuration window does not
select its Plate Manager row.

Window focus and field navigation are reported separately. A configuration
field request selects the tab whose declared ObjectState scope owns that path.
If no owner accepts the field, the window may still be focused, but the request
reports that the target was unsupported instead of claiming it was navigated.
Overlapping owner claims are a declaration error; the driver does not pick the
first tab. A navigation dispatch can precede form readiness; check the completed
operation and its ``target_exposed`` result before treating the field as visible.

The stable ``main_window`` identity targets the workspace and status bar. With
the default ``widget`` capture scope, pane identities target their own widgets;
``window`` capture scope renders the enclosing Qt window instead. Open
transient dialogs are listed separately. Window snapshots and the widget tree
are useful for orientation or diagnosing a missing semantic surface. They are
not configuration authorities.
The live ObjectState field help, code documents, state surfaces, and declared
UI actions own meaning.

Do not confuse the **desktop window layout** with an **experimental plate
layout**. The latter maps wells to treatments, controls, concentrations, and
replicates after measurements have been produced.

Continue with :doc:`intro_stitching` and
:doc:`configuration_reference` for the workflow and configuration mental model;
use :doc:`../reference/configuration` when you need an exact field or default.

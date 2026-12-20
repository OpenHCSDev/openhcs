Code/UI Interconversion System
==============================

Overview
--------

OpenHCS supports live bidirectional editing between UI state and Python code.
The goal is not to maintain two independent representations or to export a
script that is later re-imported into a passive GUI. The goal is to expose one
ObjectState-backed workflow through both interactive UI controls and reviewable
pycodified code documents. ArrayPipe owns the shared pipeline documents,
session, editor and MCP workflow; formbridge owns toolkit-neutral bridge
contracts, and pyqt-reactive owns Qt projections. OpenHCS supplies the active
application, microscopy configuration and product-specific actions.

The practical model is a reflected object system. Objects that are reflected in
the UI are backed by typed ObjectState scopes, fields, or code-document
projections. A user or agent can edit those objects through form controls,
field-level ObjectState tools, or code mode, and the accepted edit applies back
to the running UI state. Bridge code-document apply has revision, confirmation,
and snapshot protection. Field-level mutation is a narrower operation with a
request token but no base-revision guard, so it requires a fresh read and
immediate post-mutation verification.

This lets a user or agent:

* inspect and edit pipeline/config state in the UI;
* read the same state as Python code;
* check the edited declarations before applying their UI state handoff;
* use revision-protected bridge apply to update the running UI;
* preserve provenance through ObjectState snapshots, branches, dirty markers,
  and time travel.

Current Authority Model
-----------------------

An agent's bridge-backed code-document edit follows this path:

.. code-block:: text

   ObjectState scopes and typed UI services
       -> code document projection
       -> reviewed Python edit
       -> validation
       -> revision-checked apply
       -> ObjectState update + snapshot/provenance

ObjectState is the UI state authority. Code documents are typed projections of
that state. Raw widgets and temporary editor files are not semantic
authorities.

If an object is reflected in the UI, agents should first look for its typed
ObjectState scope, state surface, code document, or semantic UI action. Generic
widget scraping is a fallback for interaction mechanics, not the model of the
application.

Code Documents
--------------

A code document is a named projection of an ObjectState-backed UI surface.
The dataset-manager orchestrator document used by Plate Manager, for example,
projects selected dataset paths, pipeline data, and relevant configs into
pycodified Python.

These editing paths project the declaration owned by the edited surface.
Pipeline code uses ``PipelineDocument``; configuration and individual
step editors use their config/step document authorities; ArrayPipe's dataset
manager uses a shared multi-dataset aggregate that composes each dataset's
pipeline values. Generic window drivers, bridge DTOs, and editor widgets project
those documents.

Coverage is declaration-driven. Adding a Code action must add or inherit its
document contract at the same owning declaration boundary; generic catalogs
discover registered providers. Do not add a second button-to-document table,
copied export-name list, type switch, or fallback chain. A document's field
names, rendering, parsing, validation, and apply semantics come from that one
nominal owner.

Code mode is therefore a live editing surface over the same UI object graph. It
is useful when structured Python is clearer than clicking through nested forms,
and its bridge-backed apply path uses ObjectState revision checks, validation,
snapshots and UI status updates. A local editor callback does not acquire those
bridge guards merely by implementing a window driver.

Trusted Python, not a sandbox
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

Python source documents are executable code. ``PipelineDocumentCodec.from_source``
reads a ``PipelineDocument`` through ``PipelineStepsDocument`` and PyCodify's
``SourceDocument.from_source``. That inherited reader calls
``exec(compile(source, ...))`` before extracting and validating the public
assignments. Syntax or declaration checks do not make that execution a sandbox.
Only load source whose imports and Python behavior you trust.

The dataset-manager bridge adds an AST/import policy before execution, but its
``UiCodeDocumentExecutionService.validate_source`` still executes the admitted
Python before validating the resulting payload. Even the bridge's validation
operation can therefore run imports and constructors; it is not a side-effect-
free preview. Apply separately checks confirmation and the current revision,
then validates the source and hands the resulting public declarations to the
snapshot-backed ObjectState operation. Those guards protect the declared state
handoff, not arbitrary Python effects outside it.

By default, the dataset-manager source policy admits ArrayPipe and the active
application's import roots, plus specifically declared external value types.
Other processing imports must match the endpoint's exact catalogue entries.
That AST admission pass retains typed catalogue references. Execution resolves
those selected references and evaluates the remaining admitted Python imports.
Replacing the allowed import roots changes this admission rule. The
resolved-reference cache retains the registered callable's identity and
execution contract when the UI later exports it; that export does not register
a second native function.

The formbridge window driver exposes live writability and declaration-normalised
source comparison. Its default revision token hashes the rendered clean source.
Source comparison uses the registered codegen provider when a declaration type
is available; without that provider/type, or when normalisation raises a syntax,
type or value error, it compares the source text directly. The driver's
validation and apply callbacks remain separate from this comparison.

ArrayPipe's Qt application supplies the declaration-specific normalisers. Its
pipeline normaliser calls the same executable document reader described above;
normalising source is not a side-effect-free validation operation. The shared
Pipeline Editor reports writability from its current dataset and separately
requires a selected dataset when its workflow applies the document.

WindowManager's driver registry and the UI bridge's document-provider registry
are separate. The bridge catalogue enumerates registered providers, not every
window driver or Code button. The dataset-manager bridge provider supplies its
own summary, validation and apply guards; its admission is not a call to the
window driver's writability method. Its read operation forwards the requested
clean/full mode through the dataset-document renderer to the aggregate payload
formatter. The returned source's content hash and the snapshot provider's
revision token are separate fields; the source hash is not that apply token.

Agents should use the code-document tools rather than scraping widgets:

* list available code documents;
* read a code document, optionally as sparse clean source;
* validate edited source against the document policy;
* apply edited source with the observed revision token;
* inspect the returned snapshot, undo target, revision token, and status.

Revision tokens prevent stale edits from overwriting newer UI state. If the UI
has changed since a document was read, agents should re-read, re-validate, and
apply against the current revision.

ObjectState Scopes And Fields
-----------------------------

ObjectState stores UI-editable values in typed scopes. Field projections expose:

* raw stored values;
* resolved inherited values;
* dirty/default markers;
* provenance and scope identity;
* field descriptions from the underlying Python type.

Field help reflects the declaring type through python-introspect's enum-input
and annotation-choice projections.

ObjectState field mutation is the narrow projection for one field; a code
document is the revision-protected projection for a related configuration or
pipeline change that is clearer to review as Python.

These two write paths do not have identical concurrency contracts. A code
document apply requires its observed base revision, has an explicit confirmation
policy, rejects time-travel edits unless opted in, and returns pre/post/undo
snapshot facts. A field mutation carries a correlation token echoed by its
receipt, but no base revision. The field-mutation dispatcher does not use that
token to deduplicate requests, so reusing it is not an idempotent retry
contract. Before a field mutation, confirm the UI is at branch head,
re-read the exact field and scope, apply one small approved change, then re-read
the field and related state surface. Prefer a code document when related fields
need one validated Python change or concurrent UI edits are plausible.

``ObjectStateRegistry.atomic`` and ``atomic_success`` coalesce history snapshots.
Their bookkeeping does not itself roll back live field values if an edit fails.

UI-owned and headless boundaries
--------------------------------

The UI bridge projects typed agent mutations into the visible desktop
ObjectState. Its state surfaces, code documents, selection-revision
tokens, semantic actions, and operation status all refer to that same running
object graph. Keeping a visible workflow on this path preserves Plate Manager
rows, snapshots, selected state, status projection, and output auto-add
behaviour.

The bridge descriptor, request, response, and discovery heartbeat carry the
same OpenHCS application identity declared for execution endpoints. Both the
bridge protocol and the exact OpenHCS version must match before a request can
reach UI state. A client advertising a different application identity, version
or protocol is rejected before UI dispatch. The gateway also checks the response
schema and request ID before returning its payload.

Headless sessions are different. They can compile and execute pipelines, but
they do not update the visible Plate Manager state unless the workflow is routed
through the UI bridge.

Round-Trip Expectations
-----------------------

Round-trip fidelity means:

* generated code imports each declaration from its owning package: ArrayPipe
  for generic pipeline types and OpenHCS for microscopy types and functions;
* lazy-dataclass fields are rendered from raw values, not resolved inheritance;
  clean mode applies omission rules, while full mode can spell inherited
  ``None`` explicitly;
* explicitly edited fields map back to typed ObjectState fields;
* validation checks syntax, imports, types and document policy before the
  planned ObjectState handoff; source evaluation itself still executes Python;
* apply returns enough snapshot/revision data to audit or undo the change.

Function parameter order is projected by python-introspect from the function
signature for both clean and full code views. ArrayPipe's callable formatter
supplies its semantic equality rule and whether signature defaults should be
omitted;
extra keywords retain their supplied order after the declared parameters.

When a nested function ObjectState exists, formbridge projects its current
values into the function pattern, including groups whose panes are not visible.
Step-code application uses that same pattern-reconciliation path before
refreshing the panes. A child state can be retained when its function authority
and editable parameter surface are unchanged and its reconstruction still
preserves the declared kwargs. Adding or removing an explicit keyword can
change that surface. A restored child may also carry an older flattened schema
even when the callable surface matches. In either case the generic owner
rebuilds the child at the same scope; failure to round-trip the replacement is
an explicit error rather than a lossy state handoff.

Step-code updates use the form's normal change dispatcher. The tabbed window
schedules a tab refresh from form changes; state/resolved-change callbacks also
refresh its dirty markers. Applying step code does not itself mark the saved
baseline: Save writes pending tab edits, invokes the step's save operation, then
marks the managed state saved. A complete pipeline apply instead calls the
session's pipeline-document operation, which commits the active pipeline, step
and function-state tree. Generic numeric controls in pyqt-reactive likewise own
locale-aware decimal presentation
without changing the stored numeric value or creating an OpenHCS-specific
display formatter.

If a field's meaning is unclear, use ObjectState field-help tools or config
schema reflection before editing. Do not infer behaviour from widget labels or
raw ``None`` values.

Related documentation
---------------------

- :doc:`../user_guide/code_ui_editing` for the task-oriented round trip
- :doc:`../user_guide/mcp_clients` for client setup and safe attached-agent use
- :doc:`../concepts/core_model`
- :doc:`system_overview`
- :doc:`pipeline_compilation_system`
- :doc:`../development/runtime_system_assembly_rules`
- :doc:`../guide_for_biologists/domain_expert_onboarding`

The installed MCP knowledge base projects these sources through its registered
document manifest; it is not a second prose authority.

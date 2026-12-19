Code and UI editing
===================

The desktop forms and generated Python are two projections of the same live
ObjectState-backed declarations. Pipeline code contains ``PipelineConfig`` and
``FunctionStep`` values; it is not a separate GUI model.

Use the code view attached to the relevant window or scope. A typical round
trip is:

1. edit a pipeline or configuration in the form;
2. open its code projection and inspect the generated declarations;
3. edit the code and apply it;
4. resolve any validation error before the live state is replaced;
5. compile again before execution.

Choose the document that owns the edited object. Pipeline Editor projects one
complete ``PipelineDocument``; a step editor projects one ``FunctionStep``; a
configuration window projects its typed config; the Datasets window projects
the multi-plate aggregate. The available Code controls and MCP document catalog
are discovered from those nominal owners rather than a copied button list.

Select a plate before applying a Pipeline Editor document. Its local window
driver reports ``writable=False`` without a selected plate, and the pipeline
apply callback requires a selection. Bridge catalogue availability is reported
by each registered provider; inspect that provider's summary rather than
inferring its policy from the local window driver.

Datasets bridge documents carry a selection scope. An all-plates
document represents the complete plate collection, so applying it synchronises
that collection. A selected document updates the named plates and leaves the
others in place. For a selected bridge apply, forward the selection mode and
scope IDs returned by the read; the payload guard compares its plate IDs with
the submitted scope. Read a fresh document before choosing a different scope.

You can apply a selected document for an idle plate while another plate runs.
Keep the exported global declaration unchanged to preserve any existing global
draft. A submitted global change affects shared defaults; its definition guard
blocks pending initialization or compilation on any plate, not execution alone.
An all-plates document keeps its whole-collection commit semantics. Removing a
plate has a stronger guard: initialization, compilation or execution on that
plate prevents deletion.

Pipeline Editor code must define ``pipeline_steps``. You may omit
``pipeline_config`` when the pipeline uses the default ``PipelineConfig()``;
generated code includes the explicit assignment again. Provide
``pipeline_config`` when the pipeline needs non-default source, processing,
viewer, or materialisation settings.

Reuse the exact imports shown in generated code. For MCP/UI-bridge Datasets
documents, external processing imports must match the execution endpoint's
catalogue, including ``skimage.filters.edges.sobel``. The bridge resolves the
selected catalogue wrapper, preserving its processing contract and runtime
controls, and rejects wildcard imports. Local window callbacks execute trusted
Python through their own workflow rather than this bridge AST import policy.

Channel-grouped patterns may combine individual functions, ``(function, kwargs)``
pairs, and lists of functions. Explicit per-function settings, including dtype
conversion and slice-by-slice execution, remain part of the code/UI round trip.

Generated function parameters follow the function's declared signature order,
matching the form's parameter order. Extra keyword parameters follow the
declared parameters in their supplied order. Decimal fields use compact,
locale-aware text, so a value such as ``99.8`` remains readable without changing
the field's configured numeric precision.

Applying a complete Pipeline Editor or Datasets code document reconciles
the submitted declaration with the live ObjectState graph. Unchanged declarations
and unambiguously edited occurrences can retain their scope tokens across
reordering; added occurrences receive new scopes and omitted occurrences are
removed. Ambiguous duplicate edits receive new scopes instead of inheriting state
by list position. Retained, reusable child states keep their history; a changed
parameter schema can require rebuilding a child at the same scope. Equivalent
callable wrappers and explicitly written signature defaults do not create false
occurrence replacements.
Inspect the apply result and receipt; do not assume that equivalent declarations
automatically suppress state changes or snapshots across every surface.

For the Pipeline Editor, a successful code apply is also the commit action. It
advances the saved baseline of the reconciled pipeline, each active step, and
each nested function parameter state. There is no transient post-apply pipeline
value waiting for a separate Save button. A step or configuration editor that
provides an explicit save action retains that smaller editor's normal dirty-state
workflow.

After applying step code, inspect its function fields directly. An occurrence
can keep its existing child state when its function and editable parameter
surface are unchanged and its declared kwargs round-trip through that state.
Adding or removing an explicit keyword can change the surface. A changed surface
or a stale state that loses kwargs causes replacement at the same scope;
unrecoverable round-trip loss is reported rather than silently using defaults.
Changes made in a function form also appear when you reopen its Code view,
including changes to a group that is not currently selected in
the function list.

.. openhcs-gallery:: lazy-inheritance

Clean and full source
---------------------

Both modes render raw stored values, not resolved inheritance. A clean document
keeps inherited/default lazy fields sparse, which is normally the best form to
edit and share. Full source includes raw constructor fields and can explicitly
write inherited fields as ``None``; it does not replace them with their effective
values. Inspect resolved values separately in the form or ObjectState inspection
surface.

Safe apply and recovery
-----------------------

Use only trusted source: importing a pipeline document executes Python to obtain
its public assignments before declaration validation. Validation is not a
sandbox, and rejected code may already have produced top-level side effects.

For MCP/UI-bridge code edits, read the document's revision token, validate the
declaration, review the intended change, then apply against a freshly read
token. If the UI changed in the meantime, re-read and reapply the edit rather
than overwriting the newer state. Inspect the returned snapshot/revision facts
for audit and undo; branches and time travel should be inspected before editing
a non-head state. Local window-driver callbacks do not automatically acquire
the bridge's revision and confirmation checks.

An asterisk on a form label signals unsaved own or inherited changes;
underlining means the raw field differs from its signature default. An inherited
value can resolve while its raw lazy field is ``None``. Pipeline Editor code
apply saves the reconciled states' baselines, not an ancestor's unsaved draft.
A child can therefore retain its asterisk until the owning ancestor is committed.
On surfaces with an explicit save or commit action, use that owning action where
persistence is required.

For an attached agent, follow :ref:`openhcs-task-authorization`: routine edits
within existing task authority do not need another approval request. Read,
explain, re-read, validate, apply with the fresh revision and declared
confirmation policy, retain the receipt, then inspect the relevant state
surface. Small field-level ObjectState mutations have a request token but no
base-revision guard. The token labels the receipt; it does not deduplicate
repeated field mutations. Use them only after a fresh field read and verify
immediately afterward. Prefer a code document when related declarations should
be validated and applied together.

pycodify owns generic Python source serialization and import/collision handling.
ArrayPipe owns ``PipelineDocument`` and the shared code/UI drivers that connect
scope identities to pipeline declarations; formbridge supplies the generic
code-document and ObjectState bridge contracts. OpenHCS supplies the microscopy
application and its desktop integration. The document path executes trusted
Python, validates the resulting public declarations, then applies them through
the owning state handoff.

See :doc:`../architecture/code_ui_interconversion` and the pycodify package
documentation for the two sides of the boundary.

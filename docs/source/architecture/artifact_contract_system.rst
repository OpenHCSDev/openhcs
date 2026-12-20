Artifact contracts and planning
===============================

Artifacts are typed semantic values that can enter a callable from sources,
metadata, main flow, or a prior runtime producer. Their architecture is separate
from Python parameter names and storage paths. ArrayPipe owns the generic
artifact contracts, compiler, runtime store, and materialisation machinery.
OpenHCS supplies microscopy payload semantics and CellProfiler module
translation on that same path.

Declarations
------------

``ArtifactType``
  A nominal semantic family. Core declarations include special
  side-channel values, images, object labels, measurements, object lineage and
  relationships, tables, spatial grids, spatial graphs, and metadata. An
  external resource path is a typed setting/source binding, not an artifact
  family. A file bundle is a materialisation format over a declared special
  artifact.

``ArtifactSpec`` and ``ArtifactSpecRef``
  A named input or output declaration and its stable semantic reference.
  Measurement declarations may also carry a nominal feature-vocabulary owner;
  the CellProfiler recording policy requires one. Consumers querying that
  vocabulary use its owner instead of reconstructing semantics from an
  invocation name.

``CallableContract``
  Declares callable-level artifact inputs and outputs alongside processing and
  runtime behaviour. Its ordered ``ArtifactSpecCollection`` values are the
  generic callable ABI authority.

``CellProfilerModule.invocation_callable_contract``
  The module declaration resolves active ``SettingToKeywordBinding`` values and
  leaf hooks for one parsed invocation, then returns a ``CallableContract``
  containing the exact input and output specs. There is no separate
  ``CellProfilerModuleArtifactContracts`` mixin in the current source.

The callable contract validates artifact relations. The CellProfiler module
also validates its setting-derived names, source availability, grouping
sources, and module-specific relations before the invocation reaches generic
compilation.

Relations and cross-artifact subject identity
---------------------------------------------

``ArtifactSpecRelation`` is the nominal owner for semantics that connect one
target artifact declaration, whether input or output, to an exact
``ArtifactSpecRef``. Relation leaves expose hooks for group scope, source
context, materialisation identity, measurement subject, and artifact-member
subject. Generic planners and materializers call those hooks; they do not branch
on a callable name, artifact filename, feature-column spelling, or concrete
relation subclass.

Object-scoped tables and feature-bearing artifacts use the same declared object
subject without flattening their different local schemas:

``ObjectMeasurementSubjectRelation``
  Binds one measurement row's local identifier to an exact object-label output.
  Declarations without an ``id_field`` still own the measurement subject but do
  not project a row-identity binding for runtime viewer linkage.

``ObjectArtifactMemberSubjectRelation``
  Binds one feature-bearing artifact member's local identifier to that same
  object-label output. A self-owned object-label output can declare the relation
  without adding a dependency edge to itself.

When a relation declares a local identifier, it projects an
``ObjectArtifactSubjectBinding``. The binding derives one producer-scoped
subject token from the referenced object declaration and keeps each target's
local identifier field on its own declaration. Thus a measurement row and
several disconnected path members can represent one object without copying
aggregate measurements onto every path or fabricating combined geometry.

``ArtifactOutputPlan.relations`` preserves these declarations through
compilation. Runtime artifact materialisation passes the exact output plan into
the registered writer. The microscopy label-mask and spatial-graph ROI writers
query its binding and add framework-owned subject metadata beside ordinary
features. The graph ROI writer accepts two-dimensional paths; this does not
make every artifact format a linked ROI format.

ROI archives retain that metadata in their per-member sidecar. Napari's shape
projection keeps the subject token and row identifiers in layer metadata,
removes the framework keys from visible feature columns, and rejects mixed or
incomplete subject bindings. Its selection index matches compatible native
feature rows by subject token and identifier; geometry, feature values,
selection, colours, and layer order remain on the native layer owner.

Relation ownership is generic; another writer or viewer must implement the
corresponding projection. A new cross-artifact linkage belongs on an
``ArtifactSpecRelation`` leaf and its owning declarations; it must not be
recovered later by matching column names, display labels, output paths, or assay
vocabulary.

Measurement source provenance
-----------------------------

Measurement-row projection uses declared ``SourceImageProvenance`` for source
image names and axis values such as well, site, channel, z-index, and timepoint.
Empty rows or absent runtime provenance are left unchanged. A nonmissing
canonical ``slice_index`` selects that plane's metadata, with scalar source
metadata filling missing fields. Rows without an index use scalar context;
when per-plane provenance exists, the helper rebuilds that context through
``common_source_component_metadata`` rather than selecting the first plane.

When both runtime and producer supply an axis coordinate, their string values
must agree or projection raises. Missing runtime coordinates do not invalidate
producer-supplied values. Source-image names have a different merge rule:
existing nonmissing producer names are retained, while runtime provenance fills
missing names when exactly one source image can be projected for the row.

Persistence names have their own materialisation policy. Source-derived names
and artifact-owned aggregate identities are distinct paths through
``RuntimeArtifactMaterialization._analysis_identity``. The aggregate form uses
the execution axis, fixed non-partition scope components, output key, and step
position rather than a representative plane. Measurement-row coordinates remain
separate from that descriptor.

Compile-time previews expose a ``shared_output_stem`` and representative
candidate paths for each applicable materialisation format. Runtime payload and
source metadata can refine names and add outputs; these candidates are not a
final file manifest. Each writer derives its own candidate paths from the base
path, rather than presenting an ROI-shaped path as though it were also CSV.

Callable ABI versus semantic artifacts
--------------------------------------

The ``special_inputs`` decorator names callable ABI slots. They do not by
themselves declare artifact types, producers, materialisation, or runtime-store
identity.

Semantic ownership comes from ``artifact_inputs`` and ``artifact_outputs`` on
the callable. A CellProfiler module derives those declarations through its
nominal module type; it does not attach a parallel artifact contract. Storage
paths are a compiled consequence, not the artifact's identity.

Forward planning
----------------

For each step, ``ArtifactDeclarationStepContext`` carries source declarations,
available producers, main-flow identity, and step identity. Invocation contract
providers may replace a public callable with a compile-only runtime contract
while retaining the ordinary public declaration at the boundary.

Artifact extraction advances an ``ArtifactGraph`` for the current step's
function pattern. The graph owns
producer identity, artifact kind, invocation ownership, grouping scope, and
materialisation relationships within that pattern; the forward step context
carries available producers between steps.

When a native callable produces ordinary main flow without a named image
artifact, ``unnamed_main_flow_artifact_name`` gives that producer a
deterministic compiler-only identity. The identity lets a later artifact-owned
consumer inherit the exact producer and group scope without generated-name
prefix matching or a CellProfiler-specific branch.

At pipeline start, ``pipeline_input_artifacts()`` declares implicit flow for the
active domain's registered primary-plane artifact types when no explicit primary
source declaration supplies it. A first-step consumer or a step selecting
``ReadPipelineStart`` can therefore inherit its source scope without referring
to an earlier step. Explicit source bindings keep their own declared identities.

``MainFlowStackOutputSpec`` declares that an image output retains its input's
stack axes and source lineage. Its binding hook resolves the current main-flow
source into the ordinary artifact relations. The generic invocation provider
queries output declarations; it does not identify particular analysis functions.
Template cropping and Skan visualization use this shared declaration.

A known collapsed component scope is distinct from an unknown scope. The
invocation's processing contract declares whether its assembled image-stack
axis is reduced. This is separate from the family's nominal ``StackAxis`` role;
see :doc:`component_system_integration`. After a channel composite, an artifact
such as tile positions belongs to the shared output; the planner keeps that
scope ungrouped. A representative channel in the image's storage filename does
not create a new execution group. For step-output dependencies, runtime pattern
discovery uses producer manifest paths rather than every file left in a shared
storage directory. Other input dependencies may supply source-projection paths;
directory discovery remains the fallback when neither supplies a path set.

Satisfaction and exact selection
--------------------------------

The path planner decides how each input is satisfied:

- source binding or source metadata
- main-flow payload
- metadata already present in the context
- a runtime artifact plan backed by a prior producer

``ArtifactPlanKeySelector`` selects declared plans in declaration order. An
input satisfied outside the runtime store is correctly absent from the runtime
plan map. A plan that is present must match the declaration's exact artifact
reference; type/name mismatches fail compilation.

Source binding, metadata, main-flow, and runtime-store satisfaction are
compiler decisions represented by source plans and invocation input edges.
They are not declaration partitions. Compiled invocation plans, rather than a
second declaration object, also own which declared outputs are active.

Invocation occurrence identity
------------------------------

``ArtifactSpecRef`` identifies the nominal input/output plan role, artifact
type and name. It does not identify repeated occurrences of that artifact in
one function pattern.
``InvocationArtifactInputProjectionKey`` adds the exact
``FunctionInvocationKey`` and zero-based input index. One
``InvocationArtifactInputEdgePlan`` is stored for each such occurrence and
records:

- the exact declared ``ArtifactSpec``
- an optional prior-producer ``ArtifactInputPlan`` and runtime projection
- an optional ``MainFlowInputProjection`` when the occurrence consumes ordinary
  main flow

This is why two callable parameters can consume the same semantic artifact
without collapsing into one edge. ``CompiledStepPlan.artifact_inputs`` remains
a semantic-reference-keyed plan map; exact duplicate occurrence identity lives
on the compiled invocation edges.

Implicit main-flow projection
-----------------------------

An unstored invocation edge consuming ordinary main flow carries
``storage_plan=None`` and a non-``None`` ``main_flow_projection`` in one of two
explicit modes:

``MainFlowInputProjection.COMPLETE_PAYLOAD``
  The invocation has one main-flow reference and consumes the current payload
  as a whole.

``MainFlowInputProjection.DECLARED_SOURCE_IMAGE``
  The current payload represents multiple declared images and the invocation
  selects the image named by its artifact declaration.

Compiled plans
--------------

``CompiledStepPlan.artifact_inputs`` and ``artifact_outputs`` contain typed
``ArtifactInputPlan`` and ``ArtifactOutputPlan`` objects. Plans add runtime
addresses, producer edges, group scopes, and materialisation targets while
preserving semantic references. ``InvocationArtifactInputEdgePlan`` supplies
the occurrence-level authority described above.

Runtime
-------

``RuntimeValue.normalize_for_execution_scope`` normalises a value against its
compiled output plan, checks artifact and execution identity, and validates the
payload. ``RuntimeValueStore`` records values under ``ArtifactKey`` with an
explicit backend location; compiled-plan validation and store insertion are
separate APIs. Consumers resolve typed queries derived from compiled input
edges.

An explicit store replacement changes a key's current binding. Retained
observations preserve write order, but they are not an unbounded history:
retiring dead payloads leaves empty observation slots, and clearing the context
empties the stream.

Materialisation is a plan over an artifact declaration. It is not a side effect
of naming a Python return value or applying ``@artifact_outputs``.

When an image result selects source planes, ``SelectedPlaneImageOutput`` carries
the resulting array and ordered source indices. The runtime resolves this
through ``SourceProjectedImageOutput`` before storage, validating bounds and
cardinality and attaching the selected source provenance. Materialisation reads
that declared provenance; the first position in the selected array does not by
itself identify the first input plane.

Runtime availability versus persistence
----------------------------------------

An output contract first makes a typed value available to the compiled graph.
If a later step consumes it, the runtime store supplies that value under its
exact artifact identity. This is runtime dataflow, not a request to write a
user-facing file.

Persistence is a separate compiled decision. An ``ArtifactSpec`` may carry an
explicit materialisation contract; nominal artifact-type strategies may add
terminal or viewer-only materialisation. The compiled materialisation policy
also controls whether persistent runtime-artifact storage is enabled.
``StepMaterializationConfig`` separately checkpoints the ordinary
main-flow image result. Inspect ``ArtifactOutputPlan.materialization`` and the
step's compiled materialisation plans to learn what will actually persist.

Authoring boundary
------------------

Artifact behaviour belongs to the owning artifact type, callable contract,
CellProfiler module leaf or mixin, or nominal planning/runtime strategy. The
compiler, executor, exporter, and UI consume those declarations rather than
owning copied name tables. See
:doc:`../development/callable_artifact_authoring` for the corresponding
extension workflow.

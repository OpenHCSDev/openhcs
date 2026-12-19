Runtime values, stores, and projection
======================================

ArrayPipe owns the typed runtime values, stores, and projection used by OpenHCS.
OpenHCS runtime data is not limited to ndarrays. Images, object labels,
measurements, relationships, spatial grids, sparse labels, and tables carry
different invariants and projection behavior. Each family has a nominal value
type rather than a shared dictionary payload.

Value families
--------------

``RuntimeArrayPayload``
  Nominal array protocol with explicit NumPy interoperation.

image payloads
  Image data plus mask, plane-axis declaration, source metadata, spatial domain,
  and source-plane provenance.

object-label values
  Dense or sparse labeled-object domains, grouped sets, and storage/building
  strategies.

``MeasurementTable`` and ``ColumnarRows``
  Typed measurement and tabular values with row/column semantics.

``ObjectRelationship``
  Directed parent/child or other object relationships with endpoint identity.

``SparseIJVLabelRows`` and ``SpatialGrid``
  Sparse label and grid domains used by segmentation and measurement modules.

Artifact identity
-----------------

``RuntimeValue`` pairs a payload with an ``ArtifactKey``. The key contains the
semantic artifact name/type, execution-axis scope, optional component group, and
semantic identity. Persistence location is represented separately by
``RuntimeArtifactLocation``.

Invocation-selected output plans remain keyed by ``ArtifactSpecRef`` when they
enter ``RuntimeAdapterRequest``. ``CallableContract.resolve_returned_plan_values()``
binds returned positions to the exact plan/spec refs, and adapter lookup accepts
the declaration-derived ref whose key agrees with its plan. Two outputs may
therefore share a name when their artifact types differ: selection, matching,
and request lookup preserve both identities rather than collapsing to the name.

RuntimeValueStore
-----------------

Each processing context owns a ``RuntimeValueStore``. It is the source of truth
for:

- validating and recording typed values
- exact current binding by artifact key and backend location
- explicit replacement when a later producer supersedes a binding
- typed queries derived from compiled artifact edges
- ordered observations with stable cursor positions during payload retirement
- mutation-invalidated query caches

Runtime consumers resolve an exact ``RuntimeArtifactQuery``. Missing,
ambiguous, incorrectly typed, or incorrectly scoped results are errors; the
store does not guess from filenames or search a fallback chain.

Axis and group scope
--------------------

``RuntimeExecutionAxisScope`` identifies the compiled execution axis and optional
component group. ``ComponentGroupScope`` is used at declaration/plan time and
can represent ungrouped, fixed, or dynamic group selection. These scopes are
part of artifact identity rather than encoded into ad hoc path strings.

Runtime slice projection
------------------------

``RuntimeSliceProjection`` is the boundary between owned runtime values and
foreign values. Owned nominal value types implement
``RuntimeSliceProjectableValue`` directly, using explicit plane-axis and
source-identity declarations.

Owned value families cover image payloads, aligned image collections, object
labels, measurement tables, columnar rows, sparse labels, relationships, and
identity-projectable semantic values. Foreign pass-through types (ndarrays,
mappings, primitives, enums, ``DtypeConversionConfig``, and ``None``) are
declared explicitly in ``RuntimeSliceProjection.FOREIGN_VALUE_TYPES``; an
undeclared owned object fails with ``RuntimeSliceProjectionDeclarationError``.
If a new value family can carry a runtime slice, it must implement
``RuntimeSliceProjectableValue`` directly on the value type.

Function-output contextualization
---------------------------------

A callable return does not inherit context from whichever runtime value happens
to be nearby. The exact compiled output kind declares source contextualization
through the ``SourceContextKind`` capability. Its ``contextualize_output()``
method dispatches through the returned payload's ``contextualized_output`` hook
(``contextualize_value``, ``contextualize_image``,
``contextualize_projected_image``, or ``contextualize_aligned``). For an image
output, ``ImageArtifactType.contextualize_image()`` then delegates source-side
context attachment directly to the nominal source payload chosen by the output's
compiled ``source_context_source`` relation (via ``contextualize_image_output()``
or ``fill_output_source_context()``). This is a two-stage owner dispatch, not a
table of callable names or payload shapes.

An image result that already carries context may bypass derivation only when its
source identity is complete and, for a declared artifact output, its represented
source identities exactly align with the source surfaces. Otherwise the selected
source payload attaches context and validates the plane projection. Aligned
value sets preserve per-slice context and require their count to match the
declared runtime-slice axis.

Image results that select or reorder source planes implement
``SourceProjectedImageOutput``. Their leaf implementation validates the declared
selection and projects source metadata before generic image contextualization.
``SelectedPlaneImageOutput`` carries a cropped array and its ordered source
indices, preserving channel identity even when only one channel remains.

Object-label sources have a specialized image-output rule on
``ObjectLabelValue.contextualize_image_output()``. Whole-image spatial semantics
retain their declared context. Otherwise the invocation's
``RuntimePlaneOutputProjection`` owns the transformation. A full runtime-plane
projection requires the source-plane provenance count and rendered shape to
match its axis, including a depth-one axis. An invocation without a runtime
plane projection derives the existing source context without inventing that
axis. These decisions use the nominal ``ObjectLabelValue`` source and its
declared spatial/plane semantics; array rank alone is not an identity authority.

Contextualizers attach source and plane context. The compiled artifact plan owns
the artifact name and type, and the runtime store owns the resulting artifact
key. A contextualizer must not rename a value, select a same-named plan, or
coerce one artifact family into another.

Artifact kinds without the source-context capability pass through
``contextualize_artifact_output_from_projector()`` unchanged. Within the
capability, ``SourceContextKind.contextualize_value()`` also defaults to returning
the value unchanged. Image, measurements, spatial grid, spatial graph, and
object-label declarations override the relevant contextualization hooks. The
artifact declaration therefore determines projection behaviour; individual
backend result classes do not need a copied exemption registry.

Provenance invariant
--------------------

Projection cannot infer semantic slice identity from array shape. A projected
stack requires a declared runtime plane axis and complete per-slice component or
source provenance when source identity matters. Cardinality mismatches fail at
the projection boundary.

Materialized images persist that semantic metadata and their source contributors
for later workspace reconstruction. Their complete storage address is a separate
file-identity fact: it may contain a coordinate such as ``SITE`` that was needed
to name the file even when the producing operation collapsed ``SITE`` out of the
semantic projection. Reload therefore restores the persisted projection and
does not reintroduce filename coordinates as semantic provenance. When a record
has no persisted semantic metadata, the workspace loader instead attaches its
complete source metadata; the condition is metadata presence, not file age.

Adding a runtime value
----------------------

1. Add the nominal value type at the owning semantic boundary.
2. Add its artifact type/contract declaration if it is a new artifact family.
3. Register slice projection, aggregation, serialization, and materialization
   behavior that the value requires.
4. Add store/query and worker-transport tests.
5. Keep backend storage mechanics in PolyStore and generic array geometry and
   conversion mechanics in ArrayBridge.

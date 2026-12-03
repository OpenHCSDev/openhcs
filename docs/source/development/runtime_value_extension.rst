Runtime-value extensions
========================

Add a nominal payload type when new data has distinct semantic invariants.
Do not encode the family as a dictionary tag or infer it from ndarray shape.

Required decisions
------------------

1. Define the payload and its ``ArtifactType`` / spec boundary.
2. Decide how it is validated, wrapped in ``RuntimeValue``, and composed across
   slices or producer groups on its ``ArtifactType``.
3. Inherit ``RuntimeSliceProjectableValue`` (or ``RuntimeSliceIndexedValue``,
   ``RuntimeSliceInvariantValue``, or ``RuntimeSliceIdentityProjectableValue``)
   so owned payloads declare their runtime-slice projection behavior directly.
4. Add serialization, worker transport, materialization, equivalence, or viewer
   strategies only where the value participates in those systems.
5. Keep persistence location separate from its ``ArtifactKey``.

``RuntimeSliceProjection`` delegates directly to
``RuntimeSliceProjectableValue`` for owned payloads and handles foreign values
(arrays, sequences, mappings, primitives, enums) at the boundary; unrecognized
non-foreign values raise ``RuntimeSliceProjectionDeclarationError``. A value
that preserves a runtime slice must carry explicit ``RuntimePlaneAxis`` and
source-identity declarations; raw shape is insufficient.

``RuntimeValueStore`` records validated values under an artifact key and
explicit backend location. Consumers resolve typed queries derived from
compiled artifact edges. Missing or ambiguous results must fail rather than
searching paths or fallback names.

Verify store record/replace/query behavior, slice projection and aggregation,
transport round trips, and materialization for every supported backend.

See :doc:`../architecture/runtime_value_system`.

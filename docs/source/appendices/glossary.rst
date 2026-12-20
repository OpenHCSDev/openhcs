Glossary
========

.. glossary::
   :sorted:

   Artifact
      A typed result or dependency, such as an image, measurement, object label,
      relationship, table, or spatial graph. Image artifacts can also carry
      the main flow between steps.

   Artifact contract
      A callable or module declaration describing named artifact inputs and
      outputs. The compiler uses it to build producer/consumer dependencies.

   Callable contract
      The compiler-visible declaration bound to a callable: memory types,
      processing strategy, required axis roles, runtime-bound parameters,
      artifacts, adapters, and execution scope.

   Channel
      A wavelength or contrast channel, often associated with a fluorophore,
      stain, or transmitted-light acquisition.

   Compiled execution bundle
      Compiler-owned execution data: rich runtime contexts, separate worker
      transport snapshots, worker assignments, and runtime environment decisions.
      The transport snapshots do not track later runtime plan replacements.

   Compiled step plan
      The mutable compiler-owned plan for one step on one execution axis,
      carrying input/artifact bindings, conversion, memory, and device decisions.

   Compilation session
      The compiler boundary for one axis or sequential-combination context,
      tying together its resolved pipeline, source projection, and mutable
      compiled-plan map.

   Execution axis
      The component that partitions independent processing contexts, normally
      well.

   Function pattern
      A callable, a callable plus keyword arguments, a chain, or a dictionary
      that maps compiled group keys to these patterns.

   Group by
      A processing declaration that partitions already assembled arrays.
      Dictionary patterns select a pattern for each compiled group key;
      non-dictionary patterns reuse the same pattern across groups.

   Main flow
      The primary image/result stream passed from one pipeline step to the next.
      It can have a named artifact identity or a compiler-owned implicit identity.

   Materialization
      Writing a declared result through a storage or streaming backend.
      Intermediate runtime flow does not imply persistent materialization.

   Measurement
      A typed quantitative result associated with images, objects, relationships,
      wells, or a plate.

   Microscope handler
      A registered source-format declaration that owns detection, parsing,
      metadata projection, virtual-workspace behavior, and compatible backends.

   Module artifact contract
      The artifact semantics declared by a module family, including a lowered
      CellProfiler module.

   Nominal registry
      A registry rooted at an owning base declaration. Generic consumers query
      the root registry instead of maintaining copied name tables.

   ObjectState
      The first-party system for editable object state and scope-aware lazy
      configuration resolution, including saved/live parameter snapshots and
      their provenance.

   PipelineConfig
      The inheritable configuration declaration paired with an ordered list of
      ``FunctionStep`` objects.

   Processing contract
      An execution strategy such as plane-local ``Pure2DContract`` or
      whole-stack ``Pure3DContract``. The callable's complete contract also
      governs image-payload handling; array memory type is a separate choice.

   Runtime adapter
      A declared adapter for a callable's runtime invocation. It names its
      adapter parameter, declares required inputs, and builds the executable
      callable.

   Runtime value
      A typed value used during execution, including images, labels,
      measurements, relationships, and other artifact payloads.

   Site
      A field of view or tile acquired within a well.

   Source binding
      A declaration that connects a callable's semantic input to a source or
      artifact plan.

   Source universe
      A concrete source-file cohort for an execution scope, paired with the
      backend that names those files.

   Source workspace projection
      The virtual source view exposed by a microscope handler and PolyStore to
      initialization and compilation.

   Variable components
      The declaration that says what varies along the assembled image stack
      axis, such as site, channel, or Z.

   Virtual workspace
      A source/reference projection that gives disparate storage backends a
      common path-like organization without requiring local copies.

   Well
      A sample location on a plate, normally identified by a row and column such
      as ``A01``.

   Z-stack
      Images acquired at multiple focal depths for the same otherwise fixed
      coordinate.

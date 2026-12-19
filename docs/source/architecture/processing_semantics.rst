Axes, grouping, and processing semantics
========================================

OpenHCS image payloads carry declared plane and spatial semantics. An assembled
image stack may be 3D even when its logical inputs are single planes. Array rank
alone does not determine what the leading axis means or whether a callable has
per-plane or whole-stack semantics.

Five questions, five owners
---------------------------

Answer these questions independently for every authored step:

``variable_components``
  **What varies along the assembled array axis?** This may be site, channel, Z,
  or another declared component. It selects that configured leading-axis meaning,
  independently of nominal axis roles. In Microscopy, ``Site`` is the default
  variable component, while ``ZIndex`` carries the nominal ``StackAxis`` role;
  configuring Site assembly does not turn Site into that role.

``group_by``
  **How are inputs partitioned into execution groups?** Dictionary function
  patterns use the group identity to select a callable branch. Non-dictionary
  patterns also execute grouped inputs, using their compiled callable chain for
  each group. Grouping does not choose ``variable_components`` or redefine the
  nominal ``StackAxis`` role.

``input_source``
  **Where does the ordinary main-flow image come from?** The two choices are the
  previous step and pipeline start. A separately named source is not a third
  ``InputSource`` value: declare it as a callable artifact input and satisfy it
  through step source bindings or a prior artifact producer.

Callable artifact contract
  **Which named semantic values does the callable consume and produce?** The
  callable or module owns exact image, object-label, measurement, relationship,
  table, grid, and external-resource ``ArtifactSpec`` declarations. The compiler
  decides whether each input is satisfied by source bindings, main flow,
  metadata, or a prior runtime producer.

Materialization plan
  **Which results must survive the execution?** Runtime-store availability lets
  downstream steps consume a typed value during the run; it does not itself
  promise a persistent file. Main-flow checkpoints use
  ``StepMaterializationConfig``. Named artifact persistence comes from artifact
  output materialization and the compiled runtime-artifact materialization plan.

Related execution declarations
------------------------------

``ProcessingContract``
  Declares how a callable depends on the stack. It is an execution-semantic
  contract, not an accepted-rank annotation.

``FunctionStepExecutionScope``
  Declares axis-local execution or the parent's terminal dataset phase.
  It does not guarantee a fixed call count: dataset schedules may repeat a
  step, and completion reuse may avoid invoking its callable. Plate-scoped
  exporters are not simulated through grouping.

``ImagePayloadConsumption`` and runtime image mode
  Declare whether the callable consumes the natural payload or a composed image
  view and how that payload is presented at runtime.

Processing contracts
--------------------

``Pure2DContract``
  The result for one plane is semantically independent of every other plane.
  OpenHCS may still transport or batch a 3D array, but the contract executes and
  aggregates through nominal per-slice helpers.

``Pure3DContract``
  The callable executes once over the full declared image domain with
  whole-stack semantics, rather than splitting its plane axis.

``FlexibleContract``
  The callable supports both modes through an explicit semantic-control
  parameter. The contract consumes that control and delegates to
  ``Pure2DContract`` or ``Pure3DContract``; callers do not infer the mode from
  shape.

``VolumetricToSliceContract``
  The callable consumes a real stack and produces a collapsed plane domain. The
  contract updates payload provenance to reflect the consumed leading axis.

The processing declaration also owns whether that leading axis is collapsed
for downstream grouping. A composite reduces its input components; ordinary
stack processing does not. The compiler derives this distinction across each
callable chain rather than treating every variable component as consumed.

Callable ownership
------------------

The callable's ``CallableContract`` declares input, output, and execution memory
roles, required variable components, allowed grouping, processing contract,
runtime-owned parameters, execution scope, runtime adapter, image mode, and
artifact declarations. Runtime-owned parameters include values supplied through
artifact, configuration, context, or adapter declarations. Shared forms hide
injected objects. Explicit function-level configuration overrides and semantic
controls remain authorable: compilation binds the former before public-ABI
validation and uses the latter to select execution semantics. Source generation
preserves both, even when their inherited defaults are hidden in the form. The compiler
validates step configuration against these callable-owned constraints and stores
the resolved facts, including selected framework-local device bindings, on
``CompiledStepPlan``.

Runtime projection
------------------

When a contract requires per-slice execution, ``RuntimeSliceProjection``
dispatches through each nominal value's ``RuntimeSliceProjectableValue``
methods. Image payloads, object labels, measurements, relationships, tables,
and aligned collections retain their semantic identity during projection and
aggregation. Explicit foreign/primitive types pass through without a slice
axis; an undeclared owned runtime object raises
``RuntimeSliceProjectionDeclarationError`` rather than guessing from shape or
fields.

Common mistakes
---------------

- Treating ``group_by`` as the definition of the assembled axis.
- Confusing configured Site assembly with Microscopy's nominal StackAxis/ZIndex.
- Treating a named source binding as a third ``InputSource`` subclass.
- Treating a value's presence in the runtime store as a persistence request.
- Treating ``Pure2DContract`` as “the callable only accepts rank-2 arrays.”
- Passing ``variable_components`` or ``group_by`` directly to
  ``FunctionStep`` instead of its processing configuration.
- Adding backend-specific dispatch to core rather than extending the callable or
  nominal projection owner.

See :doc:`artifact_contract_system` for artifact satisfaction and persistence,
and :doc:`../guide_for_biologists/configuration_reference` for the configuration
inheritance scopes.

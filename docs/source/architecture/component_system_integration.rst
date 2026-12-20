Component-system integration
============================

OpenHCS's microscopy source model discovers component values for a plate.
ArrayPipe owns the generic ``AxisFamily``, complete axis-value projections, and
compiler. OpenHCS declares ``Microscopy`` and its vendor/source leaves; the
shared compiler carries their values into source universes, execution-axis
contexts, stack construction, grouping, and filtering.

The same component declarations have distinct jobs:

``variable_components``
  Determines which component values vary along the assembled image-stack axis.
  The microscopy default is ``Microscopy.Site``, through ``DefaultVariable``.
  This is separate from the nominal ``StackAxis`` role, which belongs to
  ``Microscopy.ZIndex``.

``group_by``
  Controls execution grouping separately from the assembled stack-axis choice.
  Ordinary callable and chain patterns reuse their default compiled chain for
  each resolved execution group. A dictionary pattern routes to its explicitly
  keyed chains and requires a concrete grouping axis, not ``Ungrouped``.

``sequential_components``
  Chooses component-value combinations run as ordered contexts within each
  partition. Each combination has a fresh execution context; its image-cache
  and runtime-store cleanup runs before the next. Returned observations follow
  a separate retention policy, so sequential execution alone does not bound all
  retained result memory.

``PartitionAxis`` (``AxisFamily.partition_axis()``)
  Declares the parallel execution axis that partitions independent compiled
  contexts—``Microscopy.Well`` in microscopy.

``PipelineOrchestrator.get_component_keys`` resolves the values available on a
plate. Declared source filters select the workspace projection; otherwise it
uses cached metadata when present, then the filename-parsing cache.
Axis-choice fields instead query the active family: ``VariableAxisChoices``
uses ``variable_axes()``, and ``GroupingChoices`` uses ``grouping_choices()``.
Declaring which axes may be selected and discovering which values exist on one
plate are separate jobs. Compiler stages and runtime
filters consume those declarations and source projections.

Complete component values cross internal boundaries as
``AxisValues`` keyed by the active family's axes in declaration
order. Filename parsers carry that value set in ``FilenameParseResult`` and
metadata handlers project it through ``MetadataComponentValueSet``. Missing
values remain explicit entries rather than making each consumer maintain a
separate list of axes. These value sets provide explicit string-keyed
projections at display, wire, and persistence boundaries.

See :doc:`component_validation_system`, :doc:`source_model`, and
:doc:`processing_semantics`.

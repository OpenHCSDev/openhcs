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
  Partitions assembled inputs for ordinary callable and chain patterns too.
  Those reuse one compiled callable chain for each resolved execution group;
  a dictionary pattern instead routes to its explicitly keyed callable chains.

``sequential_components``
  Chooses component-value combinations run as ordered contexts within each
  partition. Each combination has a fresh execution context; its image-cache
  and runtime-store cleanup runs before the next. Returned observations follow
  a separate retention policy, so sequential execution alone does not bound all
  retained result memory.

``PartitionAxis`` (``AxisFamily.partition_axis()``)
  Declares the parallel execution axis that partitions independent compiled
  contexts—``Microscopy.Well`` in microscopy.

Metadata caches and source projections are the authority for values available
on a particular plate. Axis-choice fields instead query the active family:
``VariableAxisChoices`` uses ``variable_axes()``, and ``GroupingChoices`` uses
``grouping_choices()``. Declaring which axes may be selected and discovering
which values exist on one plate are separate jobs. Compiler stages and runtime
filters consume those declarations and source projections.

Complete component values cross internal boundaries as
``AxisValues`` keyed by the active family's axes in declaration
order. Filename parsers carry that value set in ``FilenameParseResult`` and
metadata handlers project it through ``MetadataComponentValueSet``. Missing
values remain explicit entries rather than making each consumer maintain a
separate list of axes. String-keyed mappings are produced only at declared wire
or persistence boundaries.

See :doc:`component_validation_system`, :doc:`source_model`, and
:doc:`processing_semantics`.

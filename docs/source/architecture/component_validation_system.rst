Component validation
====================

Component declarations describe semantic microscope dimensions such as well,
site, channel, Z, and time point. Each is an ``Axis`` class declared by the
active ``AxisFamily``; OpenHCS supplies ``Microscopy`` while ArrayPipe owns
the family, name decoding and compiler validators. Subsets such as the variable
axes are family queries, and a step's absent grouping is the explicit
``Ungrouped`` declaration.

Validation decodes external names through ``AxisFamily.named`` (and
``AxisFamily.grouping_named`` for grouping spellings) and rejects
unknown or semantically invalid combinations. It checks, among other things,
that:

- variable and grouping axes belong to the family's permitted variable axes;
- grouping axes do not overlap the step's assembled variable axes;
- a dictionary pattern has a concrete grouping declaration;
- grouping satisfies each callable's declared role restrictions;
- the step's variable axes cover required callable roles;
- declared stack availability satisfies each callable's stack requirement after
  preceding transformations;
- pipeline sequential axes do not also appear in a step's variable axes.

Family membership does not establish dataset-value availability. For axis-scoped
grouped patterns, ``ResolvedPipelineDefinition.validate_source_group_domains``
calls ``validate_grouped_pattern_keys`` to compare declared keys with the
orchestrator's actual source component values. ``PipelineCompiler`` delegates
sequential/variable overlap checks to each step; ``FunctionStep`` rejects an
overlap rather than promising that every possible execution topology is valid.

Consumers should use the shared family decoding/validation helpers and nominal
``Axis``/``GroupingDeclaration`` classes. They must not maintain copied
component-name sets. See :doc:`../concepts/data_dimensions` and
:doc:`processing_semantics`.


Grouping and output terminology (transition)
============================================

.. important::

   The previous page combined stack construction, function-pattern dispatch,
   output-slot names, artifact declarations, and VFS paths. Those are independent
   systems in the current architecture.

Use these canonical pages:

- :doc:`processing_semantics` for ``variable_components``, ``group_by``,
  grouped invocation, dictionary branch selection, and ``ProcessingContract``;
- :doc:`artifact_contract_system` for semantic inputs/outputs and
  materialization;
- :doc:`pipeline_compilation_system` for one-time resolution and typed plans;
- :doc:`runtime_value_system` for runtime values and grouping scope.

``group_by`` can produce execution groups for dictionary and non-dictionary
function patterns. Dictionary keys select branches; non-dictionary groups use
their compiled callable chain. Grouping does not choose the configured assembled
axis or redefine a nominal axis role. In Microscopy, default Site assembly is
separate from the StackAxis role carried by ZIndex. Compiler stages consume the
resolved processing configuration rather than re-resolving it from ObjectState.

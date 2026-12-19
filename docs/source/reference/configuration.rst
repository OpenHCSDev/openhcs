Configuration fields
====================

Use this page to look up visible configuration fields: catalogue paths, types,
defaults, accepted values, inheritance behavior, and declaring owners. Fields
marked ``ui_hidden`` are omitted. For the mental model behind scopes and
resolution, read :doc:`../guide_for_biologists/configuration_reference`.

Each configuration owner has an authoring destination. Its field catalogue
paths are navigation paths, not literal JSON keys. For a draft or step
configuration payload, inspect ``openhcs_describe_config_schema`` and follow
``nested_schema_path`` to the required subtree. Use ``authoring_value_path``
to construct the nested value at the stated authoring destination. UI settings
use the live ObjectState route described below.

This reference is generated from the same typed declarations and introspection
used by the desktop help controls and ``openhcs_describe_config_schema``. It is
not a separately maintained field catalogue.

Global configuration
--------------------

``GlobalPipelineConfig`` provides concrete application and execution defaults.

.. openhcs-config-reference:: global

Pipeline configuration
----------------------

``PipelineConfig`` contains inheritable overrides for one pipeline.

.. openhcs-config-reference:: pipeline

Step configuration
------------------

``FunctionStep`` exposes the nested configuration families that one step may
override.

.. openhcs-config-reference:: step

Desktop UI configuration
------------------------

``UIConfig`` owns process-level desktop behaviour such as list-preview
presentation, logging, shortcuts, progress updates, execution transport, and
the local agent bridge. These fields
are edited through the UI configuration ObjectState, not ``ConfigPatch``.

.. openhcs-config-reference:: ui

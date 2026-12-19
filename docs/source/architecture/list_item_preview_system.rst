List-item previews
==================

This page moved when its generic implementation was extracted.
:external+pyqt-reactive:doc:`pyqt-reactive's list-item preview documentation
<architecture/list_item_preview_system>` owns the reusable mechanism. OpenHCS
documents only the domain declarations, adapters, and cross-package invariants
that compose it.

OpenHCS integration
-------------------

ArrayPipe owns the ``PartitionFilterConfig`` declaration family and its preview
projection. Config classes own their labels and whether an enabled member
remains visible without an explicit partition selection. ``PartitionFilterMode``
subclasses own the compact include or exclude operator. Formbridge consumes
those declarations without an OpenHCS-only formatter or a second subtype table.

``UIConfig.list_previews`` embeds formbridge's ``FormattingConfig`` rather
than redeclaring its fields. OpenHCS inherits this field from ArrayPipe's
``BaseUIConfig``. The shared main-window workflow applies that policy to Plate
Manager and Pipeline Editor at startup and after a UI configuration save. Each
manager uses the policy for both text formatting and row layout. Preview field
selection and abbreviations still come from the domain declarations; display
preferences do not change source bindings or pipeline values.

The shared policy supplies the wrapping default. pyqt-reactive owns explicit
per-row choices in the item model, the disclosure arrow, and the repeated
graphical indent on wrapped settings lines. Its manager updater reuses existing
rows during refresh and reordering, preserving their display choices. OpenHCS
does not copy these choices into pipeline declarations or a second settings
store. Native clicks and the MCP row-preview action use the same generic owner.

See :doc:`ui_services_architecture` for the current OpenHCS integration boundary
and :doc:`external_foundations` for the package ownership policy.

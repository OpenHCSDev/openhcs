Declarative windows
===================

Generic live-window discovery, registration, scope-based reuse, navigation,
and registry cleanup live in
`pyqt-reactive <https://github.com/OpenHCSDev/PyQT-reactive>`_.
See :external+pyqt-reactive:doc:`window manager usage
<development/window_manager_usage>` and
:external+pyqt-reactive:doc:`the scope-window factory
<architecture/scope_window_factory>`.

ArrayPipe supplies shared window identities, factories, ObjectState scope
selection and pipeline/execution actions. Its ``ManagedFloatingWindow`` parents
application windows to the main window; ``ManagedChildCleanupWindow`` runs the
composed widget's cleanup when closed. OpenHCS adds product-specific window
identities and microscopy actions. Their cross-package composition
is documented in :doc:`ui_services_architecture`; package ownership and
migration policy are in :doc:`external_foundations`.

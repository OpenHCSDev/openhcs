UI services
===========

`formbridge <https://github.com/OpenHCSDev/formbridge>`_ owns toolkit-neutral
reactive form models, preview formatting, help/code document models, async
execution services, and UI bridge contracts. `pyqt-reactive
<https://github.com/OpenHCSDev/PyQT-reactive>`_ builds on formbridge to own
reusable PySide6 forms, widget descriptors, responsive layouts, rich
parameter-help rendering, and window-management mechanics. ArrayPipe owns the
pipeline/session state topology and reusable Qt workflow adapters. OpenHCS
specializes those owners with microscopy state, processing libraries, and
viewer/application declarations.

Composition boundary
--------------------

The desktop is a domain composition over reusable owners:

.. code-block:: text

   OpenHCS declaration or workflow
       -> scoped ObjectState
          (working values, saved/live resolution, provenance, history)
       -> formbridge contract / preview / bridge projection
       -> pyqt-reactive PySide6 form, manager, table, or managed window
       -> OpenHCS action adapter
          (compile, execute, inspect, stream, or open domain documentation)

ObjectState owns editable state independently of a window. formbridge owns the
toolkit-neutral form, preview, document, and bridge contracts. pyqt-reactive
owns how that state is projected into generic PySide6 controls and how those
controls are laid out, refreshed, scrolled, and closed. OpenHCS decides which
pipeline or microscopy object is editable, assigns its scope and parent,
supplies domain validation and code documents, and connects semantic actions to
orchestrators.

This boundary is deliberately one-way. OpenHCS must not copy generic form
metadata, column-presentation preferences, responsive breakpoints, or window
lifecycle tables. pyqt-reactive must not import OpenHCS configuration classes or
pipeline workflows. See
:external+objectstate:doc:`ObjectState state management <how_to/manage_scopes_and_history>` and
:external+pyqt-reactive:doc:`pyqt-reactive parameter-form services
<architecture/parameter_form_service_architecture>` for the reusable owners.

Window and action composition
-----------------------------

OpenHCS declares stable window identities and routes for Plate Manager,
Pipeline Editor, Image Browser, configuration, Results, logs, and server
management. pyqt-reactive's ``WindowManager`` and ``ScopeWindowRegistry`` own
generic registration, focus/reuse, parentage, navigation, and close cleanup.
Reopening a scoped editor therefore focuses the existing window; it does not
create a second domain state or a second window registry.

Application ``RendererOperation`` declarations (``CheckForUpdates``,
``RestartApplication``, and ``ExitApplication``) own their availability,
invocation, side effects, and recovery warnings.
``SessionOperationActionProvider`` projects those operation classes directly
onto the UI bridge without a separate action enum. Session restart uses
``DesktopSessionRestart`` over the same ``DesktopRestartSession`` capture and
history restoration boundary as updates and version-mismatch recovery; its
accepted receipt precedes old-UI shutdown and requires discovery of the new
bridge afterwards.

The process configuration ObjectState scopes share one stable configuration
window. OpenHCS registers those declared scopes as routes to that window, while
its navigation driver derives the owning tab from the requested ObjectState
scope and field path. An ambiguous or undeclared field is rejected instead of
being reported as navigated merely because the window was focused. Generic
focus, readiness, scrolling, and deferred form-construction mechanics remain in
pyqt-reactive.

The UI bridge projects the complete desktop under the declared
``MainWindowWidgetIdentity`` and projects embedded panes under their own stable
identities. Registering an embedded pane with ``WindowManager`` for code-mode
or navigation support cannot hide the pane's host from the top-level window
catalog. Transient dialogs retain process-local Qt identities. A complete-window
snapshot is therefore a presentation of the same live desktop, including its
status bar; it is not another source of pane or endpoint state.

Agent DTO carrier declarations own the semantic field families shared by
window summaries, widget actions, and ObjectState field rows. Live Qt and
ObjectState services produce one typed carrier, and generic dataclass projection
builds each transport view from that declaration. Consumers do not repeat field
names in dictionaries or reconstruct dirty, provenance, value-preview, and
action semantics independently.

Form headers and field rows are likewise generic layout surfaces. OpenHCS
contributes semantic actions such as Help, Cancel, Save, Reset, and View Code;
pyqt-reactive keeps the title/help group together, pins commit actions to the
right, wraps auxiliary actions only when their real minimum widths require it,
and reserves scroll-bar space around form content. Domain windows do not carry
their own pixel breakpoint or scroll-overlap fixes.

See :external+pyqt-reactive:doc:`window manager usage
<development/window_manager_usage>` and
:external+pyqt-reactive:doc:`responsive layout widgets
<responsive_layout_widgets>`.

``OpenHCSPyQtApp`` owns the application shutdown boundary. After the event loop
returns, it closes the main window and function-catalogue service and explicitly
delivers Qt's deferred-deletion events. This destroys the native main-window
tree while ``QApplication`` is still alive; ordinary ``processEvents()`` does
not deliver those deletions after the event loop has stopped.

Table-browser composition
-------------------------

OpenHCS table browsers supply domain column declarations, row extraction,
search text, and optional context or base filtering. pyqt-reactive's
``AbstractTableBrowser`` owns the table, search/selection lifecycle, automatic
per-column filters, and user presentation state keyed by stable column identity.
Column visibility and order are therefore generic preferences rather than
Image-Browser- or Function-Selector-specific maps.

The Image Browser contributes its folder tree as context above the generic
column-filter surface and composes folder/plate selection as a base filter. It
does not rearrange the generic filter panel or implement another visibility
dialog. See :external+pyqt-reactive:doc:`the table-browser owner
<architecture/abstract_table_browser>`.

Image Browser state topology
----------------------------

For a selected plate, the Image Browser registers one
``<plate>::image_browser`` ObjectState whose parent is the plate's
PipelineConfig state. The Image Browser and FunctionStep states are siblings:
both resolve through the selected PipelineConfig and then process-global
configuration. Viewer tabs come from the registered ``StreamingConfig`` field
keys rather than a copied Napari/Fiji list.

Image Browser streaming controls are a live surface, not a Save/Cancel editor.
Each field edit advances the same ObjectState's working value and saved baseline
together, so the next image open uses the current configuration without a false
unsaved marker. This behavior is specific to that live browser surface; ordinary
configuration windows retain explicit Save and Cancel semantics.

Process configuration topology
------------------------------

``UIConfig`` is the process-global desktop declaration. Its ``zmq`` field is an
OpenHCS-owned ``OpenHCSZMQConfig`` subtype of ArrayPipe's
``CheckoutZMQConfig``, built on ZMQRuntime's generic ``ZMQConfig``; it is not
mirrored as a widget settings table. ArrayPipe's ``QtGuiRuntimeContext`` carries
the current ``UIConfig`` beside ``GlobalPipelineConfig`` as its
``pipeline_runtime`` value. The global configuration window edits their
registered ObjectState scopes. The declaration contains only
settings with real lifecycle owners: list-preview presentation,
performance-monitor sampling and presentation, progress-update coalescing,
application shortcuts, execution ZMQ,
process logging, and the local agent UI bridge. Theme, generic window policy,
plugin payloads, bridge reserve limits, and shortcut action descriptions are not
duplicated as editable UIConfig fields. The update-check preference is itself a
``UIConfig`` field consumed by the desktop update lifecycle.

``ArrayPipeMainWindow.set_ui_config()``, inherited by
``OpenHCSMainWindow``, is the live application boundary. It
first reconciles every live consumer and only then publishes the runtime-context
value and ``ui_config_changed`` signal. The system monitor applies
``performance_monitor`` through its idempotent update owner. Plate Manager
updates its execution connection declaration and the already-materialized
progress timer; a not-yet-materialized progress service receives the same value
when constructed. The main-window shortcut lifecycle validates the complete key
set before rebinding its concrete QActions and time-travel event filter. ZMQ
Manager rebuilds its scan inputs from the current transport declaration and the
bridge's actual running binding, never from an unstarted configured port.
The logging lifecycle rebuilds its owned console and rotating-file handlers from
the exact ``UIConfig.logging`` declaration. Launcher flags are ephemeral
overrides rather than persisted mirrors. Log discovery derives its directory
from that same live declaration, so changing the location does not require a
second registry or copied path setting.

The ``list_previews`` field embeds formbridge's generic ``FormattingConfig``
policy. The main window gives that policy to both manager panels on startup and
after a save. The generic manager refreshes its formatting and wrapping default
together; OpenHCS does not maintain a second collection of preview rules or copy
the configuration's fields into panel-specific settings. Explicit row overrides
remain owned by the item model; see :doc:`list_item_preview_system`.

``ArrayPipeMainWindow._reconcile_ui_bridge()`` owns bridge enable/disable and
exact configuration reconciliation. An unchanged running configuration is a no-op.
A changed configuration stops the old server and starts a candidate; factory or
partial-start failure cleans the candidate and restarts the prior server before
the error reaches the save transaction. The outer UIConfig handoff similarly
reapplies the prior configuration if any later live consumer rejects the new
one.

Both process configuration roots use the same generic typed config-cache
boundary. Writes render a Python configuration document before opening a
same-directory temporary file, flush and fsync it, atomically replace the cache
target, and fsync the containing directory where supported. Startup loads that
canonical document, checks its declared root type, and applies authoritative
environment overrides for the agent bridge. Cache loading executes trusted
Python before type validation; it is not a schema-migration or sandbox boundary.
See :doc:`serialization_boundaries`. There is no parallel Qt cache adapter and
no main-window ``QSettings`` timer or disabled window-state persistence surface.

An isolated launch or test may set ``OPENHCS_UI_CONFIG_CACHE_FILE`` to one
absolute cache path. ArrayPipe's ``_ui_config_cache_file_path()`` resolves the
active application's declared environment key before the ordinary XDG path is
chosen; it does not add another configuration value or persistence
implementation.

The two-tab configuration window is one transaction, not two independent Save
callbacks. It validates all materialized forms and runs mutation guards before
reconstruction. It then checkpoints the affected ObjectStates, commits their
saved values, and invokes explicit reversible persistence/live participants.
Saved and live global pipeline configuration resolve through the registered
global ObjectState; there is no independent global-context snapshot. A failed save
first compensates attempted external participants in reverse order, then
restores each state's captured dirty/saved/provenance and reconstruction state.
Compensation failures are attached as notes to the logged save error rather
than presented as a successful rollback. Observer signals, token notification,
and window close occur after a successful transaction and cannot roll it back.
The first tab is materialized initially; inactive config forms and their actions
are constructed once on first activation.

UI-thread mutation boundary
---------------------------

Agent and background services never mutate Qt widgets directly.
pyqt-reactive's ``UiThreadDispatcher`` owns one Qt-affine proxy over formbridge's
``MainThreadDispatcher``. ``call()`` waits for the callback's authoritative
outcome: its timeout can cancel work before it starts, but an already-running
callback retains its result even beyond that interval. ``post()`` queues work
without waiting for its result through the same proxy. formbridge's
``AsyncOperationExecutor`` similarly owns the coroutine worker pool and shutdown
boundary used by the OpenHCS service adapter. Both
reject work after shutdown. Domain workflows choose whether a response is
required; they do not grow their own signal/thread fallback chains.

Once work reaches the GUI thread, pyqt-reactive also owns target-bound deferred
delivery. Form callbacks and projected widget actions share its QObject-owned
timer mechanism. OpenHCS row actions delegate to the generic item declaration;
see :doc:`mcp_distribution` for acceptance, completion and target identity.

Contextual Help routes
----------------------

formbridge owns the generic ``HelpDocument`` model and
declaration-to-docstring/parameter-help projection, while pyqt-reactive owns
the rich ``HelpDocumentBrowser``. The model carries an explicit plain-text,
Markdown, or reStructuredText format; the browser owns format-aware rendering,
theme hierarchy, wrapping, links, code blocks, scrolling, and layout-derived sizing.
Config, nested-config, parameter, and field popups all use this one renderer.
The old hand-built label/text-edit and plain-text browser paths no longer exist.

Manager classes declare a ``KnowledgeBaseDocumentTarget`` and install a
Help action beside the responsive title. The action opens the one managed help
window through ``WindowManager`` and navigates that existing window to the
declared source-backed document/section. Its Guides tab resolves content only
through ``KnowledgeBaseService``. Its Functions tab enumerates and searches the
authoritative function registry through ``FunctionCatalogService``, requests the
exact ``FunctionDetail``, and projects its signature, documentation and parameter
fields into a ``HelpDocument`` for the same renderer. The help window does not
import the callable to reconstruct that detail. Thus help has one
content/presentation abstraction without merging its semantic authorities:
authored knowledge stays
in the knowledge manifest and callable/config help stays on the declarations
and docstrings. No target-to-prose table, copied function list, compatibility
renderer, or fallback help system is retained.

Results and selected-plate ownership
------------------------------------

Plate Manager owns the visible plate selection and delegates pipeline editing,
compile/run actions, Results, and viewer launch to the orchestrator registered
for that row. Output rows resolve through the declared source/output relation so
Results can use the producing orchestrator rather than treating the output plate
as an unrelated session.

The Results window is measurement-first. It opens immediately over retained
typed live-measurement previews and selects the latest semantic entry. The image
browser is represented by a placeholder and is constructed only when the user
selects its tab or requests an artifact. This keeps measurement inspection
available without paying image/viewer startup cost and preserves the selected
orchestrator as the single source for later image navigation.

Package boundary
----------------

See :doc:`external_foundations` for package ownership,
:doc:`orchestrator_configuration_management` for compile-time configuration
resolution, and :doc:`code_ui_interconversion` for ObjectState/code-document
revision ownership.

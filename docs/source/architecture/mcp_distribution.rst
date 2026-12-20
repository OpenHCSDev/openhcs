MCP distribution architecture
=============================

The MCP distribution has one semantic authority and multiple transport and
packaging projections. ArrayPipe owns the capability root, binder, local/HTTP
transports, development client, session and desktop-registration mechanisms.
OpenHCS entry points activate its ``Application`` and ``McpServerProfile``;
OpenHCS contributes microscopy capabilities, knowledge, product metadata and
synthetic-plate generation.

Authority and projections
-------------------------

``AgentCapabilityDeclaration`` and its declaration inheritance graph own tool
identity, input type, service binding, side effects, security requirements,
data exposure, and transport availability. Generic MCP binders iterate the
nominal registry and project those declarations into protocol tools.
``CapabilityTransport`` members carry the nominal strategy that renders their
initialization instructions, so server construction asks the selected member
instead of redispatching the closed transport set.

Standard MCP annotations are derived from the same declaration metadata. Client
plugins, MCPB manifests, Registry metadata, tests, and documentation must not
carry copied tool-name allowlists or independent security classifications.
Tool results use MCP structured content with a JSON-object output schema. Each
tool's protocol metadata also advertises the nominal ``output_contract`` name
from its capability declaration, so wire tooling does not become a second result
type registry.

The resulting ownership flow is:

.. code-block:: text

   AgentCapabilityDeclaration registry
                 |
          generic MCP binder
                 |
                  local stdio
           /           |           \
   registered clients  Codex plugin  Claude MCPB

The same capability registry can also be filtered into the optional hosted
Streamable HTTP lane. Transport availability remains a declaration fact; the
HTTP server does not maintain a tool-name list.

Local process lane
------------------

The local MCP server runs over stdio and is owned by the client process. Its
control bindings do not host the PySide6 UI. GUI, viewer, and local runtime
capabilities remain local-only and attach through their authenticated process bridges.
UI-bridge and viewer control budgets remain facts of their respective
connection declarations. MCP timeout policies bound caller overrides from
those declarations instead of owning a separate adapter timeout.

Local function discovery attaches to the configured execution endpoint and
uses the same endpoint-owned catalogue as the desktop Function Selector. Search
and detail remain server projections; resolving a selected function transports
only that exact compiler reference to the MCP process. The local stdio process
does not import every processing library to rebuild a second catalogue. At MCP
process startup, the composition root builds its session transport configuration
from the persisted desktop ZMQ document. A valid saved configuration supplies
its non-default host, port, and transport through the unique
``OpenHCSZMQConfig`` field in the canonical ``UIConfig`` Python document.
The projection derives the field from the dataclass schema without constructing
the surrounding UI configuration. It executes the document's import statements
and the selected field expression; those imports retain their own side effects.
An absent document uses the default endpoint. The loader also logs supported
read, parse, and projection failures before returning the default endpoint;
this configuration lookup does not prove which live server either client has
connected to.

The stdio transport reserves process stdin and stdout before constructing the
server. JSON-RPC uses dedicated duplicates of the original descriptors through
the SDK's input and output hooks. Application stdin is redirected to the null
device, while ordinary Python output and native writes to descriptor 1 are
routed to stderr. This also isolates native-library initialisation from the
protocol reader: on Windows, a library inspecting standard input can otherwise
block behind a pending pipe read. Libraries can therefore remain lazily imported
inside capabilities. The transport restores the process channels when its
context exits; individual capabilities and services do not carry I/O guards or
native-library preload lists.

Installing the GUI with the MCP server is a packaging convenience, not a reason
to merge their process lifetimes. MCP startup must remain usable in a headless
environment, and GUI launch must be an explicit human-approved action.

Benchmark evidence boundary
---------------------------

The installed ``openhcs-benchmark`` entry point owns benchmark execution and
report-generation commands. Benchmark MCP declarations live in
``benchmark.mcp_extension``, registered through the project's
``openhcs.agent.capability_extensions`` entry point; their service bindings
remain with ``BenchmarkControlService``. Comparison runs persist a typed lifecycle receipt,
append-only observations, and structured result artifacts through the benchmark
contract package. A new run rejects an occupied output directory and claims its
first receipt exclusively before publishing observations.
The read-only ``openhcs_list_benchmark_cases`` capability and CLI
``list-cases`` command share exact manifest-case selection. Discovery disables
manifest acquisition, so inspecting proposed work cannot download data.

The expert-only ``openhcs_inspect_benchmark_run`` capability is a read-only
projection of one comparison-suite directory. ``AgentPathPolicy`` first requires
that directory to be readable; the benchmark control service then reports the
recorded status and rerun invocation, observation progress, and discovered
JSON/JSONL/CSV artifacts. It resolves declared files and discovered artifacts
within the selected directory before using them. The containment checks reject
resolved paths outside that directory; they are path checks, not an atomic
filesystem snapshot. The typed inspection
request also bounds and pages its artifact projection; both the packaged CLI
and expert MCP capability consume that request rather than owning separate
artifact inventories. Historical or invalid metadata produces a warning rather
than a guessed completion claim. ``openhcs_report_benchmark_run`` uses that
same typed receipt and declared observation artifact to render bounded case
outcomes. It rejects observations outside the declared suite and does not
turn recorded intervals into a matched-concurrency speedup claim. A separate
measured-pipeline receipt is
produced only after an ordinary pipeline's selected value or outcome export
passes its validation. Outcome-only export retains per-axis status without
claiming value equivalence. The expert-only
``openhcs_finalize_measured_pipeline_run`` capability consumes the exact
completed ordinary job, validates the selected export, and retains the submitted
source, server result and timing receipt. It does not create another execution
or status authority. ``openhcs_inspect_measured_pipeline_run`` checks that
receipt, submitted-source digests, and retained observation/summary digests;
archived receipts without the latter digests remain readable but unverified on
those artifacts. ``openhcs_report_measured_pipeline_run``
renders the same inspection rather than loading a second model. Neither tool
reconstructs live job status or reads the pickled runtime observation.

These benchmark capabilities do not launch, resume, cancel, or rerun a job. An agent
must treat recorded evidence as reviewable provenance and use ordinary execution
tools for job submission, progress, and cancellation. Lightweight request/result
contracts are imported during capability discovery; benchmark execution modules
remain outside the MCP startup path.

Window-capture boundary
-----------------------

Agent-visible screenshots are bounded to an explicitly resolved OpenHCS or
viewer ``QWidget``. pyqt-reactive owns the generic capture declaration and
renders either that widget or its owning Qt window. Its window manager also
filters Qt's live visible top-level windows before application projection.
OpenHCS supplies application window identity. ArrayPipe and formbridge own the
shared access-policy, DTO and bridge-transport projections.
Native desktop screen grabs are not a supported capture scope because a
window-system grab can include pixels from unrelated applications under some
compositors.

Snapshot results identify the requested application window and carry the PNG
path, URI, dimensions, byte size, digest, and selected capture scope. They are
rendering evidence for agent orientation and UI diagnostics; semantic state
continues to come from code documents, widget fields, state surfaces, and
declared actions.

Window focus and target navigation are separate results. Immediate dispatch reports ``navigated`` only when the nominal driver accepts the
requested target. A declined target produces the typed
``ui_window_navigation_target_unsupported`` error rather than turning focus into
navigation success. Deferred completion reports execution and target exposure
separately; acceptance is not proof that a field or item is already exposed.

Embedded managers and registered windows share pyqt-reactive's navigation
dispatch. A manager resolves an item identity through its existing selection
controller and selects it through the ordinary Qt selection lifecycle. The
driver checks membership both at admission and before deferred dispatch; a
removed target is not selected. Navigation acceptance does not replace a fresh
selection read or the action's selection-revision guard.

For manager selection, the navigation window is the manager and the item is
identified by its state surface. Opening an ObjectState scope instead opens its
editor and does not select a manager row.

Generic widget-tree projection applies its depth and node limits while visiting
the live tree. pyqt-reactive visits visible direct ``QWidget`` children first;
synthetic model rows retain model order within their separate item-model bound.
Paths retain original Qt-child or model-row indices rather than presentation
positions. OpenHCS transports those identities. Invocation reprojects the current
bounded tree and requires the target to remain present, visible, enabled, and
clickable; visibility alone does not guarantee admission within the bounds.

Model-row actions are declared and executed by pyqt-reactive. The ArrayPipe
bridge used by OpenHCS resolves the row and delegates to that declaration, so
native selection and preview-wrapping actions use the same row state as mouse
input.
When a row exposes both actions, automatic invocation retains selection as its
declared default; preview wrapping requires the explicit projected action.

For model-row actions, an accepted receipt reports that the action has been queued.
Read the resulting selection or preview state to observe completion. The generic action
owner binds pending work to the view's lifetime and a persistent model index:
row reordering preserves the target, while row removal, model replacement or
view destruction cancels delivery.

Local client registration
-------------------------

Native desktop installers publish one platform-stable launcher before they
touch agent-client configuration. ``McpClientRegistrationTarget`` is the nominal
owner for supported client identity, detection, and configuration format, while
generic orchestration iterates the root registry. Claude Desktop delegates its
configuration and application paths to registered Windows and macOS platform
leaves instead of redispatching platform cases inside the client target. Codex
TOML and strict JSON clients are updated atomically with recoverable backups.
The shared registered JSON projection owns Cursor, Gemini CLI, and Windsurf
user configuration; Visual Studio Code is registered through its documented
command-line interface rather than a guessed profile path.

``DesktopDeployment`` owns the native launcher, shortcut, and
application-icon projection. Its registered Windows and macOS leaves read the
installed distribution entry points and packaged brand assets. Both initial
setup and the in-application updater call this authority; the PowerShell and
shell bootstrap adapters do not carry parallel launcher or app-bundle
templates.

On Windows, the stable GUI launcher is a forwarding cache over the separately
published current-environment pointer. If another launch still holds that
executable without delete sharing during an update, the Windows authority
retains the existing GUI-subsystem launcher, publishes the replacement environment,
and reports the deferred launcher and fingerprint paths. Deferral is limited to
Windows sharing-violation codes 32 and 33 and an existing GUI-subsystem executable;
it does not establish that the retained executable matches the new build inputs.
A later installer or desktop refresh retries those projections after the executable
is released. Other publication errors remain fatal.

Direct TOML and JSON updates replace the ``openhcs`` server entry with its command
and arguments, retaining other server entries and parsed client settings. This is
not a promise to retain formatting or extra fields in the replaced entry.
The projected command targets the stable launcher, never a
version-stamped private environment, so a verified installer update can switch
the environment without rewriting client configuration. Registration does not
copy capability lists, path-policy roots, client credentials, or agent
instructions. Those remain owned by the MCP initialisation handshake,
``AgentPathPolicy``, and the client itself.

The launcher projects two lifecycle values into the MCP process: one JSON argv
for reconnecting through that same stable adapter and one installer-owned
generation pointer. Windows uses the stable MCP PowerShell launcher file as its
pointer; macOS uses the ``current`` environment symlink. The MCP lifecycle
owner snapshots the pointer and reports source drift and install-generation
drift through the same recovery result. Source freshness compares retained path
existence and modification times, not file-content hashes. It never attempts to replace an
initialised client-owned stdio stream; the result tells the client to close,
relaunch, reinitialize, and retry.

Local surface profiles
----------------------

Local stdio clients can select ``desktop``, ``core``, ``authoring``, or ``full``.
These are registered nominal profile declarations. Their MRO-composed policies
query capability workflow groups, visibility, roles, and runtime requirements;
they never contain MCP tool-name lists. The installed server defaults to
``desktop`` while the development client explicitly uses ``full`` for complete
surface audits. The desktop profile includes both UI-owned workflows and
independent headless execution. Those routes share pipeline declarations but
retain separate session state. Headless pipeline updates still use
``Session``'s ObjectState bindings. Capability discovery and bound tools/resources
are filtered by the same declared ``AgentCapabilitySurfaceSelection`` policy.

The development client resolves each requested tool to its capability
declaration and validates it against that same selected profile before starting
a one-shot server or dispatching through a persistent session. An unsupported
command reports the compatible registered profiles. Each tool call has a
transport-inactivity deadline: standard MCP progress carrying the current
request token renews it, and a matching response finishes the request. Unrelated
traffic does not renew that deadline. ``McpDevClient`` adds no second absolute
deadline around its command coroutine. Multi-stage commands can still own
separate stage watchers, as described below.

Hosted HTTP lane
----------------

``openhcs-mcp-http`` builds a stateless Streamable HTTP server from capabilities
that explicitly include ``CapabilityTransport.HOSTED_STREAMABLE_HTTP``. The
hosted registry must contain only read-only tools; server construction fails if
a future hosted declaration is mutating. UI, local execution, viewer control,
and local filesystem capabilities therefore remain absent unless their owning
declarations are deliberately reclassified.

The hosted read-only lane constructs its own local catalogue service because it
does not depend on a user's execution endpoint. This is a separate deployment
boundary from local desktop authoring, not a fallback selected inside the local
service.

``McpHttpResourceServerSettings`` owns the deployment policy. It permits either
a public read-only surface or OAuth introspection with a required tenant subject
and scopes, validates its URL policy and allowed-host syntax, and passes the
origin/host allowlists to the MCP SDK's transport-security settings. The selected
authentication mode also projects its security scheme into each hosted tool. Invocation audit records carry
the declared capability identity and outcome without recording bearer tokens.

Progressive authoring context
-----------------------------

Authoring guidance is a registry projection, not one static prompt.
``AuthoringContextDeclaration`` owns each requested ``kind``, its task route,
and the knowledge targets that may deepen that route.
``AuthoringContextSection`` owns the sections that compose those declarations.
ArrayPipe's ``AgentAuthoringContextService`` iterates both registries and
renders only facets belonging to the selected declaration. OpenHCS registers
its microscopy-specific context sections; it does not own a second renderer.

The ``first_use`` context is therefore a compact router. It identifies the
core model, asks the client to choose one task route, and points to targeted
source-backed knowledge. It does not attempt to embed the whole architecture or
every example. ``AuthoringContextRequest.max_chars`` defaults to 16,000. When the
generated text is longer, the service keeps that many characters and appends a
truncation notice; this is not a total response-size cap. A client that needs more
context requests the matching declared route or one of its declared knowledge
targets instead of increasing a second hardcoded curriculum.

Configuration-schema projection
-------------------------------

The MCP configuration schema projects its registered roots: ArrayPipe provides
``global``, ``pipeline``, and ``step``; OpenHCS also registers a read-only ``ui``
root. Global, pipeline, and UI roots reflect their dataclass declarations. The
step root comes from ``AbstractStep.config_classes_by_field_name()``, which
reflects the keyword-only config declarations on the nominal step constructor;
the agent service does not maintain a copied list of step config fields.

``ConfigFieldSchema`` carries the projected path and type together with enum or
registry values, lazy/inheritable state, the declaring type, default origin,
and any nested schema path. Clients should first request the root family map and
then request a returned ``path_prefix``. These schema records describe the live
declarations; they are not a second configuration model and must not be turned
into a hand-maintained field catalogue.

Long-running local-tool liveness
--------------------------------

Long-running MCP behaviour is declared with the capability that owns the
operation. ``AgentCapabilityDeclaration`` supplies a progress interval and an
``invoke_sync_with_progress`` hook. The default hook uses ``asyncio.to_thread``;
``MainThreadProgressCapability`` instead delegates to the main-thread dispatcher.
The generic FastMCP binder uses those declarations and emits standard progress
when the request supplies a progress token. It does not switch on tool names
or maintain a second list of slow operations. Clients treat those notifications
as transport activity, not proof of completion or permission to extend an
operation-owned maximum duration.

Synthetic-plate generation uses this worker-safe route for the complete service
call, including plate inspection after image files have been written. Each
generator constructs a local ``numpy.random.RandomState`` from the requested
seed. Progress remains active until inspection and the typed result are complete.

For heartbeat-declaring capabilities in verbose mode, a one-shot process-wide
``faulthandler`` timer surrounds the awaited invocation and writes a delayed
stack diagnostic to stderr. The owner cancels the timer afterwards. It is a
diagnostic, not an operation timeout or a separate per-request timer service.

Both local transports use ``McpTransportExecutor``: the SDK coroutine runs on
an executor thread while the process main thread serves dispatched application
callbacks. Synchronous main-thread work therefore does not mean the SDK event
loop itself runs on that thread. The capability's execution hook and heartbeat
declaration determine its progress route; no universal source-creation
``started`` event is promised.

The development ``execute-source`` command uses the existing headless session:
it connects to the execution server, adds the dataset, sets its pipeline source,
and requests initialization, compilation, and execution in order.
``SessionJourney`` follows dataset rows and session events for each stage.
``--no-wait`` skips the run-stage watcher, not initialization and compilation.
Each watcher checks its own monotonic ``--stage-timeout-ms`` deadline between
status calls; it does not preempt an in-flight MCP request. That stage policy is
separate from the request's progress-renewed transport timeout. Session state
and execution results, rather than heartbeat notifications, establish the
workflow outcome.

Distribution metadata
---------------------

``openhcs.__version__`` is the release-version authority.
``scripts/sync_mcp_release_metadata.py`` projects it into the Codex plugin,
Claude MCPB, and ``server.json``. Its dependency-free phase validates only
directly readable package/version structure. After the built wheel is installed,
``--capability-requirements`` imports the canonical selected capability registry
and verifies that all declaration-owned required extras are projected. These
checked artifacts are install-surface metadata only; they do not own OpenHCS
behaviour.

The native installer contract is also a generated boundary rather than a
second product declaration. ``DESKTOP_INSTALL_PROFILE`` in
``openhcs_desktop_contract.installation`` owns only installer-specific Python, extras,
binary-wheel, package-source isolation, and uv policy. The OpenHCS renderer
combines it with the package name and entry points from ``pyproject.toml`` and the product
name from the brand declaration, then pins the resulting contract to the exact
release version embedded in each native installer. The installer remains an
OpenHCS policy surface even though ``DesktopDeployment`` is supplied by
ArrayPipe. Native installation and
in-app replacement environments use that declared uv executable to create,
populate, and verify the candidate without introducing a second seeded package
manager. The same profile projects its binary-wheel policy into both paths, so
the named binary-only packages must resolve as wheels in both native consumers.

The documentation manifest declares the MCP knowledge sources. The wheel build
projects its local documents and source closures, pinned upstream recipes, and
plugin-declared skills into package resources. Installed servers use that resource
layout rather than requiring a source checkout; the packaged copy is generated,
not a manually maintained second corpus.

Related documentation
---------------------

- :doc:`../user_guide/mcp_clients`
- :doc:`code_ui_interconversion`
- :doc:`external_foundations`

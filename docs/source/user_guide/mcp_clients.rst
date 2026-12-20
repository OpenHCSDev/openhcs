Using OpenHCS with MCP clients
==============================

OpenHCS exposes a local Model Context Protocol server for supported agent
clients. The local installation contains the processing engine, MCP server, and
desktop UI, while the MCP process itself remains headless and communicates over
stdio.

Local installation
------------------

For normal desktop onboarding, download the native OpenHCS installer for
Windows or macOS and leave **Connect AI agent apps and install OpenHCS analysis
skills** checked. Setup installs the GUI and MCP runtime together, publishes
one update-stable launcher, and attempts to register it with Codex and other
detected supported local clients. Restart the clients after
setup, accept their normal first-use trust prompt if shown, and ask them to use
OpenHCS.

A client-registration warning does not undo desktop installation. Check the
installer log and ``agent-registration.json`` under the installation data
directory for each client's result. File-based registration leaves malformed
JSON/TOML client configurations unchanged rather than overwriting them.

The installer preserves unrelated MCP servers and replaces only the local entry
named ``openhcs``. Re-running Setup updates the private OpenHCS environment
without invalidating the client registration.

Install the combined local environment into an isolated tool environment:

.. code-block:: bash

   pipx install "openhcs[gui,mcp,viz]"

The equivalent persistent ``uv`` installation is:

.. code-block:: bash

   uv tool install "openhcs[gui,mcp,viz]"

The installed MCP commands are ``openhcs mcp`` and ``openhcs-mcp``. Launch the
desktop application separately with ``openhcs``. Starting an MCP client must not
open PySide6 windows automatically.

The installed stdio server defaults to the ``desktop`` capability surface. It
includes normal UI, selected-plate, viewer, plate-data, knowledge,
function-authoring, pipeline-authoring, and independent headless-execution
tools. Headless sessions do not create or mirror desktop Plate Manager state.
The desktop profile hides runtime-server, fallback-widget, and expert-only
tools. The surface is projected from capability declaration metadata, not a
copied tool list. Advanced users can select a narrower or development-oriented
declared surface when configuring the client:

.. code-block:: bash

   openhcs-mcp --surface core       # headless authoring and execution without UI tools
   openhcs-mcp --surface authoring  # documentation and draft authoring
   openhcs-mcp --surface full       # all local development capabilities

Changing the surface requires restarting the MCP client so it requests the new
tool schemas.
Headless runs go through the session tools: add the dataset with
``openhcs_add_datasets``, give it Python source with
``openhcs_set_dataset_pipeline``, then ``openhcs_initialize_datasets``,
``openhcs_compile_datasets`` and ``openhcs_run_datasets``. Follow each with
``openhcs_session_events`` and read ``openhcs_session_datasets``;
``openhcs_stop_execution`` stops a running batch. A timed-out request is not
proof that a run stopped.
When you need a runtime observation file for later analysis, pass a new
``runtime_observation_export_path`` under an allowed writable root to
``openhcs_run_datasets``; requesting an export does not itself compare outputs
or establish scientific validity.
On the expert ``full`` surface, once the dataset row reports ``complete``, call
``openhcs_finalize_measured_pipeline_run`` with the row's
``finished_execution_id`` and benchmark
``run_id`` and ``pipeline_name``. The tool validates the selected value or
outcome export and retains the exact submitted source, server
result and measured-run receipt beside it. Use the measured-run inspection and
report tools on that directory afterward. This records one run; it does not
compare against a native reference or establish a performance advantage.

.. openhcs-gallery:: zmq-startup-compile

What the agent learns on connection
-----------------------------------

The stdio server publishes first-use instructions in the MCP initialization
handshake; users do not need to paste a separate OpenHCS system prompt into each
client. Those instructions give the agent the compact execution model and tell
it to call ``openhcs_health_check``, then
``openhcs_get_authoring_context`` and ``openhcs_search_capabilities`` before it
chooses an operational route. Capability search filters the selected canonical
registry by workflow, target, role, side effects, or task text and returns a
bounded routing projection. ``openhcs_list_capabilities`` remains available
when the complete selected surface is actually required.

The no-argument authoring-context request defaults to ``kind="first_use"`` and
returns a compact task router. It summarizes the ownership model, tells the
agent how to choose a UI-visible, headless, source-onboarding, authoring, or
viewer-review route, and names the targeted knowledge that can deepen that
route. The request defaults to 16,000 characters. It intentionally does not
embed the complete architecture or every example: request the matching context
kind and then retrieve only its declared source-backed knowledge target.
The bundled Codex plugin reinforces the same handshake through its
``use-openhcs`` skill. Claude Desktop and other MCP clients receive the server
instructions directly from the MCP process.

Image-analysis agents should request
``openhcs_get_authoring_context(kind="image_analysis_workflow")`` before
designing multisite assembly, registration, normalisation, segmentation
review, or mosaic quality control. That registered context is the canonical
operating guide shared by clients. The initialization instructions, bundled
Codex skill, and viewer-review context direct agents to it and its linked
source-backed references; the skill and viewer context also include workflow
guidance.

Before trusting a new client with a real experiment, ask it:

.. code-block:: text

   Check OpenHCS health, read the first-use context, search the current
   capability surface for pipeline authoring and execution, and summarize how
   PipelineDocument, FunctionStep, group_by, variable_components, artifacts,
   source bindings, and UI-visible versus headless execution fit together. Do
   not mutate or execute anything.

A correct response should cite the current tools and capability surface rather
than a remembered tool list. If the health result reports a stale process or
missing packaged resources, restart or repair the MCP installation before
continuing. Installer-managed servers return the update-stable launcher in
``restart_command`` and identify the MCP client as the reconnect owner. Close
the old connection, let the client launch that command, complete a new MCP
initialize handshake, and then retry the blocked operation. A stdio server
cannot replace its own client-owned stream transparently.

The native launch adapter also exposes the installer-owned current-generation
pointer. A running server snapshots that pointer, so an atomic OpenHCS update
is detected even after the old private environment is removed. Health remains
available for diagnosis. Other tool invocations reject stale serving processes
by default; reconnect through the stable launcher before continuing.

When editing configuration, request ``openhcs_describe_config_schema`` for the
``global``, ``pipeline``, or ``step`` root and follow a returned nested
``path_prefix`` while browsing. The response reports declaring/default
provenance and lazy inheritance as well as the live type and value constraints.
Construct mutation JSON from each field's ``authoring_value_path``; do not pass
the dotted navigation path as a flat key, infer step fields from old examples,
or flatten them into pipeline configuration.

Request the ``ui`` root to inspect process-level desktop settings and their
declaration help. That schema is read-only at the config-draft boundary; change
those fields through the live UI ObjectState so the visible form, history, and
revision token remain authoritative.

Code-document reads return ``current_revision_token``. Use that document's value
as ``base_revision_token`` when applying edited code to it. State-surface reads
also expose ``current_revision_token``; send the same surface's value as
``base_revision_token`` on a later read to check ``unchanged``.

UI action catalogs instead return ``selection_revision_token``. Supply it as
``observed_selection_revision_token`` to guard the same widget, action, and
target selection. The action parameter's generated schema names the required
action-catalog producer. Keep document, state-surface, and action-selection
tokens with their own producer and operation.

Filesystem access
-----------------

The MCP server checks local paths against its active readable and writable
roots. Configure those roots explicitly for experiment data and outputs:

.. code-block:: text

   OPENHCS_AGENT_READ_ROOTS=/path/to/plates
   OPENHCS_AGENT_WRITE_ROOTS=/path/to/openhcs-outputs

When an override is unset or empty, the bounded defaults allow reading package,
temporary, and application-data locations, and writing temporary files and the
application's ``mcp_outputs`` directory. A source checkout also admits its
repository for reads and its ``mcp_outputs`` subdirectory for writes. Each
environment variable replaces that side's defaults rather than appending to
them.

Use the platform path separator when granting multiple roots: ``:`` on Unix
and ``;`` on Windows. Grant the smallest useful directories. A client
installation must not assume access to the home directory or an entire drive.
When a path is rejected for being outside the policy, the error reports the
effective readable or writable roots used by the running server. Use those
roots to choose a permitted destination rather than guessing an unavailable
environment variable.

These are application-level checks on service paths, not an operating-system
sandbox for executed Python. Authorize only trusted pipeline and custom-function
source; declaration validation does not isolate its side effects.

Inspect benchmark cases and runs
--------------------------------

The OpenHCS package installs ``openhcs-benchmark`` for benchmark execution and
report generation. Its comparison runs write a typed lifecycle receipt,
append-only observations, and structured JSON, JSONL, and CSV artifacts.
Use a new or empty output directory for each run; the CLI rejects an occupied
destination before loading the manifest and exclusively claims its first
receipt, so an earlier run is not overwritten.

Before starting a comparison, list the manifest's declared work with
``openhcs-benchmark list-cases --manifest PATH``. Add ``--case NAME`` to select
an exact case. On the expert ``full`` MCP surface, grant the manifest path under
``OPENHCS_AGENT_READ_ROOTS`` and call ``openhcs_list_benchmark_cases`` with
``manifest_path`` and optional ``case_names``. Both routes use the same case
selection and report missing dataset or ``.cppipe`` sources. They do not acquire
data or submit work. Grant the manifest **and its resolved dataset and CPPipe
roots**; the tool rejects a case whose declared source falls outside the MCP
read policy, even when the manifest itself is readable. For the official
corpus, this may mean granting the OpenHCS benchmark dataset cache separately
from the checkout.

``openhcs_inspect_benchmark_run`` is an expert-only local capability, so select
the ``full`` surface and restart the client before using it. Grant the result
directory through ``OPENHCS_AGENT_READ_ROOTS``, then ask the agent to inspect
that directory. The result reports recorded lifecycle status, retained observation
count relative to declared work, the exact recorded rerun invocation, and
discoverable structured artifacts. Use ``artifact_limit`` to bound the returned
artifact page and pass ``next_artifact_offset`` back as ``artifact_offset`` until
it is null. The CLI reads the same contract with
``openhcs-benchmark inspect-run --output-dir PATH``; add
``--artifact-limit N --artifact-offset N`` to page its artifacts. A historical
directory without a current typed receipt is reported with warnings instead
of an inferred completion claim.

``openhcs_report_benchmark_run`` uses the same output directory and typed
receipt to render a bounded case-outcome report from validated observation
records. The CLI equivalent is ``openhcs-benchmark inspect-run --output-dir
PATH --report``. Recorded execution intervals in this report are not, by
themselves, a matched-concurrency speedup claim. Missing, invalid, or
out-of-declaration observations appear as evidence warnings rather than being
counted as validated case outcomes.

Inspection and reporting are read-only. These MCP capabilities cannot launch, resume, cancel, or
rerun a benchmark. Review the recorded command and scientific inputs, then run
``openhcs-benchmark`` separately only when execution is explicitly authorized.

For one ordinary measured OpenHCS pipeline, use
``openhcs_inspect_measured_pipeline_run`` on its output directory. It checks the
completed-run receipt, retained pipeline/configuration source digests, and the
digests of declared observation and summary files without loading the runtime
pickle into memory. Archived receipts without those two file digests remain
readable, but inspection marks their integrity unverified.
``openhcs_report_measured_pipeline_run`` turns that same inspection into
a short report with evidence warnings. The local CLI equivalent is
``openhcs-benchmark inspect-measured --output-dir PATH``; add ``--report`` for
Markdown. Check ``retained_evidence_valid`` before using retained measurements: it is
false for missing, changed, or unverifiable evidence even when a receipt is
present. This verifies only the retained receipt, source, observation, and
summary files; it does not inspect the image or table files under the declared
output roots. Validate those outputs separately before making a result claim.
If ``unreceipted_artifacts`` is nonempty, preserve that directory
for diagnosis and do not report the run as a completed measurement. If the
same completed ordinary job is still available, retry
``openhcs_finalize_measured_pipeline_run`` with its original job and run
identities; only byte-identical partial evidence is reused. If it reports a
conflict, retain the directory for diagnosis and use an empty evidence
directory for a new run. These inspection routes do not submit a pipeline; use
the session tools above to run one.
The ``openhcs-benchmark run-measured`` CLI command accepts a normal Python
pipeline source file, plate and empty evidence directory, runs it on the
ordinary execution runtime and retains the measured receipt;
``--execution-plate`` can identify a prepared input while preserving the
original plate identity. For large pipelines,
``--observation-scope outcomes`` retains per-axis status, output roots, and
server environment without embedding runtime array values in that export. It
does not request full worker-record retention, but records needed by compiled
dataset-scoped execution still return to the parent. The default ``values``
scope retains the full runtime observation needed for value-equivalence checks.
``openhcs_run_datasets`` exposes the same typed scope when an observation export
path is requested.

Codex
-----

The repository contains the release plugin under
``packaging/codex/openhcs``. The plugin launches a version-matched PyPI
environment and includes the ``use-openhcs`` workflow skill. During source
development, use the stable-checkout configuration in
:doc:`../development/mcp_development` instead.

Before the plugin is available in a configured marketplace, the supported
Codex CLI fallback is a single local-server registration command:

.. code-block:: bash

   codex mcp add openhcs \
     --env OPENHCS_AGENT_READ_ROOTS=/path/to/plates \
     --env OPENHCS_AGENT_WRITE_ROOTS=/path/to/openhcs-outputs \
     -- uvx --from 'openhcs[gui,mcp,viz]' openhcs-mcp

Setup writes the Codex registration to that host's Codex configuration.
Other supported registration targets are reported separately. Check the
installer registration report, restart the client after setup, and inspect its
MCP settings or connection-status command before relying on the server.

The native installer attempts this local registration during setup. Check its
registration result before using the manual/package-manager fallback above;
a successful native registration does not require that CLI command.

Claude Desktop
--------------

For standalone Claude Desktop setup, use a signed release ``.mcpb`` when
one is provided. The bundle inputs live under ``packaging/mcpb/openhcs``. Its
manifest declares separate readable microscopy-data and writable output
directories for the installation form. Those choices configure the service
path policy described above; executed Python still requires trust.

The native OpenHCS installer can also register its already-installed stable
launcher directly when Claude Desktop is detected, avoiding a second OpenHCS
environment. Restart Claude Desktop after setup. The standalone bundle
uses its own managed environment rather than the native installer's private
environment.

Other local clients
-------------------

The native installer registers Cursor by preserving its global
``mcpServers`` configuration when Cursor is detected. When the supported Visual
Studio Code command-line interface is available, Setup uses its documented
user-level MCP installation command instead of guessing a private profile path.
Setup also registers the same stable launcher in Gemini CLI's documented user
``settings.json`` and Windsurf Cascade's documented ``mcp_config.json`` when
either client is detected. Each client keeps its own trust and tool-approval
policy, so it may still ask the user to approve OpenHCS the first time the
server starts.

Clients whose public interface cannot safely replace an existing server entry
are not edited heuristically. OpenHCS does not parse human-readable client
output or remove and recreate an entry without a transactional rollback
contract.

GUI attachment
--------------

GUI tools connect to a separately running OpenHCS window through the
authenticated UI bridge. If no bridge is available:

1. Start ``openhcs`` locally.
2. Wait for the main window to finish opening.
3. Ask the agent to discover the bridge again.

Do not paste bridge tokens into prompts or configure a remote client to reach a
local bridge.

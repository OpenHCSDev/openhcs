.. _testing_guide:

Testing guide
=============

OpenHCS separates structural invariants and numerical parity checks, CPU
integration matrices, optional viewer tests, and live OMERO integration. The
command-line options are registered in ``tests/pytest_integration_options.py``
and composed into the integration matrix
by ``tests/integration/conftest.py``.

Default local discovery
-----------------------

``pytest.ini`` discovers the following integration variants by default:

- backends: ``disk`` and ``zarr``;
- microscopes: ``ImageXpress``, ``OperaPhenix``, and ``OpenHCS``;
- dimensions: ``3d``;
- execution: ``multiprocessing``;
- transport: ``direct`` and ``zmq``;
- viewers: ``none``, ``napari``, ``fiji``, and ``napari+fiji``.

VS Code adds ``OMERO`` to the microscope discovery list. Collection does not
install optional dependencies or guarantee that a live service is available.

Focused commands
----------------

Run structural invariants and numerical parity checks in CPU-only mode:

.. code-block:: console

   OPENHCS_CPU_ONLY=1 python -m pytest tests/invariants tests/parity -q

For a check that needs Qt/OpenGL on headless Linux, use Xvfb and Mesa. The CI
invariants/parity job selects ``QT_QPA_PLATFORM=xcb``,
``QT_XCB_GL_INTEGRATION=xcb_glx`` and ``LIBGL_ALWAYS_SOFTWARE=1``, and runs its
Python command under ``xvfb-run``. Select live-viewer tests separately.

Run one integration boundary explicitly:

.. code-block:: console

   OPENHCS_CPU_ONLY=1 python -m pytest tests/integration \
     --it-backends disk \
     --it-microscopes ImageXpress \
     --it-dims 3d \
     --it-exec-mode multiprocessing \
     --it-zmq-mode zmq \
     --it-visualizers none

Use comma-separated values or ``all`` only when the option implementation
supports them. Viewer variants require the corresponding ``napari``/``fiji``
dependencies and may open detached processes; select them deliberately.

CI coverage
-----------

``.github/workflows/integration-tests.yml`` is the authority for the current
matrix. It covers Python and operating-system boundaries, disk/zarr with
ImageXpress and OperaPhenix, submodule and published-dependency installation,
and wheel integration. A dedicated Python 3.14 job builds and installs the
candidate wheels with ``dev,mcp`` extras and runs ``tests/invariants``,
``tests/parity`` and the MCP stdio integration tests against that installation.
A dedicated source job runs ``tests/pyqt_gui`` with
offscreen Qt against the exact pinned pyqt-reactive wheel. Dedicated Linux jobs
run OMERO on supported Python versions with an explicit ZeroC Ice wheel.
The invariants/parity job configures Xvfb, the XCB Qt backend and Mesa software
OpenGL. The separate live-viewer job checks Qt/XCB startup and the active
binding's plugin directory before invoking its reader and viewer tests.

The Python/OS boundary matrix also opens fresh MCP stdio sessions before
importing a cold native module inside a tool. The test selects an unloaded module
from its declared codec and profiler candidates after the protocol handshake.
Related cases check protocol-channel isolation and restoration when the
transport exits.

Within the full Integration Tests matrix, the ordinary-pipeline observation and
measured-wrapper integration tests run once in the Linux installed-wheel lane,
rather than in every backend/microscope matrix cell. The wrapper test checks
retained source and receipt evidence, not a comparative speed or
scientific-equivalence claim. The installed MCP smoke
also verifies the read-only benchmark expert tools in a fresh full-surface
client.

Ordinary release publication requires successful Integration Tests and
Documentation runs for the exact commit. Both workflows run on tags, nightly
schedules, and manual dispatches; pull requests skip the full Integration Tests
matrix and instead run ``.github/workflows/pr-checks.yml``,
``.github/workflows/refactor-guardrails.yml``, and path-filtered
``.github/workflows/docs.yml`` when documentation, submodule, packaging, or
workflow authorities change. Integration,
Documentation, and PR Checks runs use event-and-ref concurrency so a newer run
for the same event and ref (such as updating a pull request) cancels its
superseded predecessor and spends hosted capacity on the current commit. A
manual dispatch uses a separate group from scheduled or tag-triggered runs;
a newer manual run on the same ref can still cancel an older manual run.
Diagnose the newest exact-commit run; a cancelled predecessor does not prove
either success or a product defect.

The source, GUI, OMERO, parity, viewer, wheel-candidate, and native-installer
jobs build from the recursively recorded first-party submodule snapshots, but
they also depend on ``pypi-dependency-readiness``. That shared prerequisite runs
``release-ops check-floors --wait-for-pypi`` and must succeed before
those jobs start. Building source wheels inside a job does not bypass its
publication-readiness prerequisite. Check that prerequisite before interpreting
missing source or native-installer results; source-built and
publication-independent are different properties.

The foundational invariants/parity job and maintained Qt GUI job
(``tests/pyqt_gui``) emit fail-closed coverage artifacts. The dependent Combined
Coverage Artifact workflow combines them with the instrumented Python-boundary,
backend/microscope, OMERO, and
installed-wheel jobs after the complete matrix succeeds. Its report therefore
describes the union of those instrumented suites; installer and live-viewer
jobs remain separate behavioral gates.

The Documentation workflow also runs the context-aware ``actionlint`` checker
against every GitHub Actions definition from a checksum-verified release
binary. This catches invalid expressions and contexts that a YAML parser cannot
recognize, even when the workflow containing the defect cannot schedule jobs.
A repository-wide regression separately keeps expression-bearing ``run``
blocks below GitHub's hosted parser ceiling.

The Website workflow validates gallery generation against the exact recorded
source candidates rather than waiting for their PyPI releases. Its validation
job checks out recursive submodules, resolves the required projects from their
metadata, builds the landing page, and uploads that validated site artifact.
The dependent deployment job publishes the same artifact without a second
checkout or rebuild. Website evidence therefore remains available while the
separate publication gate is red.

The Windows installer smoke also exercises a staged update while both the old
environment entry point and the stable GUI launcher are held without delete
sharing. It then releases the launcher and verifies that its deferred desktop
projection can be refreshed.

The installed-desktop smoke on Windows and both macOS architectures also runs
the packaged restart worker against a real short-lived parent process and
requires its detached restart command to execute from the installed
environment. It constructs the installed OpenHCS application as well, requires
the main window to reach its painted-ready boundary, and waits for the GUI's
background execution endpoint to return a complete, revisioned function
catalogue. The probe resolves one returned function reference and requires the
ready endpoint's advertised log to be readable and non-empty, then drives the
live UI through a packaged desktop MCP session. It discovers the main and
Datasets windows, invokes the declared code action, verifies its new window, and
captures the main window and newly opened window through the production MCP
snapshot capability before closing the GUI. It requires a readable PNG path and
positive dimensions in the typed capability response, then checks the source and
retained files' byte size and SHA-256 against that response. Both
execution and authenticated UI-bridge endpoints are allocated through the
configured transport declaration; cleanup targets only those endpoints and
removes the bridge descriptor.

The Linux wheel job runs this operation before its installed integration suite.
A complementary desktop candidate matrix runs it on Windows and both macOS
architectures using wheels built from the recursively recorded first-party
submodules. Each job retains the JSON result and native Qt screenshots as a
14-day ``desktop-candidate-gui-*`` artifact. The artifact also retains the
isolated OpenHCS log directory, including the verified execution-server log and
failed endpoint startup journal when readiness is not reached. These candidate
jobs also depend on ``pypi-dependency-readiness``; they are not a
publication-independent lane. Their
completed artifacts describe the exact source graph tested, not a run that was
skipped because the shared prerequisite failed.

The daily Published Release Canary installs the latest stable desktop package
from PyPI on Linux, Windows, and macOS and repeats that live GUI/MCP probe. It is
the post-release signal for a dependency update that leaves package resolution
valid but breaks application startup or desktop-agent operation. Its
``published-gui-*`` artifacts retain the same JSON and screenshot evidence for
14 days.

The native installer jobs build one metadata-discovered wheelhouse from the
recorded first-party submodules, then deliberately provide an unreachable pip
configuration file and unreachable pip and uv primary and extra index
overrides. Windows installation and reinstall, macOS installation, and the
staged-update worker are exercised with that wheelhouse and those overrides.
The jobs require successful completion and reject durable installer logs that
contain the injected index URL. These result/log checks are distinct from
recording the installer's network traffic. Each job opens the actual Windows
or macOS installer, captures its welcome state, activates its primary control,
and waits for progress and completion log markers while retaining native
screenshots at both stages. Windows also checks visible completion controls
before closing the window. These checks precede the installed-desktop and
staged-update probes. The Windows lane also rejects serialized PowerShell
progress records in the durable log. The three window records and
screenshots, plus the complete durable installer log, are retained for 14 days
as ``native-installer-ui-*`` evidence. Each installed desktop pass adds its
flushed phase journal and native GUI snapshots to that artifact, so a timeout
identifies the last completed lifecycle boundary instead of discarding the
child process output. Initial installation and staged update consume the same
profile-owned binary-wheel policy. The dual-architecture macOS lanes therefore
exercise the declared Intel compatibility lines through the released desktop
path rather than a test-only resolver configuration.

For runs on ``main``, the ``code-quality`` job searches the latest 100 workflow
runs for an ancestor whose same job succeeded, reading at most 100 job records
per run. It then checks the cumulative Python change set since that commit. If
it finds no qualifying baseline in that window, it fails instead of selecting
an unchecked boundary. A failed Python change remains in scope on later runs
until that job succeeds. The baseline follows this job's result rather than the
overall workflow result, so a later installer or platform failure does not erase
its successful boundary. The ``code-quality`` job itself still waits for
``pypi-dependency-readiness``.

The standard execution matrix uses ``--it-visualizers none``. A separate Xvfb
job initializes and closes Fiji through PolyStore's declared managed ImageJ
runtime. It runs the synthetic ImageXpress Bio-Formats source-discovery check
in three fresh pytest processes, then runs one manifest-owned Official30 case
through Fiji-only and Fiji+Napari viewer paths. The bounded reader/viewer smoke
complements the wider headless matrix; it does not make every backend and
microscope combination a live-viewer test.

OMERO
-----

OMERO tests require Docker, the OMERO client stack, and supported ZeroC Ice
wheels. The integration helper may start the configured local OMERO stack, but
developers should treat that as an external-state mutation and inspect the test
configuration before running it. Once an OMERO variant is selected explicitly,
failure to reach the complete gateway-and-table-service readiness contract is a
test failure rather than a skip.

.. code-block:: console

   python -m pytest tests/integration \
     --it-backends disk \
     --it-microscopes OMERO \
     --it-dims 3d \
     --it-exec-mode multiprocessing \
     --it-visualizers none

``OMEROInstanceManager`` reads default connection settings from the selected
Compose file's ``x-openhcs-connection`` section; constructor arguments override
them. Close connections owned by a test. See
:doc:`../development/omero_testing` for the owner-boundary strategy.

Failure diagnosis
-----------------

The CI invariants/parity job prints each test name and short failure tracebacks.
If a test stalls for two minutes, Python's fault handler prints its thread stacks;
this diagnostic does not extend the job deadline. For a local reproduction,
add ``-vv --tb=short -o faulthandler_timeout=120`` to the focused pytest command.

The installed GUI probe enables Python's fault handler before loading Qt. The
PyPI installation jobs retain their GUI phase journal, snapshots, and OpenHCS
logs as ``pypi-gui-*`` artifacts, including failed runs. macOS jobs separately
retain available native crash reports as ``pypi-gui-crash-*`` artifacts.
A ready-window result does not replace a successful process exit;
use the phase journal and crash report to distinguish startup from teardown
failures.

Start with the smallest failing variant and add ``-v --tb=short -s``. For ZMQ
failures, begin with the client, server, or viewer log path reported by the
failing launch. With the default ``LoggingConfig`` and no explicit override,
``LoggingConfig.resolved_log_directory()`` uses the application's XDG data
location: ``$XDG_DATA_HOME/openhcs/logs`` when ``XDG_DATA_HOME`` is set and otherwise
``~/.local/share/openhcs/logs``. For viewer failures, first prove the viewer can
start independently. For OMERO failures, distinguish dependency installation,
server readiness, authentication, source projection, and result
materialization. The CI failure step emits OMERO component diagnostics and the
``Tables-0`` log before the container logs so independent table-service startup
is visible. Recovery waits for PolyStore's managed repository and requires that
this manager started the selected Compose stack, including a caller-supplied
Compose file. Merely attaching to an already-running deployment does not enable
that recovery path.

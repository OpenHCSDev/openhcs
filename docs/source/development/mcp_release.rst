Preparing an MCP release
========================

An MCP release is accepted only when the ordinary OpenHCS wheel, local stdio
server, client wrappers, and generated metadata all identify the same version.
Publishing is the final step, not the validation mechanism.

``docs/plans/mcp_release_readiness_20260720.md`` records the historical 0.5.22
release preparation. It is not the current checklist or a product-fact
authority; the procedure below and the referenced scripts/workflow define the
present release path.

Version projection
------------------

Install ``scripts/requirements.txt`` in the release-tool environment. Set the
intended PEP 440 version in ``openhcs/__init__.py``, then synchronize the
install-surface projections:

.. code-block:: bash

   RELEASE_VERSION=$(python -c 'from scripts.sync_mcp_release_metadata import read_package_version; print(read_package_version())')
   python scripts/sync_mcp_release_metadata.py
   python scripts/sync_mcp_release_metadata.py --check
   python scripts/sync_mcp_release_metadata.py --check --expected-version "$RELEASE_VERSION"

The script reads the literal assignment with Python's AST and updates structured
JSON/TOML metadata. This phase needs ``packaging`` but does not import the
OpenHCS runtime. It validates versions, package identity, declared extra names,
and agreement across the three packaging surfaces. Do not edit the same version
independently in the Codex plugin, MCPB manifest, or ``server.json``.

Local validation
----------------

Validate the package-version metadata, then build the actual wheel:

.. code-block:: bash

   python -m pip install -r scripts/requirements.txt
   python scripts/sync_mcp_release_metadata.py --check
   python -m build

Read the synchronized desktop extras, install them from the built wheel into a
disposable environment, and then run the full registry-derived metadata check:

.. code-block:: bash

   DESKTOP_EXTRAS=$(python scripts/sync_mcp_release_metadata.py --print-desktop-extras)
   WHEEL=$(python -c 'from pathlib import Path; wheels = list(Path("dist").glob("*.whl")); assert len(wheels) == 1, wheels; print(wheels[0].resolve())')
   pip install "${WHEEL}[${DESKTOP_EXTRAS}]"
   python scripts/sync_mcp_release_metadata.py --check --capability-requirements

Keep that disposable environment active and run both smoke scripts from outside
the checkout. Supply the source root they must reject and a persistent directory
for the GUI evidence:

.. code-block:: bash

   CHECKOUT_ROOT=/absolute/path/to/OpenHCS
   EVIDENCE_ROOT=/absolute/path/to/smoke-evidence
   cd /absolute/path/outside/the/checkout
   python "$CHECKOUT_ROOT/scripts/smoke_installed_mcp.py" \
     --forbid-import-root "$CHECKOUT_ROOT"
   python "$CHECKOUT_ROOT/scripts/smoke_installed_gui.py" \
     --forbid-import-root "$CHECKOUT_ROOT" \
     --evidence-directory "$EVIDENCE_ROOT"

The MCP smoke test asserts that:

* ``openhcs.__file__`` is outside the forbidden checkout's ``openhcs`` package
  tree; the child reports the same application import root, while its separate
  SDK server source path must match the parent's SDK server module;
* every console script declared by the installed distribution exists and loads
  its callable entry point;
* the combined client environment contains the PySide6 UI dependency;
* health succeeds over a real stdio session and reports the wheel's version;
* the health resource projection reports no missing package resource;
* every document in the packaged knowledge catalogue can be read;
* every native Python example section is derived and readable from the installed
  package; and
* the selected knowledge root is not the forbidden checkout root. This check
  does not individually compare every document path with that checkout.

The same smoke then starts a fresh full-surface stdio client. It checks that
the installed benchmark extension declares and lists its measured-run
inspection and report tools, and that both return structured warnings for an
empty selected run. The default invocation also resolves an empty throughput
manifest through the installed CLI with ``--plan-only``; it checks the declared
plan without creating a sweep directory. These default checks establish
extension packaging and protocol binding, not executed-run or numerical
equivalence evidence.

The optional ``--exercise-measured-execution`` flag adds real execution: it
generates an isolated synthetic plate, runs an ordinary pipeline through MCP
and the installed measured CLI, and compares their receipt provenance, job
identities, outcome-only scope, and separate output roots. It does not compare
output pixels. The Linux ``wheel-integration-test`` job selects that mode; the
release smoke commands shown above do not.

The GUI smoke allocates isolated execution and authenticated UI-bridge endpoints
through the configured transport declaration, constructs the installed
application with its declared logging configuration, and waits for its
painted-ready boundary. It requires the background execution endpoint to return
a complete, revisioned function catalogue, resolves one returned function
reference, and verifies that the ready endpoint's advertised log is readable
and contains output. A packaged desktop MCP session then verifies health and
version identity, discovers the live main and Datasets (``datasets``) windows,
and invokes the declared dataset code action (``show_dataset_code``). The probe
requires the registered window count to increase and at least one new window
identity to appear. It captures the main window and every new identity through
the production MCP snapshot capability; it does not independently check each
new window's class against a code-editor type. It verifies each PNG's path,
dimensions, byte size, and SHA-256 before closing the GUI, removing the bridge descriptor,
and terminating only its allocated execution endpoint. The probe selects its
explicit bridge descriptor and allocated execution endpoint rather than an
already running desktop server.

Client artifacts
----------------

Validate the Codex plugin and its workflow skill with the current Codex plugin
validators. Validate and pack the Claude artifact with the official ``mcpb``
CLI:

.. code-block:: bash

   MCPB_ROOT=packaging/mcpb/openhcs
   mcpb validate "$MCPB_ROOT/manifest.json"
   mcpb pack "$MCPB_ROOT" dist/openhcs.mcpb

Manifest validation and packing do not execute the bundled ``server/main.py``.
Check that this entrypoint invokes the application-activated OpenHCS stdio
adapter, then qualify the bundle through its own launch path. The installed
console-script smoke and native installer client registration exercise different
entrypoints and do not establish MCPB startup.

Production MCPB artifacts require the project release certificate. A development
self-signed artifact is not a public release.

Registry preparation
--------------------

The PyPI README contains the MCP Registry ownership marker. The tag workflow's
build job validates ``server.json`` against its declared schema before
publishing the matching wheel. A dependent Registry-only job rechecks the exact
tag and generated metadata, then polls the exact-version PyPI JSON endpoint
every five seconds for up to 15 minutes until the release exposes at least one
downloadable file. Only after that signal succeeds does it download and verify
the pinned ``mcp-publisher``, run the publisher's live validator, authenticate
through GitHub Actions OIDC, and publish the metadata. No MCP Registry secret or
second release action is required. The Registry points to PyPI; it does not host
OpenHCS code.

The build/upload job has no OIDC permission. ``id-token: write`` and read-only
repository access are scoped to the dependent Registry publication job.

Registry versions are immutable. Official publication is therefore the final
tag-workflow action. If the Registry is unavailable after PyPI succeeds,
dispatch the same publish workflow with the already-published
``release_version``; its release-commit verification runs again, the
build/upload jobs remain skipped, and then the Registry job runs. Use interactive
``mcp-publisher login github`` followed by ``mcp-publisher publish`` only as a
manual recovery path, not as the normal release procedure.

CI and publication gates
------------------------

The cross-platform and cross-Python matrix separates current-source evidence
from publication evidence. Source-candidate jobs recursively check out the
recorded submodules, build every metadata-discovered first-party wheel, verify
that their declared version ranges can coexist, and test those installed
wheels outside the checkout. The current workflow nevertheless makes these
source-candidate jobs depend on ``pypi-dependency-readiness``. A failure of that
prerequisite can therefore suppress candidate feedback even though the jobs
build their own source wheels. ``python-314-core-tests`` runs the Python
3.14 core and MCP suite from installed candidate wheels without the unavailable
CellProfiler parity oracle. Separately, ``wheel-integration-test`` runs the
installed GUI/MCP probe before its installed integration suite. That Linux job
uses Qt's offscreen platform and currently uploads coverage, not its GUI evidence
directory.

The ``desktop-candidate-canary`` matrix builds the same recursively recorded
first-party wheels and runs the probe on Windows and both macOS architectures.
That matrix retains its typed JSON result, Qt widget captures, and isolated GUI
and execution-server logs for 14 days. The probe fails when the exact log
advertised by its ready execution endpoint is absent or empty. The matrix
currently depends on the PyPI readiness job. The native Windows and
dual-architecture macOS installer matrix has that prerequisite too. Its build
stages a CI-only OpenHCS version, builds one metadata-discovered wheelhouse from the recorded submodules, and supplies
that wheelhouse to the real bootstrap installers and staged updater. Each lane
opens the shipping ``.exe`` or ``.app``, captures its welcome window, activates
the native primary control, and requires the visible workflow to reach both
installation progress and successful completion. Window metadata and
screenshots for all three states, together with the complete durable installer
log, remain available as a 14-day ``native-installer-ui-*`` artifact. The
installed application and staged update are then exercised from the environment
published by that wizard. The same artifact retains a flushed phase journal and
native GUI snapshots for each installed desktop acceptance pass, including a
partial journal when a deadline or process failure interrupts the pass.

Before publication begins, the tag workflow resolves one annotated tag to its
exact commit. By default its verifier requires successful Integration Tests and
Documentation runs for that commit. The existing owner-override annotation in
an annotated tag instead skips that readiness invocation and emits a workflow
warning; it is not evidence that either workflow passed. Version/tag validation
and later dependency, build and publication checks still run. The ordinary
``release-ops cut`` entry point does not create this override.

Every installer, package, recovery, and Registry job checks out the resolved
commit rather than the workflow-dispatch branch. The publish job repeats the installed-wheel smoke before upload and rejects a tag
whose version differs from the package authority or generated release metadata.

Pull requests do not run the Integration Tests matrix. They run
``pr-checks.yml`` (a unit subset and the smoke paths on Linux),
``refactor-guardrails.yml``, and — when documentation, packaging, submodule, or
workflow paths change — ``docs.yml``. The matrix and the Documentation workflow
also run on manual dispatch, on ``v*`` tags, and nightly against ``main``.
Before tagging, dispatch both on the release commit unless the nightly run
already covered it. Release readiness accepts a completed successful run for
the exact release commit from any of those events; runs are concurrent per
event and Git ref, and a cancelled predecessor is neither a failure to repair
nor release evidence.

External workflow actions are pinned to full commit SHAs. The
``github-actions`` entry in ``.github/dependabot.yml`` proposes grouped weekly
updates to those pins. Review each update as release-infrastructure code and
require the ordinary Integration Tests and Documentation gates before merging
it; do not replace an immutable pin with a movable version tag.

The independent dependency-readiness job fetches the recorded submodule release
tags, validates exact OpenHCS dependency floors and breaking-series ceilings,
rejects published-input drift from those tags, waits until the exact wheels are
visible through PyPI's installer-facing index, and projects hash-pinned wheel
URLs into the public-package jobs. In the current workflow it also gates the
source-candidate and native-installer matrices, as well as the GUI, OMERO,
parity, and viewer jobs that declare it in ``needs``. An unpublished dependency
can therefore prevent those jobs from running; a local candidate wheelhouse
does not remove that workflow dependency.

The maintained Qt GUI workflow suite consequently runs against the exact recorded
pyqt-reactive source snapshot. Published-dependency and installed-wheel jobs
remain the proof for the public package boundary. The Python quality gate
diffs against an ancestor whose ``code-quality`` job completed successfully.
The resolver examines at most 100 recent workflow runs and 100 jobs per run;
it fails if that bounded search finds no eligible ancestor. This baseline is
independent of unrelated publication and platform job conclusions, while an
unrelated follow-up commit cannot discard the selected cumulative changes.

The independent Documentation workflow runs the context-aware ``actionlint``
checker across every GitHub Actions definition. Its release binary and checksum
are pinned, so an invalid expression or unavailable context fails outside the
workflow being checked instead of first appearing as an unscheduled release
matrix. A repository-wide regression also keeps expression-bearing ``run``
blocks below GitHub's hosted parser ceiling.

The scheduled Published Release Canary installs the latest stable desktop
package from PyPI on Linux, Windows, and macOS, then runs the same GUI/MCP
probe and retains its Qt widget captures. Its Linux lane explicitly uses the
offscreen platform; it does not demonstrate physical desktop-window interaction.
It detects dependency drift that occurs after a release, while the release-candidate and publication gates
prevent known drift from being published.

The native installer lanes resolve the prepared first-party candidates from
their metadata-discovered local wheelhouse while injecting an unreachable
workstation pip configuration and unreachable pip and uv primary and extra
index overrides. The Windows installation, reinstall, and staged-update paths
and the macOS installation must complete under that injected configuration;
the log checks reject the injected index URL. This exercises those specific
overrides, not every possible runner package-index setting, and is not a
network-traffic measurement. The Windows lane also rejects serialized
PowerShell progress records in the durable installer log. The installer profile projects one binary-wheel
policy into initial installation and staged update. The dual-architecture
macOS lanes therefore exercise the declared Intel compatibility lines through
the same wheel-backed path used by the released desktop.

Tag and publish
---------------

After the release-candidate matrix is green and the release commit is on
``main``, run the repository release entry point from a clean checkout:

.. code-block:: bash

   pip install "git+https://github.com/OpenHCSDev/release-ops@4105aa9993670dbf84d03fafd3d01e39028570a1"
   release-ops cut --pre-check-command "python scripts/sync_mcp_release_metadata.py --check --expected-version {version}"

The script proves that the checkout is clean, on ``main``, synchronized with its
configured upstream, and contains clean recursive submodules at their recorded
commits. It requires a package version newer than the version reported by
PyPI's project response, synchronized release metadata, a valid package build,
and successful Integration Tests and Documentation runs for the exact commit.
That version comparison is not an exact-version absence query; upload still
fails if the target distribution version already exists. After confirmation,
it pushes one annotated ``v<version>`` tag through the configured upstream remote. Do not
create a second MCP-specific or installer-specific tag.

That tag starts ``.github/workflows/publish.yml``. After commit verification,
native installer and platform-wheel builds can run in parallel. The publication
job waits for the installer, native-wheel and Windows-wheel-signing jobs,
builds the source distribution, validates the collected wheels, and smoke-tests
an installed Linux desktop wheel outside the checkout. After publishing the
wheels and source distribution to PyPI, it creates one GitHub Release containing
those Python artifacts plus the directly runnable
``OpenHCS-Windows-Installer.exe`` and the single-file
``OpenHCS-macOS-Installer.dmg``. The dependent MCP Registry job waits until the
exact PyPI version is downloadable, validates the generated registry metadata,
and publishes it through GitHub OIDC. In parallel, the dependent Microsoft
Store job invokes ``.github/workflows/msix.yml`` to package that published PyPI
release into one self-contained ``OpenHCS-Store-Upload.msix`` using the tag's
rendered installer contract and ``packaging/msix/store-identity.json``, prove
Smart App Control CodeIntegrity and signed Bio-Formats Java runtime loading
inside a test-signed installation, upload the ``openhcs-msix`` workflow
artifact, and submit the unsigned ``OpenHCS-Store-Upload.msix`` to Microsoft
Partner Center when Partner Center credentials are configured.

Monitor the tag workflow at the Actions URL printed by ``release-ops cut``.
The release is complete only when the installer-build, PyPI/GitHub Release,
MCP Registry, and Microsoft Store MSIX jobs have all succeeded; a pushed tag by
itself is not completion.

Recovery publication
--------------------

Every manual recovery starts from an existing annotated version tag. The
workflow resolves that tag to one commit, verifies its release-candidate
evidence, and checks out that commit in every participating job.

If the tag workflow failed before uploading anything to PyPI, publish the
complete release from that tag:

.. code-block:: bash

   RELEASE_VERSION=$(python -c 'from scripts.sync_mcp_release_metadata import read_package_version; print(read_package_version())')
   gh workflow run publish.yml \
     --field release_version="$RELEASE_VERSION" \
     --field publish_python_package=true \
     --field publish_desktop_installers=true

This path validates and smoke-tests the built wheel, publishes the wheel and
source distribution to PyPI, assembles the GitHub Release with both native
installers, then publishes the matching official MCP Registry entry. It reuses
the existing tag. The upload remains fail-closed when that PyPI version already
exists so independently rebuilt files cannot be mistaken for the published
artifacts.

If PyPI publication completed before GitHub Release assembly, rebuild the
release assets from the verified tag without uploading the Python distribution
again:

.. code-block:: bash

   gh workflow run publish.yml \
     --field release_version="$RELEASE_VERSION" \
     --field publish_python_package=false \
     --field publish_desktop_installers=true

This path downloads the exact wheel and source distribution already owned by
PyPI and verifies their declared SHA-256 digests. It builds both native
installers, attaches the complete asset set to the existing tag, and continues
to MCP Registry publication. The Python files on PyPI and GitHub are therefore
byte-identical, while every native artifact comes from the commit resolved by
the release tag.

If PyPI, GitHub Release, and MCP Registry publication have already succeeded
and only Microsoft Store Partner Center submission needs to be backfilled or
retried for that tag:

.. code-block:: bash

   gh workflow run publish.yml \
     --field release_version="$RELEASE_VERSION" \
     --field publish_python_package=false \
     --field publish_desktop_installers=false \
     --field publish_microsoft_store=true

This path verifies the annotated tag and exact-commit release evidence, skips
PyPI, GitHub Release, and MCP Registry re-upload, builds and CodeIntegrity-tests
``OpenHCS-Store-Upload.msix`` from the published PyPI release, and commits the
submission in Partner Center.

Native installer signing
------------------------

Pull-request and local installer builds are intentionally unsigned. Production
tag and installer-recovery builds also publish unsigned native assets while
publisher credentials are absent, and disclose that mode in the workflow
summary and GitHub Release text. This temporary bootstrap policy keeps the
native installers available before certificate enrollment is complete.

Signing remains fail-closed after it is selected. A configured Windows
certificate thumbprint routes the job to the signing runner. A configured
macOS certificate selects Developer ID signing and notarization. In either
case, an inaccessible key, incomplete remaining configuration, expired
certificate, or failed validation stops the release rather than silently
downgrading to unsigned output.

Windows uses the same low-cost certificate-store route as Fiji's Jaunch
launchers. The production private key is non-exportable and remains in Certum
SimplySign or another Windows-compatible hardware/cloud provider. SignTool
selects the corresponding certificate from the current Windows user's
``My`` store by its exact SHA-1 thumbprint. Configure that public thumbprint as
one repository variable, not a secret:

.. code-block:: text

   OPENHCS_WINDOWS_SIGNING_CERTIFICATE_THUMBPRINT

When the thumbprint is configured, the Windows job targets a self-hosted runner
with all of these labels:

.. code-block:: text

   self-hosted
   windows
   x64
   openhcs-signing

Without the thumbprint, the same installer source is built on
``windows-latest`` and uploaded unsigned with a workflow warning.

Prepare that runner under the same interactive Windows user that owns the
certificate-store projection:

1. Install Windows SDK Signing Tools, Certum SimplySign Desktop (or the chosen
   provider's equivalent), and the GitHub Actions runner.
2. Connect SimplySign from the desktop session and confirm that the selected
   certificate and private key appear in ``Cert:\CurrentUser\My``.
3. Assign the runner's custom ``openhcs-signing`` label and start the runner
   interactively from that connected session. Do not run it as another user or
   a background service that cannot access the virtual card or PIN dialog.
4. Push the release tag. A PIN-backed card may prompt during SignTool; a
   pinless card signs immediately. The signing step has a bounded timeout and
   the release fails if access is not authorized.

Certum documents SimplySign Desktop plus its mobile application as required to
link the cloud certificate to the signing computer. It documents SignTool
selection by ``/sha1 <thumbprint>`` and states that PIN-backed cards show a PIN
dialog while pinless cards sign without that prompt. It does not document a
safe unattended GitHub-hosted-runner login flow, so OpenHCS does not claim or
configure one.

The helper checks the exact certificate-store object, ``HasPrivateKey``,
validity period, and code-signing EKU before signing the existing
``OpenHCS-Windows-Installer.exe``. Actual provider/key access is exercised by
SignTool; that operation must succeed. It uses SHA-256 with Certum's RFC 3161
timestamp service, runs SignTool with the default Authenticode policy, and then
requires PowerShell's native signature object to report ``Valid``, the exact
configured signer thumbprint, and a timestamp-authority certificate.

The same helper can be invoked outside Actions after SimplySign is connected:

.. code-block:: powershell

   $env:OPENHCS_WINDOWS_SIGNING_CERTIFICATE_THUMBPRINT = "<40-character thumbprint>"
   .\packaging\installers\windows\Sign-Installer.ps1 `
       -ArtifactPath .\OpenHCS-Windows-Installer.exe

The macOS job requires a Developer ID Application certificate, not a Developer
ID Installer certificate, because the shipped objects are an application and
disk image rather than a flat installer package. It also requires a team App
Store Connect API key authorized for the Apple notary service; Apple does not
permit individual App Store Connect API keys to use ``notarytool``. Store:

.. code-block:: text

   OPENHCS_MACOS_SIGNING_CERTIFICATE_BASE64
   OPENHCS_MACOS_SIGNING_CERTIFICATE_PASSWORD
   OPENHCS_MACOS_DEVELOPER_IDENTITY
   OPENHCS_MACOS_NOTARY_KEY_BASE64
   OPENHCS_MACOS_NOTARY_KEY_ID
   OPENHCS_MACOS_NOTARY_ISSUER_ID

The certificate secret is the base64 encoding of the P12 containing the
Developer ID Application certificate and private key. The identity secret is
the full identity label shown by ``security find-identity -v -p codesigning``.
The notary-key secret is the base64 encoding of the App Store Connect ``.p8``
key; the key ID and issuer ID are the corresponding App Store Connect values.

The workflow imports the certificate into an ephemeral keychain, signs the app
with hardened runtime and a secure timestamp, verifies that signature, builds
and signs the DMG, and submits the exact DMG with ``notarytool --wait``. It
requires the returned status to be ``Accepted``, retrieves the authoritative
log for that exact submission with the same credentials, emits the complete
log so Apple warnings remain visible, and independently requires the log status
to be ``Accepted``. Only then does it staple and validate the ticket and run a
Gatekeeper assessment before upload. Temporary keychains, certificate files,
notarization logs, and API-key files are removed by the trust helper.

The DMG is the trust acceptance boundary because it is the exact outermost
file distributed to users. Apple directs custom distributions to sign nested
code from the inside out, notarize only the outermost supported container, and
staple that distributed container. Submitting a DMG also generates tickets for
its nested code. The workflow therefore verifies the enclosed app before
building the DMG, notarizes and staples the signed DMG, rechecks the final DMG
signature and structure after stapling, and assesses that DMG with ``spctl
--type open --context context:primary-signature``. ``spctl`` uses the same
security-assessment policy subsystem as Gatekeeper.

Publisher setup should follow the current primary platform guidance:

* `Microsoft Authenticode timestamping and SignTool
  <https://learn.microsoft.com/en-us/windows/win32/seccrypto/time-stamping-authenticode-signatures>`_.
* `Microsoft PowerShell Authenticode signature inspection
  <https://learn.microsoft.com/en-us/powershell/module/microsoft.powershell.security/get-authenticodesignature>`_.
* `Certum Open Source Code Signing in the Cloud
  <https://shop.certum.eu/open-source-code-signing-on-simplysign.html>`_.
* `Certum SignTool cloud-signing instructions
  <https://support.certum.eu/en/signing-the-code-using-tools-like-signtool-and-jarsigner-instruction/>`_.
* `Jaunch's Fiji-compatible Windows signing guide
  <https://github.com/apposed/jaunch/blob/5dbbcb8b865aaeb4f0a1c508d8bfc73f3ff0d0cf/doc/WINDOWS.md>`_.
* `GitHub self-hosted runner labels
  <https://docs.github.com/en/actions/how-tos/manage-runners/self-hosted-runners/use-in-a-workflow>`_.
* `Apple Developer ID
  <https://developer.apple.com/developer-id/>`_.
* `Apple custom notarization workflow
  <https://developer.apple.com/documentation/security/customizing-the-notarization-workflow>`_.
* `Apple App Store Connect API key types
  <https://developer.apple.com/documentation/appstoreconnectapi/creating-api-keys-for-app-store-connect-api>`_.
* `Apple packaging guidance for nested distributions
  <https://developer.apple.com/documentation/xcode/packaging-mac-software-for-distribution>`_.
* `Apple Gatekeeper assessment with ``spctl``
  <https://developer.apple.com/library/archive/technotes/tn2206/_index.html>`_.
* `Microsoft Store Developer CLI GitHub Actions setup
  <https://learn.microsoft.com/en-us/windows/apps/publish/msstore-dev-cli/github-actions>`_.
* `Microsoft Store Developer CLI command reference
  <https://learn.microsoft.com/en-us/windows/apps/publish/msstore-dev-cli/commands>`_.

Do not test the production path with self-signed credentials: that would prove
only file mutation, not the user-facing Windows or macOS trust chain. After
preparing the real Windows signing host and Apple secrets, validate them with a
release candidate tag only after the normal integration matrix is green.

Microsoft Store Partner Center submission
-----------------------------------------

The Microsoft Store signs submitted MSIX packages directly, so Partner Center
submission does not depend on the self-hosted Authenticode certificate runner.
``packaging/msix/store-identity.json`` owns the reserved Store identity
(``OpenHCSDev.OpenHCS``, Store ID ``9P22G7KXMZCN``), and
``.github/workflows/msix.yml`` is the single workflow owner for MSIX
construction, Smart App Control CodeIntegrity verification, and Partner Center
upload. Configure four repository secrets from the Microsoft Entra application
linked to Partner Center under Account settings -> User management -> Microsoft
Entra applications:

.. code-block:: text

   MSSTORE_TENANT_ID
   MSSTORE_SELLER_ID
   MSSTORE_CLIENT_ID
   MSSTORE_CLIENT_SECRET

While all four secrets are absent, automatic tag releases still build and
CodeIntegrity-verify ``OpenHCS-Store-Upload.msix``, retain it in the
``openhcs-msix`` workflow artifact, and disclose unconfigured Partner Center
submission in the workflow summary without blocking PyPI, GitHub Release, or
MCP Registry publication. Partial secret configuration (one to three secrets
set) or an explicit ``workflow_dispatch`` request to submit to the Store fails
closed immediately before package construction. Once all four secrets are
configured, ``msstore publish`` uploads ``OpenHCS-Store-Upload.msix`` with
``--replacePackages`` and commits the submission to Partner Center
certification without polling multi-hour Store review in CI.

External steps
--------------

Repository automation runs the checks described above. These actions still
require publisher-controlled external state:

* PyPI and GitHub Release publication;
* production MCPB code signing;
* Codex and Claude directory submissions.

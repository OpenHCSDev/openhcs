Capture and publish gallery media
=================================

This guide shows OpenHCS maintainers how to capture declared UI surfaces or
real X11 application windows and derive bounded public media from immutable
source captures with ``scripts.capture_media_gallery``. The workflow does not
draw, blur, replace, synthesise, or otherwise fabricate application content.
Make changes to visible UI state in the application before capture.

The workflow keeps four concerns separate:

1. OpenHCS and its integrations create the real session.
2. A lossless PNG or FFV1 Matroska file records that session.
3. Nominal gallery scenario declarations own stable IDs, capture targets, publication targets, published filenames, copy, layout, and scientific evidence.
4. One typed JSON manifest owns each capture-specific crop, trim, resolution bound, size bound, frame rate, and poster timestamp. Its output inventory must match the selected scenario declaration.

Source hashes, dimensions, formats, and durations are generated from the
accepted captures. They are not copied into scenario declarations.

The website cards, RTD workflow figures, and public checksum record are generated
projections of the scenario declarations. Captions, scenario descriptions,
accessibility text, feature claims, and website layout therefore do not drift
into documentation pages or the private transformation manifest.

Host requirements
-----------------

Run the capability report before a capture session:

.. code:: bash

   python -m scripts.capture_media_gallery doctor

The report includes executable paths and versions so the exact toolchain can be preserved with the capture report.

- Building and validating media requires FFmpeg and FFprobe.
- ``capture-scenario-still`` additionally requires a live UI bridge descriptor and the local UI-bridge transport dependencies.
- ``capture-still`` additionally requires ImageMagick.
- ``record-window`` additionally requires ``xdotool`` and an X11 display.

Wayland-only hosts can record a lossless PNG or Matroska source with their compositor's capture tool, then use the same manifest-based plan, build, and validate commands. Missing optional tools produce an actionable error rather than an import failure.

Capture immutable sources
-------------------------

For a scenario whose nominal target is exposed by the UI bridge, capture the declared target directly. The scenario owns the stable window identity; the command does not repeat a widget name or native window ID:

.. code:: bash

   python -m scripts.capture_media_gallery capture-scenario-still \
     multi-plate-overview \
     --source-root /absolute/private/gallery-captures \
     --output raw/multi-plate-overview.png \
     --descriptor-file-path /absolute/path/to/ui-bridge-descriptor.json

The command resolves its timeout through the same UI bridge timeout authority used by MCP, requests the declared widget snapshot, verifies the returned path, PNG suffix, SHA-256, and dimensions, and atomically moves the accepted source into the capture root. It refuses to overwrite an existing source.

To refresh the complete stable-window reference, run the registry-derived batch:

.. code:: bash

   python -m scripts.capture_media_gallery capture-ui-window-references \
     --source-root /absolute/private/ui-window-captures \
     --output-root website/assets/gallery \
     --descriptor-file-path /absolute/path/to/ui-bridge-descriptor.json \
     --force

The batch discovers stable windows from their registered UI identities, derives
source and output filenames, captures each live surface, builds bounded WebP
derivatives, updates ``source-capture-evidence.json``, and regenerates the
release-media record. Adding a stable window identity therefore extends the
capture and documentation inventory without editing this command or a screenshot
list. ``--force`` replaces only the generated WebP derivatives; existing lossless
sources remain immutable.

Contextual task states use a second declaration-selected batch. Run it against
a newly launched desktop with isolated XDG cache, configuration, and data roots:

.. code:: bash

   env \
     XDG_CACHE_HOME=/absolute/private/ui-session/cache \
     XDG_CONFIG_HOME=/absolute/private/ui-session/config \
     XDG_DATA_HOME=/absolute/private/ui-session/data \
     OPENHCS_ENABLE_UI_BRIDGE=true \
     OPENHCS_UI_BRIDGE_DESCRIPTOR_DIR=/absolute/private/ui-session/descriptors \
     openhcs

Use the descriptor written into that session's descriptor directory:

.. code:: bash

   python -m scripts.capture_media_gallery capture-ui-context-references \
     --fixture-root /absolute/private/ui-context-fixture \
     --source-root /absolute/private/ui-context-captures \
     --output-root website/assets/gallery \
     --descriptor-file-path /absolute/path/to/ui-bridge-descriptor.json \
     --force

The command selects the one assay blueprint marked as the documentation fixture,
projects its existing master-demo definition, allocates an available declared
IPC endpoint pair, generates the plate, applies the Plate Manager document, and
runs init, compile, and execution through the existing MCP workflow operations.
It then discovers the live ObjectState scopes, tabs, actions, and transient
window identities required by every contextual gallery declaration. No plate
name, callable, tab index, widget path, or screenshot list is copied into the
capture runner.

The batch waits for each semantic UI postcondition, including completion of the
navigation flash before a nested function form is captured. Its evidence record
includes the selected fixture declaration, plate path, private session root, and
viewer port. The fixture and source roots are immutable: use new roots for a new
capture attempt. ``--force`` still applies only to generated public derivatives.

Stable-window and contextual batches serve different documentation needs. The
stable batch provides complete registered-window reference coverage. The
contextual batch provides selected task states whose mechanics cannot be shown
by an empty window alone. Message-only updater and error dialogs remain
transient feedback rather than a screenshot inventory; document their message
and recovery at the owning task instead. The current OMERO alpha has no
supported desktop management window to capture.

For a human-reviewed native window that does not expose a trusted snapshot leaf, list visible X11 windows and note the ID of the intended window:

.. code:: bash

   wmctrl -lx

Capture a still:

.. code:: bash

   python -m scripts.capture_media_gallery capture-still \
     --source-root /absolute/private/gallery-captures \
     --window-id 0x04600007 \
     --output raw/interface.png

Record a fixed window rectangle as lossless FFV1:

.. code:: bash

   python -m scripts.capture_media_gallery record-window \
     --source-root /absolute/private/gallery-captures \
     --window-id 0x04600007 \
     --output raw/interaction.mkv \
     --duration-seconds 18 \
     --fps 30 \
     --no-mouse \
     --display "${DISPLAY}"

Keep the selected window stationary on an isolated display while recording.
The command resolves its geometry once and records that fixed screen rectangle;
it does not follow the target. Moving the target or placing another window over
that rectangle can record unrelated content. Use ``--no-mouse`` when every
visible interaction is driven through MCP; the capture report records that
policy. Keep the default pointer capture for a separately labelled human UI
demonstration.

Capture commands check for an existing source before writing, then publish via
atomic replacement. They do not lock a source path across processes. Use one
writer per source path; the existing-file check is not cross-process no-clobber
arbitration.

Declare derivatives once
------------------------

The manifest has no separate format field. The validated filename suffix selects the authoritative WebP, MP4, WebM, or GIF encoding declaration, so a format string cannot drift from its codec.

.. code:: json

   {
     "schema_version": 2,
     "captures": [
       {
         "scenario_id": "multi-plate-overview",
         "source": "raw/interface.png",
         "crop": {
           "x": 20,
           "y": 40,
           "width": 1800,
           "height": 1080
         },
         "outputs": [
           {
             "filename": "multi-plate-overview.webp",
             "max_width": 1600,
             "max_height": 1000,
             "max_bytes": 1200000
           }
         ]
       },
       {
         "scenario_id": "lazy-inheritance",
         "source": "raw/interaction.mkv",
         "crop": {
           "x": 20,
           "y": 40,
           "width": 1800,
           "height": 1080
         },
         "trim": {
           "start_seconds": 3.25,
           "duration_seconds": 10
         },
         "outputs": [
           {
             "filename": "lazy-inheritance-poster.webp",
             "max_width": 1600,
             "max_height": 1000,
             "max_bytes": 1200000,
             "frame_at_seconds": 1.5
           },
           {
             "filename": "lazy-inheritance.webm",
             "max_width": 1600,
             "max_height": 1000,
             "max_bytes": 6000000,
             "fps": 24
           },
           {
             "filename": "lazy-inheritance.mp4",
             "max_width": 1600,
             "max_height": 1000,
             "max_bytes": 8000000,
             "fps": 24
           }
         ]
       }
     ]
   }

Motion trims are limited to 30 seconds. Derived filenames must be lowercase basenames made from letters, numbers, and single hyphens. This keeps URLs stable and prevents an output from escaping the destination root.

Use WebM as the primary website animation, MP4 as the broad compatibility fallback, and the poster WebP for reduced-motion and unloaded states. GIF is optional and intended for sharing where video is unavailable; it is usually larger than either video encoding.

Plan, build, and verify
-----------------------

Inspect exact commands before writing:

.. code:: bash

   python -m scripts.capture_media_gallery plan \
     --manifest /absolute/private/gallery-captures/manifest.json \
     --source-root /absolute/private/gallery-captures \
     --output-root website/assets/gallery

``plan`` validates paths and typed records but does not require source files, probe media, create directories, or write outputs.

Build each derivative atomically and preserve the JSON report:

.. code:: bash

   python -m scripts.capture_media_gallery build \
     --manifest /absolute/private/gallery-captures/manifest.json \
     --source-root /absolute/private/gallery-captures \
     --output-root website/assets/gallery \
     > /absolute/private/gallery-captures/build-report.json

The report records source and derivative SHA-256 hashes, dimensions, byte sizes, codecs, and durations. Existing derivatives are rejected by default. After reviewing the manifest and source, ``--force`` may atomically replace derivatives; it never permits replacing a source capture.

Re-run verification independently before staging website assets:

.. code:: bash

   python -m scripts.capture_media_gallery validate \
     --manifest /absolute/private/gallery-captures/manifest.json \
     --source-root /absolute/private/gallery-captures \
     --output-root website/assets/gallery \
     > /absolute/private/gallery-captures/validation-report.json

Validation fails if an output is missing, uses the wrong codec, exceeds its dimensions or byte budget, or has a duration inconsistent with the declared trim. Encoder versions can change exact compressed bytes, so reproducibility means preserving the manifest, source hash, command plan, toolchain report, and build report together.

Privacy and scientific-integrity review
---------------------------------------

Complete this review before capture:

- Use redistributable example data or a session whose visible metadata is safe to publish.
- Close unrelated windows, terminals, notification surfaces, file managers, and private browser tabs.
- Use public-safe plate names and paths in the actual running application.
- Disable desktop notifications for the recording period.
- Avoid showing credentials, tokens, usernames, hostnames, patient or subject identifiers, unpublished measurements, and private local paths.

Complete this review after capture:

- Inspect every lossless source at full resolution before deriving outputs.
- Inspect each poster, the first and last frame, and the full animation.
- Confirm that cropping excludes only irrelevant window chrome or surrounding desktop space. Cropping is not a substitute for redaction.
- If private content appears inside the intended application frame, correct the real session and capture it again. Do not paint over the source.
- Confirm that the final caption describes only behaviour visible in the media and verified in the running software.
- Keep lossless sources and reports in controlled storage. Publish only reviewed derivatives.

Reproducible capture record
---------------------------

For each accepted media group, retain:

- the source PNG or FFV1 Matroska file;
- the JSON manifest;
- the ``doctor`` toolchain report;
- the dry-run command plan;
- the build and validation reports;
- dataset provenance and redistribution evidence;
- the OpenHCS commit and package version;
- the human privacy and claim-verification sign-off.

These records are capture provenance, not a second registry of OpenHCS scenarios or website claims. Inspect the declaration-owned scenario and target catalog with:

.. code:: bash

   python -m scripts.capture_media_gallery catalog

The checked-in source-capture evidence records facts measured from accepted
sources. The release record combines that generated evidence with the complete
declaration-derived asset inventory and website-card projection. Each scenario
leaf supplies its copy, accessibility text, representative static image, layout,
capture target, publication targets, derivative contract, and optional scientific
evidence. The website builder reads its generated card projection without
importing OpenHCS, while the Sphinx directive resolves documentation-enabled
scenarios from the same nominal declarations. Neither deployment surface
acquires a second gallery inventory.

After a declaration or accepted asset changes, regenerate the checked-in projection and verify it exactly:

.. code:: bash

   python -m scripts.gallery_catalog
   python -m scripts.gallery_catalog --check

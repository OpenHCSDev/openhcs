Install and start OpenHCS
=========================

This how-to guide gets the supported desktop application running. To learn the
workflow through a bounded example after installation, follow
:doc:`../guide_for_biologists/intro_stitching`.

Requirements
------------

- Windows or macOS for the desktop installer; Python is included
- Python 3.11 through 3.14 for a manual base or core-service installation on
  Windows, macOS, or Linux
- A CUDA 12 compatible environment only if you choose the optional ``gpu``
  dependencies

Desktop installers
------------------

For Windows or macOS, download the installer from the
`latest OpenHCS release <https://github.com/OpenHCSDev/OpenHCS/releases/latest>`_.
The installer creates an isolated environment under your user account by
default and includes the desktop GUI, local MCP server, CellProfiler
compatibility, Bio-Formats, Napari, and Fiji/ImageJ. It does not require an
existing Python installation.

You do not need to remove package indexes configured for another Python
project. The desktop installers and in-app updater use their private uv
executable and ignore workstation pip configuration files plus inherited pip
or uv primary and extra package-index overrides.

Open the downloaded installer and follow the prompts. When installation
finishes, launch **OpenHCS** from the created shortcut. The installer shows its
live output while it works and keeps the complete installation log available
from the finished page. Fiji uses a cached, checksummed Fiji/JDK bundle and
Python bridge overlay. Allow time for the initial download and setup; an
already prepared runtime cache is reused.

.. important::

   Automatic updates require an official installer-managed Windows or macOS
   environment. If OpenHCS reports that automatic updates are unavailable,
   save your work, close the application, and run the latest official installer.
   Manual and editable environments are not eligible for that updater. An
   in-app update prepares and verifies a separate replacement environment before
   publishing it.

If macOS blocks the official bootstrap, follow `Apple's current Gatekeeper
override instructions
<https://support.apple.com/guide/mac-help/open-an-app-by-overriding-security-settings-mh40617/mac>`_.
Only approve the installer downloaded from the official OpenHCS GitHub release;
do not disable Gatekeeper for unrelated applications.

Manual Python installation
--------------------------

Create a virtual environment, then install the same CPU-safe capability set as
the desktop installer:

.. note::

   Python 3.11 through 3.14 are supported for the base package and runtime
   extras, including ``cellprofiler-compat``. On Python 3.14, the ``dev`` extra
   omits the development-only ``centrosome`` parity oracle; the production
   ``cellprofiler-compat`` extra does not require it.

.. code-block:: bash

   python -m pip install --upgrade pip
   python -m pip install "openhcs[gui,viz,bioformats,mcp,cellprofiler-compat]"
   openhcs

For a smaller environment, install only the capabilities you need:

.. code-block:: bash

   python -m pip install "openhcs[gui]"
   python -m pip install "openhcs[gui,napari]"
   python -m pip install "openhcs[gui,fiji]"
   python -m pip install "openhcs[gui,viz]"       # both viewers
   python -m pip install "openhcs[gui,gpu]"       # CUDA libraries

The base package can be installed for headless imports and services with
``python -m pip install openhcs``. Do not install the ``gpu`` extra on a
CPU-only system. See :doc:`../user_guide/cpu_only_mode` for runtime controls.

Confirm the launch
------------------

The default layout places Plate Manager on the left and Pipeline Editor on
the right; a saved layout can differ. Use Plate Manager to add or select a
plate. Startup can also restore a captured restart session. If the application
does not open, run ``openhcs --log-level DEBUG`` from a terminal and use
:doc:`../guide_for_biologists/troubleshooting_FAQ` to locate the log.

Optional end-to-end analysis demo
---------------------------------

The following command generates data and runs an analysis; it is not a passive
startup or health check. It needs the MCP and viewer capabilities installed
above, plus a graphical session for Napari:

.. code-block:: bash

   openhcs-mcp-demo --json

The command generates a small local plate, executes the packaged neurite
preset, and requires MCP to observe nonzero payloads in its live Napari window.
It then closes its owned viewer and execution runtime. Generated inputs,
pipeline source, and analysis output remain in the session directory reported
in the JSON result. This exercises the installed integration path; it does not
validate the scientific accuracy of the neurite measurements.

Update an installation
----------------------

Re-running a desktop installer updates its isolated OpenHCS environment. For a
manual environment, upgrade the capability set you use:

.. code-block:: bash

   python -m pip install --upgrade "openhcs[gui,viz,bioformats,mcp,cellprofiler-compat]"

Choose your next task
---------------------

- Learn the desktop workflow: :doc:`../guide_for_biologists/intro_stitching`
- Check whether your microscopy data fits: :doc:`../guide_for_biologists/domain_expert_onboarding`
- Import or write pipelines: :doc:`../user_guide/index`
- Configure a local agent client: :doc:`../user_guide/mcp_clients`
- Look up the Python boundary: :doc:`../api/index`
- Understand pipelines and dimensions: :doc:`../concepts/index`

<!-- mcp-name: io.github.OpenHCSDev/openhcs -->

<div align="center">

<img src="openhcs/resources/assets/openhcs-icon-square.svg" width="132" alt="OpenHCS array-processing logo">

<h1>OpenHCS</h1>

**Turn high-content microscopy images into reproducible measurements**\
**One reviewable workflow across the GUI, Python, CellProfiler, and local agents**

[![PyPI version](https://img.shields.io/pypi/v/openhcs.svg)](https://pypi.org/project/openhcs/)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
[![Python 3.11-3.14](https://img.shields.io/badge/python-3.11--3.14-blue.svg)](https://www.python.org/downloads/)
[![GPU Accelerated](https://img.shields.io/badge/GPU-Accelerated-green.svg)](https://github.com/OpenHCSDev/OpenHCS)
[![Documentation](https://readthedocs.org/projects/openhcs/badge/?version=latest)](https://openhcs.readthedocs.io)

</div>

OpenHCS is designed for imaging scientists and research software teams running
high-content studies where many wells, sites, channels, Z planes, or time points
must be analysed consistently. Source selection, processing steps, and result
definitions stay together in one validated pipeline instead of being split
across interface-only state, scripts, and automation.

It is a good fit when a workflow must remain reviewable across visual editing,
code, and automation. The same pipeline can be edited in the desktop GUI or as
Python, imported from supported CellProfiler `.cppipe` files, and built or
reviewed through the local MCP surface.

### Install

[**Windows installer**](https://github.com/OpenHCSDev/OpenHCS/releases/latest/download/OpenHCS-Windows-Installer.exe) ·
[**macOS installer**](https://github.com/OpenHCSDev/OpenHCS/releases/latest/download/OpenHCS-macOS-Installer.dmg) ·
[**Installation options**](https://openhcsdev.github.io/openhcs/#install)

The graphical installers set up an isolated CPU-safe desktop environment with
the OpenHCS GUI, CellProfiler compatibility, local MCP server, Napari,
Fiji/ImageJ, and Bio-Formats. GPU libraries remain optional.

---

## See OpenHCS in use

[![OpenHCS desktop application with several assay plates](website/assets/gallery/multi-plate-overview.webp)](https://openhcsdev.github.io/openhcs/#gallery)

[Browse the UI and viewer gallery](https://openhcsdev.github.io/openhcs/#gallery) ·
[Watch an agent build, debug, run, and inspect a workflow](https://openhcsdev.github.io/openhcs/#mcp)

---

OpenHCS composes ArrayPipe's **compile-then-execute** kernel with microscopy
sources, callables, CellProfiler translation, and desktop workflows. Compilation
checks declared source, artifact, memory, and worker requirements across the
selected execution axes *before* processing starts. Design
pipelines in the GUI, export to Python, edit as code, and re-import — switching
between visual and programmatic workflows. The local MCP exposes that same
workflow model to supported agents. UI-owned agent edits stay visible in the
desktop; headless workflows use the same declarations without creating Plate
Manager rows. Both routes expose reviewable Python.

```mermaid
graph LR
    subgraph Sources
        IX[ImageXpress]
        OP[Opera Phenix]
        BF[Bio-Formats]
        OM[OMERO]
    end

    subgraph OpenHCS Platform
        PD["Pipeline Designer<br/>(GUI ⇄ Code ⇄ Agent)"]
        CO["Typed Compiler<br/>(resolve + validate)"]
        EX["Bounded Worker Executor<br/>(well scheduling · multi-GPU)"]
        FN["Registry-Discovered Functions<br/>scikit-image · CuPy · pyclesperanto<br/>PyTorch · JAX · TF · CuCIM · custom"]
        PS["PolyStore<br/>(Memory ↔ Disk ↔ Zarr ↔ Stream)"]
    end

    subgraph Viewers
        NA[Napari]
        FJ[Fiji/ImageJ]
    end

    IX --> PD
    OP --> PD
    BF --> PD
    OM --> PD
    PD --> CO --> EX
    EX --> FN --> PS
    PS --> NA
    PS --> FJ
```

---

## ⚡ Key Capabilities

<table>
<tr>
<td width="50%" valign="top">

### 🛡️ Compile-Time Validation
Configuration is resolved into a pipeline definition and compilation session. Typed plans check declared sources, artifacts, materialization, memory contracts, and worker requirements before execution begins, so incompatible declarations fail before processing.

</td>
<td width="50%" valign="top">

### 🔄 Bidirectional GUI ↔ Code
Design pipelines visually, export executable Python, edit in your IDE, and apply it back to the GUI. Registered Code documents expose function patterns, individual steps, pipeline configs, and dataset-manager workflows through their typed owners.

</td>
</tr>
<tr>
<td width="50%" valign="top">

### 🧠 Agent-Assisted Workflows
Give a supported MCP client a microscopy folder or plate and an analysis goal. It can inspect the connected execution server's functions, build and validate a typed pipeline, run it, inspect results in OpenHCS or a viewer, and revise the generated Python.

</td>
<td width="50%" valign="top">

### ⚡ Multiprocessing & GPU Acceleration
Bounded worker lanes support process-pool and fork-inherited subprocess
execution, with deterministic well assignment and sequential processing inside
each lane. Compiled callable contracts select framework-local GPU devices
independently; single-worker and debugging configurations can use inline or
threaded execution.

</td>
</tr>
<tr>
<td width="50%" valign="top">

### 🔌 Custom Python Functions
Register image-processing functions with `@numpy`, `@cupy`, `@pyclesperanto`, `@torch`, or another memory-type decorator and the appropriate callable contract. Custom functions receive contract validation, UI integration, multiprocessing-safe import identity, and the same server-owned catalog projection as built-in functions. Persisted functions live in the platform-specific OpenHCS user-data directory.

</td>
<td width="50%" valign="top">

### 📊 Results Materialization
Callable and module artifact contracts declare semantic outputs independently of Python argument names. The artifact graph and materialization plans route images, measurements, object labels, relationships, tables, and files to their configured stores and exporters.

</td>
</tr>
<tr>
<td width="50%" valign="top">

### 🔬 Process-Isolated Napari & Fiji
Stream images to **Napari** and **Fiji/ImageJ** in real time during pipeline execution. ArrayPipe owns the shared streaming contracts; OpenHCS supplies the Napari/Fiji declarations and display adapters. PolyStore builds generic storage and streaming payloads; ZMQRuntime supplies process-isolated transport, readiness, acknowledgments, and lifecycle.

</td>
<td width="50%" valign="top">

### 🪟 Live Cross-Window Updates
Edit a value in `GlobalPipelineConfig` — watch it propagate in real-time to `PipelineConfig` and `FunctionStep` windows. Dual-axis resolution (context hierarchy × class MRO) with scope isolation per orchestrator.

</td>
</tr>
<tr>
<td width="50%" valign="top">

### 🧬 CellProfiler Pipeline Import
Open `.cppipe` files in the desktop application or lower them from Python into ordinary `PipelineConfig` and `FunctionStep` declarations. Named images, objects, measurements, relationships, and exports use the same typed compiler and runtime as native OpenHCS pipelines. The source-backed Official30 corpus defines controlled comparisons for 30 pipelines from CellProfiler examples, tutorials, and benchmark supplements under explicit equivalence policies. A particular run's observations establish its outcome.

</td>
<td width="50%" valign="top">

### 🤖 MCP Agent Automation
Use the local stdio MCP server with ChatGPT desktop, Codex, Claude Desktop, and other supported clients, or deploy the separately secured HTTP surface. The graphical installers offer registration for detected local clients and report its outcome separately from application installation. Capability profiles, schemas, knowledge, UI attachment, authoring, execution, runtime inspection, viewer review, and governed custom-function registration are projected from typed authorities rather than duplicated tool lists.

</td>
</tr>
</table>

---

## 🧩 The OpenHCS Ecosystem

OpenHCS combines **ArrayPipe's shared pipeline and application kernel** with separately published supporting libraries:

```mermaid
graph TD
    OH["OpenHCS<br/>(microscopy declarations + adapters)"]
    OH --> AP["ArrayPipe<br/>(pipeline + application kernel)"]

    AP --> OS["ObjectState<br/>(config)"]
    AP --> AB["ArrayBridge<br/>(arrays)"]
    AP --> PS["PolyStore<br/>(I/O + streaming)"]
    AP --> ZR["ZMQRuntime<br/>(exec)"]
    AP --> QR["PyQT-reactive<br/>(Qt forms)"]
    AP --> FB["formbridge<br/>(form model + UI bridge)"]
    QR --> FB

    OS --> PI["python-introspect<br/>(signatures)"]
    AP --> MR["metaclass-registry<br/>(plugins)"]
    AP --> PC["pycodify<br/>(serialization)"]
```

| Library | Role in OpenHCS | What It Does |
|:--------|:----------------|:-------------|
| [**ArrayPipe**](https://github.com/OpenHCSDev/arraypipe) | Pipeline and application kernel | Generic declarations, source planning, compilation, execution, sessions, MCP binding, and shared Qt workflows |
| [**ObjectState**](https://github.com/OpenHCSDev/ObjectState) | Configuration framework | Lazy dataclasses with dual-axis inheritance (context hierarchy × class MRO) and `contextvars`-based resolution |
| [**ArrayBridge**](https://github.com/OpenHCSDev/ArrayBridge) | Memory type conversion | Unified API across NumPy, CuPy, PyTorch, JAX, TensorFlow, pyclesperanto with DLPack zero-copy transfers |
| [**PolyStore**](https://github.com/OpenHCSDev/PolyStore) | Unified I/O & stream payloads | Generic storage and streaming payload primitives, backend lifecycle, virtual workspaces, atomic writes, format detection, and ROI extraction |
| [**ZMQRuntime**](https://github.com/OpenHCSDev/ZMQRuntime) | Process & transport runtime | Generic request, status, progress, cancellation, process-lifecycle, and viewer-control transport protocols |
| [**PyQT-reactive**](https://github.com/OpenHCSDev/PyQT-reactive) | UI form generation | React-style reactive forms from dataclasses with cross-window sync and flash animations |
| [**formbridge**](https://github.com/OpenHCSDev/formbridge) | Toolkit-neutral forms and UI bridge | The toolkit-neutral form model, help and code documents, and running-UI bridge contracts, client and server; Qt support is an optional extra |
| [**pycodify**](https://github.com/OpenHCSDev/pycodify) | Code ↔ object conversion | Python source as serialization format — type-preserving, diffable, editable, with collision handling |
| [**python-introspect**](https://github.com/OpenHCSDev/python-introspect) | Signature analysis | Pure-Python function/dataclass introspection for automatic UI generation and contract analysis |
| [**metaclass-registry**](https://github.com/OpenHCSDev/metaclass-registry) | Plugin discovery | Zero-boilerplate registry system powering microscope handler and storage backend auto-discovery |

---

## 🔬 Microscope & Function Support

<table>
<tr>
<td width="40%" valign="top">

**Image Sources**

| Source | Support |
|:-------|:--------|
| ImageXpress | Native plate and metadata handling |
| Opera Phenix | Native plate and metadata handling |
| Bio-Formats | Folders of supported images and microscopy containers |
| OMERO | Remote image and metadata access |
| OpenHCS format | Native generated and materialized plates |

Source handlers are auto-detected and extensible through `metaclass-registry`.

</td>
<td width="60%" valign="top">

**Functions — Automatic Discovery**

| Library or route | Execution memory |
|:-----------------|:-----------------|
| scikit-image and OpenHCS native | NumPy / CPU |
| pyclesperanto | OpenCL GPU |
| CuPy and cuCIM | CUDA GPU |
| PyTorch, JAX, and TensorFlow functions | Declared CPU/GPU arrays |
| User custom functions | Declared by their memory-type decorator |

For local workflows, the configured execution server owns the available
catalog, including its GPU and custom functions. The hosted HTTP surface uses
its own in-process catalog. Neither requires a manually maintained function
list. `ArrayBridge` provides compatible memory conversion, including zero-copy
paths where supported.

</td>
</tr>
</table>

**Processing domains**: image preprocessing · segmentation · cell counting · stitching (MIST + Ashlar GPU) · neurite tracing · morphology · measurements

Dimensionality is function-defined rather than a global mode: true volumetric
segmentation and measurement routes coexist with plane-local functions, whose
labels are not silently stitched across Z. See the
[dimensionality and measurement capability reference](https://openhcs.readthedocs.io/en/latest/reference/dimensionality_and_measurements.html).

---

## 🚀 Quick Start

For most desktop users, download the
[Windows installer](https://github.com/OpenHCSDev/OpenHCS/releases/latest/download/OpenHCS-Windows-Installer.exe)
or [macOS installer](https://github.com/OpenHCSDev/OpenHCS/releases/latest/download/OpenHCS-macOS-Installer.dmg).
Neither download requires ZIP extraction or an existing Python installation.
When upgrading OpenHCS 0.7.23 or earlier, follow the
[one-time installer migration](https://openhcs.readthedocs.io/en/latest/getting_started/getting_started.html#desktop-installers).

If macOS blocks the official bootstrap because it is unsigned and not notarised,
try to open **OpenHCS Installer.app**, then go to **System Settings > Privacy &
Security**, scroll to **Security**, click **Open Anyway**, authenticate, and
confirm **Open**. Only override Gatekeeper for the disk image downloaded from
the official OpenHCS GitHub release. [Apple documents the current recovery
steps here.](https://support.apple.com/guide/mac-help/open-an-app-by-overriding-security-settings-mh40617/mac)

For a manual installation, create a virtual environment and install the same
CPU-safe desktop surface as the graphical installers:

```bash
# Complete CPU-safe desktop environment
python -m pip install "openhcs[gui,viz,bioformats,mcp,cellprofiler-compat]"

# Launch the application
openhcs

# Launch the local MCP server over stdio
openhcs-mcp
```

Smaller environments can select only the required features:

```bash
# Basic installation with GUI
python -m pip install "openhcs[gui]"

# Add Napari viewer
python -m pip install "openhcs[gui,napari]"

# Add Fiji/ImageJ viewer
python -m pip install "openhcs[gui,fiji]"

# Add both viewers
python -m pip install "openhcs[gui,viz]"

# Add GPU acceleration on a compatible CUDA 12 system
python -m pip install "openhcs[gui,gpu]"

# Full installation (GUI + viewers + GPU)
python -m pip install "openhcs[gui,viz,gpu]"

# Add the local MCP server for agent clients
python -m pip install "openhcs[gui,mcp,viz]"
```

```python
# Or lower a CellProfiler pipeline into public declarations
import openhcs  # Select the microscopy application before loading kernel configuration.
from pathlib import Path

from objectstate import set_global_config
from arraypipe.config.pipeline_config import GlobalPipelineConfig
from arraypipe.orchestrator.orchestrator import PipelineOrchestrator
from openhcs.interop.cellprofiler.pipeline_import import import_cellprofiler_pipeline

plate_path = Path("/data/plate").resolve()
set_global_config(GlobalPipelineConfig, GlobalPipelineConfig())
steps, pipeline_config = import_cellprofiler_pipeline(
    "analysis.cppipe",
    source_root=plate_path,
)

orchestrator = PipelineOrchestrator(
    plate_path,
    pipeline_config=pipeline_config,
).initialize()
execution_bundle = orchestrator.compile_pipelines(steps)
```

The GUI and execution services consume the same `list[FunctionStep]`,
`PipelineConfig`, and typed execution bundle. See the
[API orientation](https://openhcs.readthedocs.io/en/latest/api/) for the explicit
low-level execution call and progress lifecycle.

Maintainers running CellProfiler/OpenHCS comparisons can use the packaged
`openhcs-benchmark` command. `openhcs-benchmark list-cases --manifest PATH`
checks declared case sources without acquiring data or starting a run; the
expert `openhcs_list_benchmark_cases` MCP tool exposes the same selection.
Each comparison run records a typed receipt with
its lifecycle state, exact rerun command, declared work, and structured result
artifacts. Use a new or empty output directory; an occupied one is rejected
before the run loads its manifest. On the expert `full` MCP surface,
`openhcs_inspect_benchmark_run`
can inspect an existing result directory allowed by the local read-path policy.
`openhcs-benchmark inspect-run --output-dir PATH` reads the same typed inspection;
both routes page structured artifacts through `artifact_limit` and
`artifact_offset` instead of returning an unbounded inventory.
`openhcs_report_benchmark_run` and `openhcs-benchmark inspect-run --output-dir
PATH --report` render bounded case outcomes from the typed receipt and
observations. These MCP routes are read-only: they do not launch, resume, cancel, or rerun a
benchmark, and a recorded receipt is provenance rather than a scientific parity
claim.
For a single ordinary measured pipeline, `openhcs-benchmark inspect-measured --output-dir PATH`
and the expert MCP inspection/report tools read the same
validated-run receipt and check retained source, observation, and summary
digests. Archived receipts without the latter two digests remain readable but
cannot verify those files. These routes do not create a
second pipeline runner or job-status system.
`openhcs-benchmark run-measured --plate PLATE --pipeline-source-file PIPELINE.py
--output-dir EVIDENCE --run-id ID --wait-timeout-ms 120000` submits that
pipeline through ordinary headless job control, then calls the same receipt
finalizer as MCP. Use `--execution-plate PREPARED_PLATE` when the input workspace
has been prepared separately; the evidence directory must be empty.
Use `--observation-scope outcomes` to retain per-axis success and provenance
without embedding runtime arrays in the export. Worker records required by
compiled dataset-scoped execution can still return to the parent; this scope
does not compare output values.
After an ordinary headless job completes, the expert
`openhcs_finalize_measured_pipeline_run` tool can validate its runtime
observation and retain that receipt from the exact submitted pipeline and
server completion record. It does not submit another job.

<details>
<summary><b>📦 All installation options</b></summary>

```bash
python -m pip install "openhcs"              # Headless engine
python -m pip install "openhcs[gui]"         # Desktop GUI
python -m pip install "openhcs[gui,napari]"  # GUI + Napari viewer
python -m pip install "openhcs[gui,viz]"     # GUI + Napari + Fiji
python -m pip install "openhcs[gui,viz,gpu]" # Full installation
python -m pip install "openhcs[gpu]"         # Headless + GPU
python -m pip install "openhcs[omero]"       # OMERO integration
python -m pip install -e ".[all,dev]"         # Development (all features)
```

The `gpu` extra requires a compatible CUDA 12 environment on a supported
NVIDIA platform. For a CPU-only
desktop installation, install `openhcs[gui]` without the `gpu` extra.

</details>

<details>
<summary><b>🗄️ OMERO integration</b></summary>

OMERO requires `zeroc-ice`, whose compatible wheels are not published through
the normal project metadata. Install the helper requirements before the extra:

```bash
python scripts/install_omero_deps.py
pip install 'openhcs[omero]'
```

Equivalent requirements-file installation:
```bash
pip install -r requirements-omero.txt
pip install 'openhcs[omero]'
```

Supported on Python 3.11 and 3.12. See [Glencoe Software](https://www.glencoesoftware.com/blog/2023/12/08/ice-binaries-for-omero.html) for manual installation.

</details>

---

## 📖 Documentation

| | |
|:---|:---|
| 📘 **[Read the Docs](https://openhcs.readthedocs.io/)** | Full API docs, tutorials, guides |
| 🏗️ **[Architecture](https://openhcs.readthedocs.io/en/latest/architecture/)** | Typed compiler · sources · artifacts · runtime values · package boundaries |
| 🎓 **[Getting Started](https://openhcs.readthedocs.io/en/latest/getting_started/getting_started.html)** | Installation · First pipeline |

---

## ⚙️ Architecture Highlights

<details>
<summary><b>Resolved, typed pipeline compilation</b> — catch errors before execution starts</summary>

```
PipelineConfig + list[FunctionStep]
        ↓ resolve once
ResolvedPipelineDefinition + CompilationSession
        ↓ derive and validate
typed CompiledStepPlan objects
        ↓ package
CompiledExecutionBundle
        ↓ execute
runtime values + materialized artifacts
```

The authoring surface remains an ordered linear step list. ObjectState
inheritance keeps defaulted configuration sparse, while compilation derives and
exposes the exact source and artifact dependencies required for execution; the
derived dependency graph is not a second workflow the user must author.

Pipelines are compiled for every selected execution axis before processing begins. Runtime workers consume the compiled bundle rather than reinterpreting mutable declaration objects. [Read more →](https://openhcs.readthedocs.io/en/latest/architecture/pipeline_compilation_system.html)

</details>

<details>
<summary><b>Dual-Axis Configuration</b> — context hierarchy × class MRO</summary>

Resolution walks two axes simultaneously: the **context stack** (Global → Pipeline → Step) and the **class MRO** (inheritance chain). Built on `contextvars` for thread-safe, scope-isolated resolution. Preserves `None` vs concrete value distinction for proper field-level inheritance. Powered by `ObjectState`. [Read more →](https://openhcs.readthedocs.io/en/latest/architecture/configuration_framework.html)

</details>

<details>
<summary><b>Bidirectional GUI ↔ Code</b> — typed documents for registered editor scopes</summary>

Editors with a registered Code document expose their typed declarations as Python:

```
Function patterns · Individual steps · Pipeline configs · Full orchestrator scripts
              ↕  generate / evaluate / apply  ↕
```

Generated documents import declarations from their owning packages. Loading them evaluates trusted Python before validating the resulting declarations; it is not a sandbox or a side-effect-free preview. ObjectState revision and snapshot checks protect the planned UI handoff. Edit source you trust, then apply it through the editor's Code action. Powered by ArrayPipe, `pycodify`, and `python-introspect`. [Read more →](https://openhcs.readthedocs.io/en/latest/architecture/code_ui_interconversion.html)

</details>

<details>
<summary><b>Cross-Window Live Updates</b> — ObjectState notifications + scoped refreshes</summary>

Root forms subscribe to their ObjectState's resolved-value and state-change notifications. Changed field paths are coalesced into widget and placeholder refreshes; forms release those subscriptions when disposed. ObjectState supplies Global → Pipeline → Step inheritance with per-orchestrator scope isolation, while `PyQT-reactive` updates the views. [Read more →](https://openhcs.readthedocs.io/en/latest/architecture/parameter_form_lifecycle.html)

</details>

<details>
<summary><b>More patterns</b> — storage, viewer integration, function discovery, memory types</summary>

- **Storage and viewer streaming**: PolyStore owns generic storage and streaming payload primitives; ZMQRuntime owns process, transport, readiness, acknowledgment, and lifecycle protocols; ArrayPipe owns shared streaming contracts, while OpenHCS supplies Napari/Fiji declarations, display adapters, and application policy.
- **Automatic Function Discovery**: registry-discovered functions with contract analysis and type-safe integration via `python-introspect` + `metaclass-registry`
- **Memory Type Management**: Compile-time validation of array type compatibility and ArrayBridge conversion, with zero-copy paths where supported
- **Custom Function Registration**: Image-processing functions use memory decorators and callable contracts for integration with UI forms and the function registry
- **Type-Driven UI**: Form generation follows declared Python annotations and callable signatures

[Full architecture docs →](https://openhcs.readthedocs.io/en/latest/architecture/)

</details>

---

## 🤝 Contributing

```bash
git clone --recurse-submodules https://github.com/OpenHCSDev/OpenHCS.git
cd OpenHCS
# Install local owner packages using docs/source/development/repository_setup.rst,
# then install OpenHCS itself:
python -m pip install -e ".[dev,gui]"
OPENHCS_CPU_ONLY=1 python -m pytest tests/unit
```

**Contribution areas**: microscope formats · processing functions · GPU backends · documentation

---

## 📄 License

MIT — see [LICENSE](LICENSE).

## 🙏 Acknowledgments

OpenHCS evolved from [EZStitcher](https://github.com/OpenHCSDev/ezstitcher) and builds on [Ashlar](https://github.com/labsyspharm/ashlar) (stitching), [MIST](https://github.com/usnistgov/MIST) (phase correlation), [pyclesperanto](https://github.com/clEsperanto/pyclesperanto_prototype) (GPU image processing), and [scikit-image](https://scikit-image.org/) (image analysis).

OpenHCS's CellProfiler interoperability and parity validation build on the CellProfiler project's open-source software, documentation, and public example, tutorial, and benchmark materials. We thank the CellProfiler authors and contributors and the authors of the biological datasets they distribute. Please cite CellProfiler following its [official citation guidance](https://cellprofiler.org/citations), including [Stirling et al., *CellProfiler 4: improvements in speed, utility and usability* (2021)](https://doi.org/10.1186/s12859-021-04344-9).

Third-party project names and logos identify supported integrations, compatible
clients, or software used by OpenHCS. They remain the property of their
respective projects or owners; their appearance does not imply affiliation or
endorsement.

"""Nominal CLI command family for CellProfiler/OpenHCS benchmarks."""

from __future__ import annotations

import argparse
import json
import math
import os
import signal
import sys
from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import replace
from datetime import datetime
from pathlib import Path
from typing import ClassVar

from arraypipe.dataset_sources.source_matchers import PathIsImage
from metaclass_registry import AutoRegisterMeta

from benchmark.contracts.run_artifacts import ComparisonRunArtifact
from benchmark.datasets.cache import (
    CELLPROFILER_EXAMPLES_ROOT_ENV,
    BenchmarkPathRootKind,
    resolve_benchmark_path_root,
)
from benchmark.datasets.cppipe_case_catalog import official_cp3_case_category
from benchmark.runtime_env import configure_headless_cpu_benchmark_runtime


class BenchmarkCliCommand(ABC, metaclass=AutoRegisterMeta):
    """Registered benchmark CLI subcommand."""

    __registry_key__ = "command_name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type["BenchmarkCliCommand"]]] = {}

    command_name: ClassVar[str | None] = None
    help_text: ClassVar[str]
    sort_order: ClassVar[int]

    @classmethod
    def registered_commands(cls) -> tuple["BenchmarkCliCommand", ...]:
        return tuple(
            command_type()
            for command_type in sorted(
                cls.__registry__.values(),
                key=lambda registered_type: registered_type.sort_order,
            )
        )

    @abstractmethod
    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        """Register and return the command-specific argparse schema."""

    @abstractmethod
    def run(self, args: argparse.Namespace) -> int:
        """Execute the parsed command."""

    def _parser(
        self, subparsers: argparse._SubParsersAction
    ) -> argparse.ArgumentParser:
        if self.command_name is None:
            raise ValueError(f"{type(self).__name__} must declare command_name.")
        parser = subparsers.add_parser(self.command_name, help=self.help_text)
        parser.add_argument(
            "--log-level",
            default=os.environ.get("OPENHCS_BENCHMARK_LOG_LEVEL", "WARNING"),
            help="Python logging level for benchmark harness and OpenHCS runtime logs.",
        )
        parser.set_defaults(cli_command=self)
        return parser


class InspectBenchmarkRunCommand(BenchmarkCliCommand):
    """Inspect one existing comparison run through the shared typed contract."""

    command_name = "inspect-run"
    help_text = "Inspect an existing comparison run without executing it."
    sort_order = 3

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        from benchmark.contracts.control import BenchmarkRunInspectionRequest

        parser = self._parser(subparsers)
        parser.add_argument("--output-dir", type=Path, required=True)
        parser.add_argument(
            "--artifact-offset",
            type=int,
            default=BenchmarkRunInspectionRequest.DEFAULT_ARTIFACT_OFFSET,
        )
        parser.add_argument(
            "--artifact-limit",
            type=int,
            default=BenchmarkRunInspectionRequest.DEFAULT_ARTIFACT_LIMIT,
        )
        parser.add_argument(
            "--report",
            action="store_true",
            help="Render the same typed comparison inspection as Markdown.",
        )
        return parser

    def run(self, args: argparse.Namespace) -> int:
        from benchmark.contracts.control import BenchmarkRunInspectionRequest
        from benchmark.control import inspect_benchmark_run, report_benchmark_run
        from python_introspect import to_jsonable

        inspection = inspect_benchmark_run(
            BenchmarkRunInspectionRequest(
                output_dir=str(args.output_dir),
                artifact_offset=args.artifact_offset,
                artifact_limit=args.artifact_limit,
            )
        )
        if args.report:
            print(report_benchmark_run(inspection).markdown, end="")
        else:
            print(json.dumps(to_jsonable(inspection), indent=2, sort_keys=True))
        return 0


class InspectMeasuredPipelineCommand(BenchmarkCliCommand):
    """Inspect or report one ordinary measured pipeline's retained evidence."""

    command_name = "inspect-measured"
    help_text = "Inspect a completed ordinary-pipeline measurement."
    sort_order = 5

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument("--output-dir", type=Path, required=True)
        parser.add_argument(
            "--report",
            action="store_true",
            help="Render the same typed inspection as a concise Markdown report.",
        )
        return parser

    def run(self, args: argparse.Namespace) -> int:
        from benchmark.control import (
            inspect_measured_pipeline_run,
            report_measured_pipeline_run,
        )
        from python_introspect import to_jsonable

        inspection = inspect_measured_pipeline_run(args.output_dir)
        if args.report:
            print(report_measured_pipeline_run(inspection).markdown, end="")
        else:
            print(json.dumps(to_jsonable(inspection), indent=2, sort_keys=True))
        return 0


class RunMeasuredPipelineCommand(BenchmarkCliCommand):
    """Measure one source-backed pipeline through the OpenHCS session."""

    command_name = "run-measured"
    help_text = "Run an ordinary Python pipeline and retain measured evidence."
    sort_order = 6

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        from arraypipe.runtime.observation_export_scope import (
            ExportRuntimeValues,
            ZMQRuntimeObservationExportScope,
        )

        parser.add_argument("--plate", type=Path, required=True)
        parser.add_argument(
            "--execution-plate",
            type=Path,
            help="A separately prepared execution plate; the run initializes it.",
        )
        parser.add_argument(
            "--workspace-root",
            type=Path,
            help=(
                "Where the run's execution workspace is made when no "
                "--execution-plate is given (default: OUTPUT_DIR/workspace). "
                "The source --plate is never written."
            ),
        )
        parser.add_argument("--pipeline-source-file", type=Path, required=True)
        parser.add_argument("--output-dir", type=Path, required=True)
        parser.add_argument("--run-id", required=True)
        parser.add_argument("--pipeline-name")
        parser.add_argument(
            "--observation-scope",
            choices=tuple(ZMQRuntimeObservationExportScope.__registry__),
            default=ExportRuntimeValues.name,
            help="Retain full runtime values or outcome-only execution evidence.",
        )
        parser.add_argument("--host", default="localhost")
        parser.add_argument("--port", type=int)
        parser.add_argument(
            "--persistent",
            action=argparse.BooleanOptionalAction,
            default=True,
            help="Reuse an existing execution endpoint or close an ephemeral one.",
        )
        parser.add_argument(
            "--submit-timeout-ms",
            type=int,
            help="Bound on the execution submission (transport default when unset).",
        )
        parser.add_argument(
            "--wait-timeout-ms",
            type=int,
            required=True,
            help="Bound on the run after submission; the session then stops it.",
        )
        return parser

    def run(self, args: argparse.Namespace) -> int:
        from benchmark.contracts.control import MeasuredPipelineRunFinalizationRequest
        from benchmark.contracts.run_artifacts import MeasuredPipelineRunArtifact
        from benchmark.control_service import BenchmarkControlService
        from benchmark.session_measured_run import (
            MeasuredRunEnded,
            SessionMeasuredRun,
        )
        from arraypipe.agent.dto.session import (
            DatasetRunRequest,
            RuntimeObservationExportScopeName,
        )
        from arraypipe.agent.path_policy import AgentPathPolicy, AgentPathRootSet
        from arraypipe.agent.context import AgentPathDatasetAccess
        from arraypipe.session.session_policies import CallerThread
        from arraypipe.session.session import Session
        from arraypipe.config.pipeline_config import GlobalPipelineConfig
        from arraypipe.execution.input_workspace import (
            derived_workspace_root,
            mirror_input_workspace,
        )
        from openhcs.application.zmq_config import OpenHCSZMQConfig
        from python_introspect import to_jsonable

        output_dir = args.output_dir.expanduser().resolve()
        workspace_parent = (
            output_dir / "workspace"
            if args.workspace_root is None
            else args.workspace_root.expanduser().resolve()
        )
        from arraypipe.array_pipeline.path_planner import PathPlannerPathAuthority

        global_config = GlobalPipelineConfig()
        # The source plate is readable only: a measured run never writes it.
        prepared = (
            ()
            if args.execution_plate is None
            else (
                args.execution_plate,
                PathPlannerPathAuthority.build_output_dataset_root(
                    args.execution_plate.expanduser().resolve(),
                    global_config.path_planning_config,
                ),
            )
        )
        policy = AgentPathPolicy(
            readable_roots=AgentPathRootSet.from_paths((
                args.plate,
                *prepared,
                args.pipeline_source_file,
                output_dir,
                workspace_parent,
            )),
            writable_roots=AgentPathRootSet.from_paths((*prepared, output_dir, workspace_parent)),
        )
        plate = policy.assert_readable(args.plate)
        execution_plate = (
            None
            if args.execution_plate is None
            else policy.assert_readable(args.execution_plate)
        )
        source_file = policy.assert_readable(args.pipeline_source_file)
        if output_dir.exists() and any(output_dir.iterdir()):
            raise FileExistsError(
                f"Measured evidence directory must be empty: {output_dir}"
            )
        policy.assert_writable(output_dir)
        run_request = DatasetRunRequest(
            scope_ids=(),
            runtime_observation_export_path=str(
                MeasuredPipelineRunArtifact.RUNTIME_OBSERVATION.path_in(output_dir)
            ),
            runtime_observation_export_scope=RuntimeObservationExportScopeName(
                args.observation_scope
            ),
            submit_timeout_ms=args.submit_timeout_ms,
            wait_timeout_ms=args.wait_timeout_ms,
        )
        output_dir.mkdir(parents=True, exist_ok=True)
        if execution_plate is None:
            execution_plate = mirror_input_workspace(
                plate, derived_workspace_root(plate, workspace_parent)
            )
            print(f"Execution workspace: {execution_plate}", file=sys.stderr)

        transport = OpenHCSZMQConfig(
            client_host=args.host,
            persistent=args.persistent,
            **({} if args.port is None else {"default_port": args.port}),
        )
        session = Session(
            transport_config=transport,
            global_config=global_config,
            main_thread=CallerThread(),
            dataset_access=AgentPathDatasetAccess(policy),
            workspace_root=workspace_parent,
        )
        measured = SessionMeasuredRun(session)
        try:
            scope_id = measured.add(plate, execution_plate)
            measured.set_pipeline_source(source_file.read_text(encoding="utf-8"))
            measured.initialize()
            measured.compile()
            print(f"Ordinary pipeline run started: {scope_id}", file=sys.stderr)
            try:
                row = measured.run(replace(run_request, scope_ids=(scope_id,)))
            except KeyboardInterrupt:
                print(
                    json.dumps(to_jsonable(measured.row()), sort_keys=True),
                    file=sys.stderr,
                )
                return 130
            except MeasuredRunEnded as ended:
                print(json.dumps(to_jsonable(ended.row), sort_keys=True), file=sys.stderr)
                raise RuntimeError(
                    f"Ordinary pipeline run did not complete: {ended}"
                ) from ended
            receipt = BenchmarkControlService(policy, session).finalize_measured_run(
                MeasuredPipelineRunFinalizationRequest(
                    execution_id=row.finished_execution_id,
                    run_id=args.run_id,
                    pipeline_name=args.pipeline_name or source_file.stem,
                )
            )
        finally:
            if session.execution_state.busy:
                measured.stop()
            session.close()
        print(json.dumps(to_jsonable(receipt), indent=2, sort_keys=True))
        return 0


class ListBenchmarkCasesCommand(BenchmarkCliCommand):
    """Inspect a manifest's declared work without acquiring or executing it."""

    command_name = "list-cases"
    help_text = "List and check the selected cases in a comparison manifest."
    sort_order = 4

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument("--manifest", type=Path, required=True)
        parser.add_argument("--case", action="append", dest="case_names")
        return parser

    def run(self, args: argparse.Namespace) -> int:
        from benchmark.control import discover_benchmark_cases
        from python_introspect import to_jsonable

        result = discover_benchmark_cases(
            args.manifest,
            requested_names=tuple(args.case_names or ()),
        )
        print(json.dumps(to_jsonable(result), indent=2, sort_keys=True))
        return 0


class RunWellThroughputCommand(BenchmarkCliCommand):
    """Run a declared sweep through the ordinary measured-pipeline wrapper."""

    command_name = "run-well-throughput"
    help_text = "Run a CellProfiler-imported well-throughput sweep with receipts."
    sort_order = 7

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        from benchmark.well_throughput_scaling import WellThroughputPreset
        from arraypipe.config.pipeline_config import MultiprocessingStartMethod

        parser = self._parser(subparsers)
        parser.add_argument("--manifest", type=Path, required=True)
        parser.add_argument("--output-dir", type=Path, required=True)
        parser.add_argument("--case", action="append", dest="case_names")
        parser.add_argument(
            "--preset",
            action="append",
            choices=tuple(preset.value for preset in WellThroughputPreset),
        )
        parser.add_argument("--well-count", type=int, action="append")
        parser.add_argument("--worker-count", type=int, action="append")
        parser.add_argument(
            "--start-method",
            choices=tuple(method.value for method in MultiprocessingStartMethod),
            help="Override the manifest's declared worker start method.",
        )
        parser.add_argument("--max-memory-mb", type=float)
        parser.add_argument("--execution-port", type=int)
        parser.add_argument(
            "--reuse-execution-server",
            action=argparse.BooleanOptionalAction,
            default=True,
            help=(
                "Keep one ready client-owned server across observations (default). "
                "Pipeline total_seconds includes outcome delivery and excludes "
                "server startup/shutdown, benchmark diagnostics, and RSS "
                "observer setup/teardown. "
                "Use --no-reuse-execution-server for cold-server diagnostics."
            ),
        )
        parser.add_argument(
            "--native-summary-csv",
            type=Path,
            help=(
                "Fresh comparison summary.csv used to populate native "
                "CellProfiler baselines and projected speedups."
            ),
        )
        parser.add_argument(
            "--resume",
            action="store_true",
            help=(
                "Reuse only rows whose recorded SHA-256 matches the current "
                "manifest, sources, pipeline, modes, and worker settings."
            ),
        )
        parser.add_argument(
            "--plan-only",
            action="store_true",
            help="Show the resolved sweep without acquiring data or executing it.",
        )
        return parser

    def run(self, args: argparse.Namespace) -> int:
        from benchmark.control import discover_benchmark_cases
        from benchmark.well_throughput_scaling import (
            WELL_THROUGHPUT_ROWS_CSV,
            WellThroughputBenchmarkPlan,
            WellThroughputPreset,
            native_execution_baselines_from_summary_csv,
            read_well_throughput_csv,
            run_well_throughput_suite,
            well_throughput_start_method_from_manifest,
        )
        from arraypipe.config.pipeline_config import MultiprocessingStartMethod
        from python_introspect import to_jsonable

        if args.max_memory_mb is not None and (
            not math.isfinite(args.max_memory_mb) or args.max_memory_mb <= 0
        ):
            raise ValueError("--max-memory-mb must be finite and positive.")
        if args.preset and (args.well_count or args.worker_count):
            raise ValueError("Choose presets or explicit well/worker counts, not both.")
        if args.execution_port is not None and not 1 <= args.execution_port <= 65535:
            raise ValueError("--execution-port must be between 1 and 65535.")
        case_catalog = discover_benchmark_cases(
            args.manifest,
            requested_names=tuple(args.case_names or ()),
        )
        native_execution_baselines = (
            native_execution_baselines_from_summary_csv(args.native_summary_csv)
            if args.native_summary_csv is not None
            else {}
        )
        if args.native_summary_csv is not None:
            missing_native_baselines = sorted(
                case.name
                for case in case_catalog.cases
                if case.name not in native_execution_baselines
            )
            if missing_native_baselines:
                raise ValueError(
                    f"Native summary CSV {args.native_summary_csv} has no usable "
                    "execution baseline for selected cases: "
                    f"{missing_native_baselines!r}."
                )
        plan = WellThroughputBenchmarkPlan.from_requested_modes(
            presets=tuple(WellThroughputPreset(value) for value in args.preset or ()),
            well_counts=tuple(args.well_count or ()),
            worker_counts=tuple(args.worker_count or ()),
            manifest_path=args.manifest,
        )
        start_method = (
            MultiprocessingStartMethod(args.start_method)
            if args.start_method is not None
            else well_throughput_start_method_from_manifest(args.manifest)
        )
        if args.plan_only:
            print(
                json.dumps(
                    to_jsonable(
                        {
                            "manifest": str(args.manifest),
                            "case_names": tuple(
                                case.name for case in case_catalog.cases
                            ),
                            "modes": plan.modes,
                            "start_method": start_method.value,
                            "server_lifecycle": (
                                "reused-per-sweep"
                                if args.reuse_execution_server
                                else "fresh-per-observation"
                            ),
                            "warnings": case_catalog.warnings,
                        }
                    ),
                    indent=2,
                    sort_keys=True,
                )
            )
            return 0

        output_dir = args.output_dir.expanduser().resolve()
        rows_path = output_dir / WELL_THROUGHPUT_ROWS_CSV
        if args.resume:
            if not rows_path.is_file():
                raise FileNotFoundError(
                    f"Cannot resume without a throughput CSV: {rows_path}"
                )
            existing_results = read_well_throughput_csv(rows_path)
        else:
            if output_dir.exists() and any(output_dir.iterdir()):
                raise FileExistsError(
                    f"Well-throughput output directory must be empty: {output_dir}"
                )
            existing_results = ()
        if not case_catalog.cases:
            raise ValueError("Well-throughput manifest contains no selected cases.")
        configure_headless_cpu_benchmark_runtime(args.log_level)
        rows = run_well_throughput_suite(
            args.manifest,
            output_root=output_dir,
            case_names=tuple(args.case_names or ()),
            well_counts=(),
            worker_counts=(),
            start_method=start_method,
            plan=plan,
            existing_results=existing_results,
            max_memory_mb=args.max_memory_mb,
            execution_port=args.execution_port,
            reuse_execution_server=args.reuse_execution_server,
            native_execution_baselines=native_execution_baselines,
        )
        print(f"rows={len(rows)}")
        print(f"results={rows_path}")
        failures = tuple(row for row in rows if not row.is_successful())
        if failures:
            print(
                f"well-throughput observations failed: "
                f"{tuple((row.case_name, row.mode_name) for row in failures)!r}",
                file=sys.stderr,
            )
            return 1
        return 0


class RunBenchmarkCommand(BenchmarkCliCommand):
    """Run benchmark cases and write complete benchmark artifacts."""

    command_name = "run"
    help_text = "Run benchmark cases."
    sort_order = 10

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument("--manifest", type=Path, required=True)
        parser.add_argument("--output-dir", type=Path, required=True)
        parser.add_argument(
            "--case",
            action="append",
            dest="case_names",
            metavar="CASE_NAME",
            help=(
                "Run one exact benchmark case name from the manifest. "
                "Repeat for multiple cases. Defaults to all cases."
            ),
        )
        parser.add_argument("--native-reference-root", type=Path)
        parser.add_argument(
            "--openhcs-execution-port",
            type=int,
            help=(
                "Execution endpoint port. Use an unused port to require a fresh "
                "benchmark-owned server; endpoint application versions must match."
            ),
        )
        parser.add_argument(
            "--require-native-reference",
            action="store_true",
            help=(
                "Fail or record a failed observation instead of running native "
                "CellProfiler when a case is missing from --native-reference-root."
            ),
        )
        parser.add_argument("--discard-openhcs-outputs", action="store_true")
        parser.add_argument("--continue-on-error", action="store_true")
        parser.add_argument(
            "--no-memory-metric",
            action="store_true",
            help=(
                "Collect execution-time metrics only. Use this for speed target "
                "runs where background RSS sampling would perturb Python runtime."
            ),
        )
        parser.add_argument("--suite-id")
        parser.add_argument("--repeats", type=int, default=1)
        parser.add_argument(
            "--speedup-target",
            type=float,
            default=5.0,
            help="Minimum acceptable OpenHCS speedup recorded in summary artifacts.",
        )
        parser.add_argument(
            "--figures",
            action=argparse.BooleanOptionalAction,
            default=True,
            help="Generate benchmark figures from summary.csv after the run.",
        )
        parser.add_argument(
            "--figures-output-dir",
            type=Path,
            help="Directory for generated figures. Defaults to OUTPUT_DIR/figures.",
        )
        return parser

    def run(self, args: argparse.Namespace) -> int:
        configure_headless_cpu_benchmark_runtime(args.log_level)
        from benchmark.cellprofiler_comparison import (
            ComparisonMetricPolicy,
            load_comparison_cases,
            require_new_comparison_output_root,
            run_comparison_suite,
            select_comparison_cases,
        )

        require_new_comparison_output_root(args.output_dir)
        suite_id = args.suite_id or datetime.now().strftime(
            "cp_vs_openhcs_%Y%m%d_%H%M%S"
        )
        cases = select_comparison_cases(
            load_comparison_cases(args.manifest),
            tuple(args.case_names or ()),
        )
        observations = run_comparison_suite(
            cases,
            output_root=args.output_dir,
            suite_id=suite_id,
            repeats=args.repeats,
            speedup_target=args.speedup_target,
            native_reference_root=args.native_reference_root,
            require_native_reference=args.require_native_reference,
            openhcs_execution_port=args.openhcs_execution_port,
            discard_openhcs_outputs=args.discard_openhcs_outputs,
            continue_on_error=args.continue_on_error,
            metric_policy=ComparisonMetricPolicy(
                collect_memory=not args.no_memory_metric,
            ),
            coverage_manifest_path=args.manifest,
            rerun_command=args.cli_invocation,
            rerun_working_directory=Path.cwd(),
        )
        print(f"suite_id={suite_id}")
        print(f"observations={len(observations)}")
        summary_path = ComparisonRunArtifact.SUMMARY_CSV.path_in(args.output_dir)
        print(f"summary_csv={summary_path}")
        print(
            "module_coverage_summary_json="
            f"{ComparisonRunArtifact.MODULE_COVERAGE_SUMMARY.path_in(args.output_dir)}"
        )
        if args.figures:
            figures_output_dir = args.figures_output_dir or args.output_dir / "figures"
            plot_summary(summary_path, figures_output_dir)
            print(f"figures={figures_output_dir}")
        return 0


class OfficialCp3ManifestCommand(BenchmarkCliCommand):
    """Build a comparison manifest from local official CellProfiler examples."""

    command_name = "official-cp3-manifest"
    help_text = (
        "Build a comparison manifest from a local CellProfiler examples checkout."
    )
    sort_order = 20

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument(
            "--examples-root",
            type=Path,
            default=resolve_benchmark_path_root(
                BenchmarkPathRootKind.CELLPROFILER_EXAMPLES,
                env_name=CELLPROFILER_EXAMPLES_ROOT_ENV,
            ),
        )
        parser.add_argument("--output", type=Path, required=True)
        parser.add_argument("--value-only", action="store_true")
        parser.add_argument("--microscope-type")
        parser.add_argument("--cellprofiler-timeout-seconds", type=float)
        parser.add_argument(
            "--dataset-cache-root",
            type=Path,
            help=(
                "Benchmark dataset cache root used to materialize registry-backed "
                "cppipe cases. Defaults to the benchmark dataset cache root."
            ),
        )
        parser.add_argument(
            "--include-dataset-registry-cases",
            action=argparse.BooleanOptionalAction,
            default=True,
            help=(
                "Append case-bearing DatasetSpec entries from DATASET_REGISTRY to "
                "the official CP3 examples manifest."
            ),
        )
        return parser

    def run(self, args: argparse.Namespace) -> int:
        configure_headless_cpu_benchmark_runtime(args.log_level)
        from benchmark.datasets.manifest import (
            cached_case_bearing_datasets,
            comparison_manifest_payload,
        )
        from benchmark.datasets.registry import DATASET_REGISTRY

        cppipe_dir = args.examples_root / "CellProfiler3Pipelines"
        if not cppipe_dir.is_dir():
            raise FileNotFoundError(
                f"CellProfiler3Pipelines directory not found: {cppipe_dir}"
            )
        cases = []
        for cppipe_path in sorted(cppipe_dir.glob("*.cppipe")):
            dataset_name = _official_cellprofiler3_source_name_for_pipeline(
                args.examples_root,
                cppipe_path.stem,
            )
            dataset_wrapper_path = args.examples_root / dataset_name
            dataset_path = _official_cellprofiler3_source_root(dataset_wrapper_path)
            resolved_cppipe_path = _official_cellprofiler3_cppipe_path(
                cppipe_path,
                dataset_wrapper_path,
            )
            case: dict[str, object] = {
                "name": cppipe_path.stem,
                "dataset_path": str(dataset_path),
                "cppipe_path": str(resolved_cppipe_path),
                "dataset_id": dataset_name,
                "value_only": args.value_only,
            }
            category = official_cp3_case_category(cppipe_path.stem)
            case["assay_category"] = category.assay
            case["module_category"] = category.module
            if args.microscope_type is not None:
                case["microscope_type"] = args.microscope_type
            if args.cellprofiler_timeout_seconds is not None:
                case["cellprofiler_timeout_seconds"] = args.cellprofiler_timeout_seconds
            cases.append(case)
        if args.include_dataset_registry_cases:
            registry_manifest = comparison_manifest_payload(
                cached_case_bearing_datasets(
                    DATASET_REGISTRY.values(),
                    cache_base=args.dataset_cache_root,
                )
            )
            cases.extend(registry_manifest["cases"])
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(
            json.dumps({"cases": cases}, indent=2, sort_keys=True),
            encoding="utf-8",
        )
        print(str(args.output))
        print(f"cases={len(cases)}")
        return 0


class PlotBenchmarkCommand(BenchmarkCliCommand):
    """Plot benchmark CSV output."""

    command_name = "plot"
    help_text = "Plot benchmark CSV output."
    sort_order = 30

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument("--summary-csv", type=Path, required=True)
        parser.add_argument("--output-dir", type=Path, required=True)
        return parser

    def run(self, args: argparse.Namespace) -> int:
        configure_headless_cpu_benchmark_runtime(args.log_level)
        plot_summary(args.summary_csv, args.output_dir)
        print(f"figures={args.output_dir}")
        return 0


class PlotMeasuredBenchmarkCommand(BenchmarkCliCommand):
    """Plot qualified matched summaries with measured native time per mode."""

    command_name = "plot-measured"
    help_text = "Plot measured CP/OH execution or total batch comparisons."
    sort_order = 32

    def configure(
        self, subparsers: argparse._SubParsersAction
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument(
            "--summary-source",
            action="append",
            required=True,
            help="MODE_LABEL=qualified_summary.csv; repeat for measured well/worker modes.",
        )
        parser.add_argument("--scope", choices=("execution", "total", "amortization"), required=True)
        parser.add_argument("--output-dir", type=Path, required=True)
        return parser

    def run(self, args: argparse.Namespace) -> int:
        configure_headless_cpu_benchmark_runtime(args.log_level)
        from benchmark.reports.cppipe_figures import (
            MeasuredBatchSummarySource,
            generate_measured_batch_figures,
            parse_summary_source,
        )

        sources = tuple(parse_summary_source(value) for value in args.summary_source)
        outputs = generate_measured_batch_figures(
            tuple(
                MeasuredBatchSummarySource(source.label, source.path)
                for source in sources
            ),
            scope=args.scope,
            output_dir=args.output_dir,
        )
        print(f"figures={args.output_dir}")
        print(f"outputs={len(outputs)}")
        return 0


class PlotWellThroughputPresentationCommand(BenchmarkCliCommand):
    """Plot the official30 parity/core/wells-per-core presentation pack."""

    command_name = "plot-well-throughput-presentation"
    help_text = "Plot the reusable well-throughput presentation figure pack."
    sort_order = 35

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        parser = self._parser(subparsers)
        parser.add_argument("--single-process-summary-csv", type=Path, required=True)
        parser.add_argument("--core-scaling-csv", type=Path, required=True)
        parser.add_argument("--wells-per-core-csv", type=Path, required=True)
        parser.add_argument(
            "--additional-wells-per-core-csv",
            type=Path,
            action="append",
            default=[],
        )
        parser.add_argument(
            "--module-coverage-semantic-families-csv",
            type=Path,
            help=(
                "Existing module_coverage_semantic_families.csv to include in "
                "the presentation pack."
            ),
        )
        parser.add_argument("--output-dir", type=Path, required=True)
        return parser

    def run(self, args: argparse.Namespace) -> int:
        configure_headless_cpu_benchmark_runtime(args.log_level)
        semantic_families_csv = args.module_coverage_semantic_families_csv
        from benchmark.well_throughput_scaling import (
            WellThroughputPresentationReport,
            WellThroughputPresentationSources,
        )

        report = WellThroughputPresentationReport(
            sources=WellThroughputPresentationSources(
                single_process_summary_csv=args.single_process_summary_csv,
                core_scaling_csv=args.core_scaling_csv,
                wells_per_core_csv=args.wells_per_core_csv,
                additional_wells_per_core_csvs=tuple(
                    args.additional_wells_per_core_csv
                ),
                module_coverage_semantic_families_csv=semantic_families_csv,
            ),
            output_dir=args.output_dir,
        )
        outputs = report.generate()
        print(f"figures={args.output_dir}")
        print(f"outputs={len(outputs)}")
        return 0


class BioFormatsHcsValidationCommand(BenchmarkCliCommand):
    """Validate public Bio-Formats HCS sample datasets."""

    command_name = "bioformats-hcs-validate"
    help_text = "Download and validate public Bio-Formats HCS sample datasets."
    sort_order = 40

    def configure(
        self,
        subparsers: argparse._SubParsersAction,
    ) -> argparse.ArgumentParser:
        from benchmark.bioformats_hcs_validation import (
            bioformats_hcs_validation_specs,
        )

        parser = self._parser(subparsers)
        parser.add_argument("--output-dir", type=Path, required=True)
        parser.add_argument(
            "--dataset-cache-root",
            type=Path,
            help=(
                "Benchmark dataset cache root. Defaults to "
                "the benchmark dataset cache root."
            ),
        )
        parser.add_argument(
            "--dataset",
            action="append",
            choices=tuple(
                sorted(spec.id for spec in bioformats_hcs_validation_specs())
            ),
            help="Dataset id to validate. Repeat to select multiple datasets.",
        )
        parser.add_argument(
            "--max-size-mb",
            type=float,
            default=256.0,
            help="Skip catalog rows larger than this expected size.",
        )
        parser.add_argument(
            "--load-sample-count",
            type=int,
            default=1,
            help="Number of projected virtual planes to load per dataset.",
        )
        parser.add_argument("--continue-on-error", action="store_true")
        return parser

    def run(self, args: argparse.Namespace) -> int:
        configure_headless_cpu_benchmark_runtime(args.log_level)
        from benchmark.bioformats_hcs_validation import (
            bioformats_hcs_validation_specs,
            validate_bioformats_hcs_catalog,
        )
        from benchmark.datasets.registry import DATASET_REGISTRY

        specs = (
            tuple(DATASET_REGISTRY[dataset_id] for dataset_id in args.dataset)
            if args.dataset
            else bioformats_hcs_validation_specs()
        )
        max_size_bytes = (
            None if args.max_size_mb is None else int(args.max_size_mb * 1024 * 1024)
        )
        outputs = validate_bioformats_hcs_catalog(
            specs,
            cache_base=args.dataset_cache_root,
            output_dir=args.output_dir,
            load_sample_count=args.load_sample_count,
            max_size_bytes=max_size_bytes,
            continue_on_error=args.continue_on_error,
        )
        print(f"datasets={len(outputs.results)}")
        print(f"passed={sum(result.status == 'passed' for result in outputs.results)}")
        print(f"summary_csv={outputs.summary_csv}")
        print(f"summary_json={outputs.summary_json}")
        return 0


def _official_cellprofiler3_cppipe_path(
    central_cppipe_path: Path,
    dataset_wrapper_path: Path,
) -> Path:
    """Prefer source-colocated pipelines when the example ships one."""
    colocated_cppipe_path = dataset_wrapper_path / central_cppipe_path.name
    if colocated_cppipe_path.exists():
        return colocated_cppipe_path
    return central_cppipe_path


def _official_cellprofiler3_source_root(dataset_wrapper_path: Path) -> Path:
    """Return the acquisition/source payload root for an official example."""
    images_path = dataset_wrapper_path / "images"
    if images_path.is_dir() and not _has_image_payloads(dataset_wrapper_path):
        return images_path
    return dataset_wrapper_path


def _has_image_payloads(path: Path) -> bool:
    return any(
        candidate.is_file() and PathIsImage.holds_for(str(candidate))
        for candidate in path.iterdir()
    )


def _official_cellprofiler3_source_name_for_pipeline(
    examples_root: Path,
    pipeline_name: str,
) -> str:
    candidate_names = (
        pipeline_name,
        pipeline_name.removesuffix("URL"),
        pipeline_name.split("_", maxsplit=1)[0],
        f"{pipeline_name}Images",
        pipeline_name.replace("ExampleUntangleAnd", "Example"),
    )
    for candidate_name in candidate_names:
        if candidate_name and (examples_root / candidate_name).exists():
            return candidate_name
    raise FileNotFoundError(
        f"No source directory found for official pipeline {pipeline_name!r} "
        f"under {examples_root}."
    )


def plot_summary(summary_csv: Path, output_dir: Path) -> None:
    """Create lab-meeting-ready runtime, speedup, parity, and memory figures."""
    from benchmark.reports.cppipe_figures import (
        SummarySource,
        generate_cppipe_benchmark_figures,
    )

    generate_cppipe_benchmark_figures(
        (SummarySource("OH1", summary_csv),),
        output_dir=output_dir,
    )


def create_benchmark_argument_parser() -> argparse.ArgumentParser:
    """Build the benchmark parser from registered command declarations."""

    parser = argparse.ArgumentParser(
        prog="openhcs-benchmark",
        description="Inspect OpenHCS measurements or generate CP comparison artifacts.",
    )
    parser.set_defaults(cli_invocation=())
    parser.add_argument(
        "--log-level",
        default=os.environ.get("OPENHCS_BENCHMARK_LOG_LEVEL", "WARNING"),
        help="Python logging level for benchmark harness and OpenHCS runtime logs.",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)
    for command in BenchmarkCliCommand.registered_commands():
        command.configure(subparsers)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Run the registered benchmark CLI."""

    if sys.platform == "win32":
        # Ctrl+Break is the Windows console interrupt a launcher can deliver
        # to this process alone; it stops a run exactly as Ctrl+C does.
        signal.signal(signal.SIGBREAK, signal.default_int_handler)
    arguments = tuple(sys.argv[1:] if argv is None else argv)
    parser = create_benchmark_argument_parser()
    parsed = parser.parse_args(arguments)
    parsed.cli_invocation = ("openhcs-benchmark", *arguments)
    return parsed.cli_command.run(parsed)

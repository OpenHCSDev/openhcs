"""Consume the surviving worker-resource construction function."""

import argparse
from pathlib import Path

from nominal_refactor_advisor.codemod import (
    PatchTargetOperation, SourceRewriteTarget, SourceTextReplacement, run_codemod,
)
from nominal_refactor_advisor.refactors.expression_pattern import ReplaceExpressionPatternOperation


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    consumer = root / 'tests/integration/test_custom_source_transport.py'
    imports = PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(consumer)),
        rationale='Load the current resource owner only after the application bootstrap.',
        replacements=(SourceTextReplacement(
            'import openhcs  # noqa: E402, F401',
            'import openhcs  # noqa: E402, F401\n'
            'from arraypipe.orchestrator.bundle_execution import worker_executor_factory_create',
        ),),
    )
    call = ReplaceExpressionPatternOperation(
        pattern_source='WorkerExecutorFactory(log_file_base=$LOG, progress_queue=$QUEUE, cancellation=$CANCEL).create(runtime_environment=$ENVIRONMENT, actual_max_workers=$MAX)',
        replacement_source='worker_executor_factory_create($LOG, $QUEUE, $CANCEL, runtime_environment=$ENVIRONMENT, actual_max_workers=$MAX)',
        file_paths=(str(consumer),),
        rationale='Current bundle_execution owns the same complete factory branch tree. Replace the three captured fields with its explicit parameters, preserving their evaluation order, runtime plan, worker count, cancellation and progress owner.',
    )
    retire = PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(consumer), qualname='_spawn'),
        rationale='Delete the retired factory import rather than keeping a facade.',
        replacements=(SourceTextReplacement(
            '    from arraypipe.orchestrator.worker_execution import WorkerExecutorFactory\n', '',
        ),),
    )
    result = run_codemod((imports, call, retire),
                         paths=(consumer, root / 'external/arraypipe/src'),
                         auto_context=False, apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

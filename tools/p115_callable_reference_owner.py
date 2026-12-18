"""Consume callable reference transport from its current function owner."""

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
    operation = ReplaceExpressionPatternOperation(
        pattern_source='FunctionReferenceTransportAuthority.function_reference($FUNCTION)',
        replacement_source='function_reference($FUNCTION)',
        file_paths=(str(consumer),),
        rationale='Both retired authority calls use its function_reference operation. Current array_callable.function_reference retains the same ordered resolved-reference, declared-registry, importable-Python and registry fallback paths, carrying callable declarations and failing loudly otherwise. Consume the implementation directly, without restoring a forwarding class.',
    )
    import_owner = PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(consumer)),
        rationale='OpenHCS activates the declared external closure before any ArrayPipe import. Respect that bootstrap instead of the unsafe import hoist in preview1c7225f2.',
        replacements=(SourceTextReplacement(
            'import openhcs  # noqa: E402, F401',
            'import openhcs  # noqa: E402, F401\n'
            'from arraypipe.array_callable.function_reference import function_reference',
        ),),
    )
    retired_imports = tuple(
        PatchTargetOperation(
            target=SourceRewriteTarget(file_path=str(consumer), qualname=owner),
            rationale='Delete the retired local authority import after moving its exact call to the surviving function; no alias or facade remains.',
            replacements=(SourceTextReplacement(
                '    from arraypipe.callable.function_reference import FunctionReferenceTransportAuthority\n',
                '',
            ),),
        )
        for owner in ('_assert_payload', '_produce')
    )
    result = run_codemod((import_owner, operation, *retired_imports), paths=(consumer, root / 'external/arraypipe/src'),
                         auto_context=False, apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

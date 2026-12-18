"""Bind benchmark scalar projections directly to their surviving algorithm."""

import argparse
from pathlib import Path
from nominal_refactor_advisor.codemod import run_codemod
from nominal_refactor_advisor.refactors.expression_pattern import ReplaceExpressionPatternOperation


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    paths = tuple(root / 'benchmark/equivalence' / name for name in (
        'measurement_rows.py', 'row_identity.py',
    ))
    operation = ReplaceExpressionPatternOperation(
        pattern_source='RuntimeMeasurementCellSignatureProjection($VALUE, $POLICY).signature()',
        replacement_source='runtime_measurement_cell_signature($VALUE, $POLICY)',
        add_import='from arraypipe.equivalence.cells import runtime_measurement_cell_signature',
        file_paths=tuple(map(str, paths)),
        rationale='The retired dataclass only stored value/policy and signature returned this exact surviving function. Preserve argument evaluation order and consume the algorithm without constructing a forwarding record.',
    )
    result = run_codemod(operation, paths=paths, auto_context=False,
                         apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

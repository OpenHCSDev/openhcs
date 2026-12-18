"""Migrate the retired document namespace to its existing value owner."""

import argparse
from pathlib import Path
from nominal_refactor_advisor.codemod import run_codemod
from nominal_refactor_advisor.refactors.expression_pattern import ReplaceExpressionPatternOperation

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--apply', action='store_true')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
paths = (root / 'scripts/master_multi_plate_demo.py', root / 'tests/integration/test_source_store_code_mode_zmq.py')
operation = ReplaceExpressionPatternOperation(
    pattern_source='DatasetManagerCodeDocumentAuthority',
    replacement_source='DatasetManagerOrchestratorCodePayload',
    add_import='from arraypipe.session.code_document import DatasetManagerOrchestratorCodePayload',
    file_paths=tuple(map(str, paths)),
    rationale='The current payload owns the same document class methods; consume that owner instead of recreating the removed namespace.',
)
values = ReplaceExpressionPatternOperation(
    pattern_source='DatasetManagerOrchestratorCodePayload.from_values(plate_paths=$P, global_pipeline_config=$G, per_plate_configs=$C, pipeline_data=$D)',
    replacement_source='DatasetManagerOrchestratorCodePayload.from_values(dataset_paths=$P, global_pipeline_config=$G, per_dataset_configs=$C, pipeline_data=$D)',
    file_paths=(str(paths[0]),),
    rationale='Bind the existing document factory using its declared dataset fields, retaining every supplied value and evaluation order.',
)
scopes = ReplaceExpressionPatternOperation(
    pattern_source='payload.plate_paths', replacement_source='payload.dataset_paths',
    file_paths=(str(paths[0]),),
    rationale='The document factory returns dataset identities through its dataset_paths field.',
)
result = run_codemod((operation, values, scopes), paths=paths, auto_context=False,
                     apply=args.apply, max_seconds=180)
print(result, flush=True)
print(result.unified_diff(), flush=True)
if not result.is_clean:
    raise SystemExit(1)

"""Move the external grid consumer to its restored declaration owner."""

import argparse
import subprocess
from pathlib import Path
from nominal_refactor_advisor.codemod import (
    GitDeclarationSource, GitModuleSource, RecordedGitDeclarationMove,
    ReconcileGitDeclarationImportsOperation, run_codemod,
)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--provider', type=Path, required=True)
parser.add_argument('--apply', action='store_true')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
revision = subprocess.check_output(['git', '-C', str(args.provider), 'rev-parse', 'HEAD'], text=True).strip()
print('PROVIDER', revision, flush=True)
move = RecordedGitDeclarationMove(
    before=GitDeclarationSource(GitModuleSource(str(args.provider), '948c2a0', 'src/arraypipe/measurements/spatial_grid_schema.py'), 'SpatialGridSpacingFields'),
    after=GitDeclarationSource(GitModuleSource(str(args.provider), revision, 'src/arraypipe/measurements/runtime_spatial_grid.py'), 'SpatialGridSpacingFields'),
)
result = run_codemod(
    ReconcileGitDeclarationImportsOperation(caller_root=str(root), moves=(move,)),
    paths=(root / 'openhcs/processing/backends/cellprofiler/segmentation/grid_shapes.py',),
    auto_context=False, apply=args.apply, max_seconds=180,
)
print(result, flush=True)
print(result.unified_diff(), flush=True)
if not result.is_clean:
    raise SystemExit(1)

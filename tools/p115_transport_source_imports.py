"""Migrate artifact-kind imports in the authored transport source."""

import argparse
from pathlib import Path

from nominal_refactor_advisor.codemod import (
    GitDeclarationSource, GitModuleSource, RecordedGitDeclarationMove,
    PatchTargetOperation, ReconcileGitDeclarationImportsOperation,
    SourceRewriteTarget, SourceTextReplacement, run_codemod,
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    provider = root / 'external/arraypipe'
    before = GitModuleSource(str(provider), '948c2a0', 'src/arraypipe/artifacts/payload_kinds.py')
    after = GitModuleSource(str(provider), 'b68337551121405c142bab7123e7f3de50affc03', 'src/arraypipe/array_artifacts/payload_kinds.py')
    operation = ReconcileGitDeclarationImportsOperation(
        target=SourceRewriteTarget(file_path=str(root / 'tests/integration/test_custom_source_transport.py'), qualname='_source'),
        caller_root=str(root),
        moves=tuple(RecordedGitDeclarationMove(
            GitDeclarationSource(before, name), GitDeclarationSource(after, name),
        ) for name in ('ImageArtifactType', 'MeasurementsArtifactType', 'ObjectLabelsArtifactType')),
        rationale='Authored source still imports the removed artifact-kind namespace. Keep the actual declarations and scientific function AST unchanged while consuming their recorded current namespace.',
    )
    embedded_import = PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(root / 'tests/integration/test_custom_source_transport.py'), qualname='_source'),
        rationale='Recorded declaration reconciliation2245e35b did not visit the embedded f-string (written0). After reporting that boundary gap, replace only its import module with the actual current owner; no class, function body, parameters or declared values change.',
        replacements=(SourceTextReplacement(
            'from arraypipe.artifacts.payload_kinds import (',
            'from arraypipe.array_artifacts.payload_kinds import (',
        ),),
    )
    result = run_codemod((operation, embedded_import),
                         paths=(root / 'tests/integration/test_custom_source_transport.py', provider / 'src'),
                         auto_context=False, apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

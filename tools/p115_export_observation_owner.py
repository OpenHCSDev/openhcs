"""Bind three export-observation re-exports to their traced field-owning record."""

import argparse
import ast
import subprocess
from pathlib import Path

from nominal_refactor_advisor.codemod import (
    GitDeclarationSource, GitModuleSource, PatchTargetOperation,
    SourceRewriteTarget, SourceTextReplacement, run_codemod,
)


def declaration(module: GitModuleSource) -> ast.ClassDef:
    node, = (node for node in module.parsed_module().module.body
             if isinstance(node, ast.ClassDef) and node.name == 'RuntimeExportObservation')
    return node


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--provider-root', type=Path, required=True)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    revision = subprocess.check_output(
        ['git', '-C', str(args.provider_root), 'rev-parse', 'HEAD'], text=True,
    ).strip()
    facade = GitModuleSource(str(args.provider_root), '948c2a0',
                             'src/arraypipe/artifact_store/runtime_exports.py')
    imported, = (node for node in facade.parsed_module().module.body
                 if isinstance(node, ast.ImportFrom)
                 and any(alias.name == 'RuntimeExportObservation' for alias in node.names))
    if imported.module != 'arraypipe.artifact_store.runtime_export_models':
        raise ValueError('The recorded re-export no longer binds the traced declaration')
    before = GitModuleSource(str(args.provider_root), '948c2a0',
                             'src/arraypipe/artifact_store/runtime_export_models.py')
    after = GitModuleSource(str(args.provider_root), revision,
                            'src/arraypipe/materialization/runtime_export_models.py')
    GitDeclarationSource(before, 'RuntimeExportObservation')
    GitDeclarationSource(after, 'RuntimeExportObservation')
    old = declaration(before)
    current = declaration(after)
    removed = {'for_execution_axis', 'with_runtime_artifact_tables'}
    old.body = [node for node in old.body
                if not (isinstance(node, ast.FunctionDef) and node.name in removed)]
    if ast.dump(old) != ast.dump(current):
        raise ValueError('Export record fields or retained method bodies differ from the traced declaration')
    paths = tuple(root / name for name in (
        'benchmark/matched_cellprofiler_batch.py',
        'benchmark/cellprofiler_export_equivalence.py',
        'benchmark/equivalence/outputs.py',
    ))
    operations = tuple(PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(path)),
        rationale='Immutable948 re-export resolves to artifact_store.runtime_export_models.RuntimeExportObservation, now owned by materialization.runtime_export_models. Every field and retained method AST matches. History declaration witnesses do not cover imported aliases (gap86689); native targeted import surgery follows this explicit source chain, not a whole-module move claim. The two removed projection methods remain separately traced requirements.',
        replacements=(SourceTextReplacement(
            'from arraypipe.artifact_store.runtime_exports import RuntimeExportObservation',
            'from arraypipe.materialization.runtime_export_models import RuntimeExportObservation',
        ),),
    ) for path in paths)
    result = run_codemod(operations, paths=paths, auto_context=False,
                         apply=args.apply, max_seconds=120)
    print('provider', revision, 'retained record AST unchanged; separate removed methods', sorted(removed), flush=True)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

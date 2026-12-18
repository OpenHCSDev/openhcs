"""Bind config-document and partition-filter callers to their real operations."""

import argparse
from pathlib import Path

from nominal_refactor_advisor.codemod import (
    PatchTargetOperation, SourceRewriteTarget, SourceTextReplacement, run_codemod,
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    document = root / 'tests/integration/test_benchmark_openhcs_adapter_cppipe.py'
    filters = tuple(root / relative for relative in (
        'benchmark/adapters/cellprofiler.py', 'benchmark/well_throughput_scaling.py',
    ))
    operations = [PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(document)),
        rationale='The retired ConfigDocumentCodec.from_source and current parse_config_document execute ConfigDocument.from_source, require the same config type, then return that value. Preserve source, type contract and all scientific fixture declarations.',
        replacements=(
            SourceTextReplacement(
                'from arraypipe.config.config_document import ConfigDocumentCodec',
                'from arraypipe.config.config_document import parse_config_document',
            ),
            SourceTextReplacement('ConfigDocumentCodec.from_source(', 'parse_config_document('),
        ),
    )]
    operations.extend(PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(path)),
        rationale='resolve_partition_filter_with_mode in streaming_config_base retains the exact retired processor body: same decoder, strict include mode, identity normalization, available order, mode predicate and errors. Delete the facade dependency rather than rebuilding it.',
        replacements=(
            SourceTextReplacement(
                'from arraypipe.config.partition_filter import PartitionFilterProcessor',
                'from arraypipe.config.streaming_config_base import resolve_partition_filter_with_mode',
            ),
            SourceTextReplacement(
                'PartitionFilterProcessor.resolve_filter_with_mode(',
                'resolve_partition_filter_with_mode(',
            ),
        ),
    ) for path in filters)
    result = run_codemod(tuple(operations),
                         paths=(document, *filters, root / 'external/arraypipe/src'),
                         auto_context=False, apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

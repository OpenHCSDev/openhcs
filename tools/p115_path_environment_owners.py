"""Consume current platform paths and application-owned UI environment keys."""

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
    smoke = root / 'scripts/smoke_installed_mcp.py'
    demo = root / 'scripts/mcp_thesis_demo_live.py'
    bootstrap = (
        '# Importing the package activates the pinned source-checkout externals before\n'
        '# this direct script entrypoint imports their public modules.\n'
        'import openhcs  # noqa: F401\n'
    )
    operations = (
        PatchTargetOperation(
            target=SourceRewriteTarget(file_path=str(smoke), qualname='main'),
            rationale='The retired temporary_root static method and current agent_temporary_root have the same AgentRuntimePlatform.current().temporary_root() body. Preserve this wheel-smoke boundary\'s deliberate import phase after argument parsing; do not hoist package imports above its wheel provenance setup.',
            replacements=(
                SourceTextReplacement(
                    'from arraypipe.agent.path_policy import AgentPathLocationAuthority',
                    'from arraypipe.agent.path_policy import agent_temporary_root',
                ),
                SourceTextReplacement('AgentPathLocationAuthority.temporary_root()', 'agent_temporary_root()'),
            ),
        ),
        PatchTargetOperation(
            target=SourceRewriteTarget(file_path=str(demo)),
            rationale='The retired FromActiveApplication key descriptor delegates exactly to Application.active().ui_config_cache_file_variable(). Its actual receiver is qt.config._ui_config_cache_file_path. Keep one environment authority and load OpenHCS before every source-checkout ArrayPipe import.',
            replacements=(
                SourceTextReplacement(bootstrap, ''),
                SourceTextReplacement(
                    'from arraypipe.agent.authoring_capabilities import DescribeConfigSchemaCapability',
                    bootstrap + '\nfrom arraypipe.agent.authoring_capabilities import DescribeConfigSchemaCapability',
                ),
                SourceTextReplacement(
                    'from arraypipe.agent.ui_bridge_environment import UIConfigCacheEnvironment',
                    'from arraypipe.application import Application',
                ),
                SourceTextReplacement(
                    'UIConfigCacheEnvironment.cache_file_path_key',
                    'Application.active().ui_config_cache_file_variable()',
                ),
            ),
        ),
    )
    result = run_codemod(operations,
                         paths=(smoke, demo, root / 'external/arraypipe/src'),
                         auto_context=False, apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

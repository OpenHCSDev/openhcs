"""Migrate retired inspection/control facades to the surviving implementations."""

import argparse
import ast
from pathlib import Path

from nominal_refactor_advisor.codemod import (
    CodemodPlanDocument, CodemodPlanSequence, RefactorRecipe,
    PatchTargetOperation, SourceRewriteTarget, SourceTextReplacement, run_codemod,
)
from nominal_refactor_advisor.refactors.expression_pattern import ReplaceExpressionPatternOperation


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    inspections = tuple(root / 'tests/integration' / name for name in (
        'test_chained_callable_lineage_journey.py',
        'test_image_math_publication_620.py',
        'test_measurement_declaration_journey.py',
        'test_primary_segmentation_diagnostics_journey.py',
        'test_source_schema_aggregate_publication.py',
    ))
    control = root / 'tests/integration/test_compiled_artifact_inspection.py'
    viewer = root / 'tests/integration/test_cellprofiler_official30_zmq.py'
    imports = []
    retire = []
    for path in inspections:
        source = path.read_text()
        declaration, = (
            node for node in ast.walk(ast.parse(source))
            if isinstance(node, ast.ImportFrom)
            and node.module == 'arraypipe.agent.services.artifact_plan_inspection_service'
        )
        old = ast.get_source_segment(source, declaration)
        module_import = next(
            node for node in ast.parse(source).body
            if isinstance(node, ast.ImportFrom)
            and node.module.startswith('arraypipe.')
            and node.module != declaration.module
        )
        anchor = ast.get_source_segment(source, module_import)
        imports.append(PatchTargetOperation(
            target=SourceRewriteTarget(file_path=str(path)),
            rationale='The current context module already owns the same in-process compiler and its startup/progress lifetime; add that operation before eliminating the retired constructor calls.',
            replacements=(SourceTextReplacement(
                anchor, anchor + '\nfrom arraypipe.agent.context import _compile_inspection_in_process',
            ),),
        ))
        if declaration.col_offset:
            retire.append(PatchTargetOperation(
                target=SourceRewriteTarget(file_path=str(path)),
                rationale='Expression rewriting prunes the retired module-scope imports itself. Delete this function-local retired import after migrating its constructor consumer; no alias or unused facade remains.',
                replacements=(SourceTextReplacement(' ' * declaration.col_offset + old, ''),),
            ))
    calls = ReplaceExpressionPatternOperation(
        pattern_source='InProcessCompileInspectionGateway().compile(CompileInspectionInput(plate=$ROOT, pipeline_document=$DOCUMENT, axis_filter=$AXES, global_pipeline_config=$CONFIG, progress_queue=$QUEUE))',
        replacement_source='_compile_inspection_in_process(dataset_root=$ROOT, pipeline_document=$DOCUMENT, axis_filter=$AXES, global_pipeline_config=$CONFIG, progress_queue=$QUEUE)',
        file_paths=tuple(str(path) for path in inspections),
        rationale='All five temporary input records are consumed once by a stateless gateway. Current compiler accepts the same five values directly; dataset_root is the actual Path owner, not the callers\' stale plate keyword. Preserve argument evaluation order and exact returned bundle/source projection.',
    )
    routing = PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(control)),
        rationale='The current registered-strategy dispatcher retains the exact facade handle body, including unknown-message ValueError and typed boundary error responses.',
        replacements=(
            SourceTextReplacement('    ZMQControlMessageRouter,', '    handle_zmq_control_message,'),
            SourceTextReplacement('ZMQControlMessageRouter.handle(', 'handle_zmq_control_message('),
        ),
    )
    validation = PatchTargetOperation(
        target=SourceRewriteTarget(file_path=str(viewer)),
        rationale='Use the existing viewer validation projection and its already-computed ordered layer summaries. The projection owns the same layer algorithm; recomputing it in the caller restates that work. Strict zip preserves the one-layer/one-summary correspondence.',
        replacements=(
            SourceTextReplacement(
                'from arraypipe.agent.services.viewer_window_validation import ViewerWindowValidationAuthority',
                'from arraypipe.agent.services.viewer_window_validation import viewer_validation_summary',
            ),
            SourceTextReplacement('ViewerWindowValidationAuthority.validation_summary(', 'viewer_validation_summary('),
            SourceTextReplacement(
                '    for layer in state.layers:\n        validation = ViewerWindowValidationAuthority.layer_validation_summary(\n            layer,\n            validation_context=validation_request,\n        )',
                '    for layer, validation in zip(\n        state.layers, window_validation.layer_summaries, strict=True\n    ):',
            ),
        ),
    )
    plan = CodemodPlanSequence.compose(tuple(
        CodemodPlanDocument(recipes=(RefactorRecipe(recipe_id=identity, operations=operations),))
        for identity, operations in (
            ('inspection-owner-imports', tuple(imports)),
            ('inspection-owner-calls', (calls,)),
            ('inspection-retire-facades', (*retire, routing, validation)),
        )
    ))
    result = run_codemod(plan,
                         paths=(*inspections, control, viewer, root / 'external/arraypipe/src'),
                         auto_context=False, apply=args.apply, max_seconds=180)
    print(result, flush=True)
    print(result.unified_diff(), flush=True)
    if not result.is_clean:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

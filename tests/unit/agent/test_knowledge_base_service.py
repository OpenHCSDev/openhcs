import json
from pathlib import Path

import pytest

from openhcs.agent import knowledge_manifest
from openhcs.agent.dto.knowledge import (
    KnowledgeBaseDocumentRequest,
    KnowledgeBaseDocumentSummary,
    KnowledgeBaseSearchRequest,
)
from openhcs.agent.path_policy import AgentPathPolicy, AgentPathPolicyError
from openhcs.agent.services import (
    knowledge_base_service as knowledge_base_service_module,
)
from openhcs.agent.services.knowledge_base_service import (
    KnowledgeBaseDocumentSpec,
    KnowledgeBaseService,
    MAX_DOCUMENT_CHARS,
)
from openhcs.mcp.context import OpenHCSAgentContext
from python_introspect import to_jsonable
from openhcs.core.axes.axis_declarations import Ungrouped


def test_knowledge_base_catalog_lists_source_backed_documents():
    service = KnowledgeBaseService()

    catalog = service.list_documents()
    documents = {document.document_id: document for document in catalog.documents}

    assert catalog.schema_version == "openhcs.agent.v1"
    assert "openhcs_core_model" in documents
    assert "openhcs_architecture_quick_start" in documents
    assert "openhcs_configuration_reference" in documents
    assert "openhcs_dimensionality_and_measurements" in documents
    assert "openhcs_configuration_model" in documents
    assert "openhcs_domain_expert_onboarding" in documents
    assert "openhcs_example_corpus_map" in documents
    assert "openhcs_biological_image_analysis_evidence" in documents
    assert "openhcs_complete_examples" in documents
    assert "openhcs_system_overview" in documents
    assert "openhcs_nominal_ownership" in documents
    assert "openhcs_streaming_boundary_and_wrappers" in documents
    assert "openhcs_image_sources" in documents
    assert "openhcs_pipeline_compilation_system" in documents
    assert "openhcs_custom_functions" in documents
    assert "openhcs_viewer_management" in documents
    assert documents["openhcs_configuration_reference"].source_path == (
        "docs/source/reference/configuration.rst"
    )
    assert documents["openhcs_dimensionality_and_measurements"].source_path == (
        "docs/source/reference/dimensionality_and_measurements.rst"
    )
    assert documents["openhcs_configuration_model"].source_path == (
        "docs/source/guide_for_biologists/configuration_reference.rst"
    )
    assert documents["openhcs_architecture_quick_start"].section_count > 0
    assert "MCP quick start" in documents["openhcs_architecture_quick_start"].tags
    assert documents["openhcs_core_model"].source_path == (
        "docs/source/concepts/core_model.rst"
    )
    assert "core model" in documents["openhcs_core_model"].tags
    assert (
        "Live UI/code biconversion"
        in documents["openhcs_code_ui_interconversion"].summary
    )
    assert "live UI code" in documents["openhcs_code_ui_interconversion"].tags
    assert "code mode" in documents["openhcs_code_ui_interconversion"].tags
    assert documents["openhcs_image_sources"].source_path == (
        "docs/source/guide_for_biologists/image_sources.rst"
    )
    source_paths = tuple(document.source_path for document in catalog.documents)
    assert len(source_paths) == len(set(source_paths))
    assert {
        "openhcs_production_examples",
        "openhcs_configuration_framework",
        "openhcs_context_system",
        "openhcs_special_io_system",
        "openhcs_pattern_grouping_special_outputs",
        "openhcs_napari_streaming_system",
        "openhcs_fiji_streaming_system",
        "openhcs_function_registry_system",
    }.isdisjoint(documents)


def test_knowledge_base_document_read_is_bounded_and_sectioned():
    service = KnowledgeBaseService()

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_architecture_quick_start",
            max_chars=500,
        )
    )
    first_section = document.sections[0]
    selected = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_architecture_quick_start",
            section_id=first_section.section_id,
        )
    )

    assert document.schema_version == "openhcs.agent.v1"
    assert document.document is not None
    assert document.truncated is True
    assert len(document.content) == document.max_chars
    assert "OpenHCS" in document.content
    assert selected.selected_section_id == first_section.section_id
    assert selected.content.startswith("Architecture quick start")


def test_knowledge_base_search_returns_source_sections():
    service = KnowledgeBaseService()

    result = service.search(KnowledgeBaseSearchRequest(query="ObjectState", limit=5))
    payload = to_jsonable(result)

    assert result.schema_version == "openhcs.agent.v1"
    assert result.hits
    assert payload["hits"][0]["document"]["source_path"].startswith("docs/")
    assert "ObjectState" in result.hits[0].snippet


def test_search_prefers_declared_document_matches_over_equal_body_matches(tmp_path):
    docs = tmp_path / "docs"
    docs.mkdir()
    (docs / "notes.md").write_text(
        "# Setup notes\n\n"
        + "\n".join(
            f"## Note {index}\n\nThis body mentions a recipe.\n"
            for index in range(8)
        ),
        encoding="utf-8",
    )
    (docs / "catalog.md").write_text("# Catalog\n", encoding="utf-8")
    (docs / "handbook.md").write_text("# Handbook\n", encoding="utf-8")
    (docs / "protocol.md").write_text(
        "# Protocol\n\n## Recipe details\n\nThis recipe has specific instructions.\n",
        encoding="utf-8",
    )
    service = KnowledgeBaseService(
        repo_root=tmp_path,
        document_specs=(
            _document_spec("notes", "Setup notes", "docs/notes.md"),
            _document_spec("catalog", "Recipe catalog", "docs/catalog.md"),
            _document_spec("handbook", "Recipe handbook", "docs/handbook.md"),
            _document_spec("protocol", "Protocol", "docs/protocol.md"),
        ),
    )

    result = service.search(KnowledgeBaseSearchRequest(query="recipe", limit=4))

    specific, catalog, handbook, body = result.hits
    assert specific.document.document_id == "protocol"
    assert specific.section.section_id == "recipe-details"
    assert specific.score > catalog.score
    assert catalog.document.document_id == "catalog"
    assert catalog.section is None
    assert handbook.document.document_id == "handbook"
    assert handbook.section is None
    assert body.document.document_id == "notes"
    assert body.section.section_id == "note-0"
    assert catalog.score == handbook.score == body.score


def test_biological_evidence_is_retrievable_with_primary_source_attribution():
    service = KnowledgeBaseService()
    document_id = "openhcs_biological_image_analysis_evidence"
    hits = service.search(
        KnowledgeBaseSearchRequest(
            query="biological image analysis evidence raw overlay", limit=10
        )
    )
    assert document_id in {hit.document.document_id for hit in hits.hits}

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id=document_id, max_chars=12_000
        )
    )
    assert document.errors == ()
    assert document.truncated is False
    assert "https://bioimagebook.github.io/" in document.content
    assert "https://doi.org/10.1371/journal.pbio.3002167" in document.content
    assert "https://doi.org/10.1038/s41592-023-01987-9" in document.content
    assert "benchmark-parity failure" in document.content
    assert "not copy Agentic-J course content" in document.content


def test_examplehuman_recipe_note_preserves_parity_scope_and_sources():
    service = KnowledgeBaseService()
    document_id = "openhcs_official30_examplehuman_nuclei_recipe_card"
    hits = service.search(
        KnowledgeBaseSearchRequest(query="ExampleHuman nuclei recipe parity", limit=10)
    )
    assert document_id in {hit.document.document_id for hit in hits.hits}

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(document_id=document_id)
    )
    assert document.errors == ()
    assert document.truncated is False
    assert "examplehuman-openhcs-python" in document.content
    assert "8–80 pixel diameter" in document.content
    assert "selected reference values" in document.content
    assert "New-assay biological raw/overlay QA: **not assessed**" in document.content
    assert "not observed ExampleHuman failures" in document.content

    repo_root = Path(__file__).resolve().parents[3]
    source = repo_root / (
        "benchmark/native_refs/official30_scoped_rows/"
        "ExampleHuman_ExampleHuman_wells_include_first1/"
        "native_cellprofiler_headless/ExampleHuman.cppipe"
    )
    assert "Typical diameter of objects, in pixel units (Min,Max):8,80" in (
        source.read_text(encoding="utf-8")
    )
    observations = repo_root / (
        "benchmark/results/official30_unified_value_comparison_20260916/"
        "observations.jsonl"
    )
    with observations.open(encoding="utf-8") as stream:
        row = next(
            json.loads(line) for line in stream if '"case_name": "ExampleHuman"' in line
        )
    assert row["equivalent"] is True
    assert row["difference_count"] == 0
    assert row["openhcs"]["provenance"]["submitted_pipeline_source_sha"] == (
        "29853227ae88"
    )


def test_knowledge_base_search_covers_domain_expert_onboarding_terms():
    service = KnowledgeBaseService()
    expected_documents_by_query = {
        "microscopy": "openhcs_domain_expert_onboarding",
        "getting started": "openhcs_domain_expert_onboarding",
        "plate well site channel": "openhcs_core_model",
        "segmentation fluorescence": "openhcs_domain_expert_onboarding",
        "plate layout": "openhcs_data_dimensions",
    }

    for query, expected_document_id in expected_documents_by_query.items():
        result = service.search(KnowledgeBaseSearchRequest(query=query, limit=10))
        document_ids = {hit.document.document_id for hit in result.hits}

        assert expected_document_id in document_ids


def test_knowledge_base_exposes_dimensionality_and_measurement_boundary():
    service = KnowledgeBaseService()

    for query in (
        "true 3D volumetric segmentation measurements",
        "which segmentation functions are plane local",
        "MeasureObjectSizeShape volume surface area Center Z",
    ):
        result = service.search(KnowledgeBaseSearchRequest(query=query, limit=10))
        assert "openhcs_dimensionality_and_measurements" in {
            hit.document.document_id for hit in result.hits
        }

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_dimensionality_and_measurements",
            max_chars=20_000,
        )
    )

    assert document.truncated is False
    assert "no global\n2D/3D switch" in document.content
    assert "CellProfiler-compatible ``Watershed``" in document.content
    assert "Plane-local labels are not stitched into volumetric objects" in (
        document.content
    )
    assert "``MeasureObjectIntensity``" in document.content
    assert "``MeasureObjectSizeShape``" in document.content
    assert "Official30 corpus includes a 3D monolayer pipeline" in document.content


def test_knowledge_base_retrieves_canonical_image_source_guide():
    service = KnowledgeBaseService()
    queries = (
        "how do I load CZI images",
        "open an OME-TIFF plate",
        "load OME-Zarr NGFF",
        "combine mixed image stores TIFF PNG",
        "assign named channels with source bindings",
        "interpret well site channel Z timepoint component metadata",
        "two callable channel indices but three physical channels streamed",
        "physical microscope channel number versus assembled stack position",
        "three source universe channels but two ordered step bindings",
        "MetaXpress inherit Hoechst MAP2 SMI312 nuclear index neurite index",
        "variable components versus group by channel stack assembly",
        "source binding subset versus previous step artifact provenance",
    )

    for query in queries:
        result = service.search(KnowledgeBaseSearchRequest(query=query, limit=10))
        assert "openhcs_image_sources" in {
            hit.document.document_id for hit in result.hits
        }

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_image_sources",
            max_chars=MAX_DOCUMENT_CHARS,
        )
    )

    assert document.truncated is False
    assert "PipelineConfig.source_bindings_config" in document.content
    assert "CZI" in document.content
    assert "OME-TIFF" in document.content
    assert "OME-Zarr" in document.content
    assert "Microscopy.Well" in document.content
    assert "Microscopy.Site" in document.content
    assert "Microscopy.Channel" in document.content
    assert "Microscopy.ZIndex" in document.content
    assert "Microscopy.Timepoint" in document.content
    assert "Binding positions are not microscope channel values" in document.content
    assert "full named physical" in document.content
    assert "inputs consumed by the nominal handler projection" in document.content
    assert "Seeing all three in the source workspace inventory is valid" in (
        document.content
    )
    assert "resolved ``FunctionStep.source_bindings``" in document.content
    assert "CompiledSourceBindingPlan.bindings" in document.content
    assert "zero-based position on that" in document.content
    assert "When viewer routes carry physical component identities" in document.content
    assert "they retain the declared values" in document.content
    assert "SMI312[channel=4]" in document.content
    assert "MAP2[channel=2]" in document.content
    assert "channel_index=0" in document.content
    assert "channel_index=1" in document.content
    assert "empty or broader plan means the per-step selection" in document.content
    assert "MAP2 channel 2 in the full source workspace" in document.content
    assert "not itself a leak" in document.content
    assert "step that selects MAP2" in document.content
    assert "payload_route_key" in document.content
    assert "simplest inherited full stack" in document.content
    normalized_content = " ".join(document.content.split())
    assert "omit ``FunctionStep.source_bindings``" in normalized_content
    assert "``nuclear_stain.channel_index=0``" in document.content
    assert "``cell_body.channel_index=1``" in document.content
    assert "``neurite_channel_index=2``" in document.content
    assert "legacy shared-signal subset" in document.content
    assert "``neurite_channel_index=0``" in document.content
    assert "``nuclear_stain.channel_index=1``" in document.content
    assert "not equivalent to MAP2-seeded analysis" in document.content
    assert (
        "``variable_components=[Microscopy.Channel]`` assembles the channel stack"
        in normalized_content
    )
    assert "compiler normalizes it to" in document.content
    assert "``Ungrouped``" in document.content
    assert "intentionally generic rather than a" in document.content
    assert "They do not reinterpret a previous step's output" in document.content
    assert "current artifact provenance" in document.content


def test_knowledge_base_search_covers_example_corpus_terms():
    service = KnowledgeBaseService()
    expected_documents_by_query = {
        "CellProfiler examples cppipe": "openhcs_example_corpus_map",
        "CellProfiler compatibility OpenHCS runtime official30": ("openhcs_core_model"),
        "runtime artifact sidecar source universe source binding": (
            "openhcs_core_model"
        ),
        "CellProfiler mental model OpenHCS translation": (
            "openhcs_domain_expert_onboarding"
        ),
        "CellProfiler Images Objects Measurements FunctionStep artifacts": (
            "openhcs_example_corpus_map"
        ),
        "native OpenHCS examples": "openhcs_example_corpus_map",
        "ExampleHuman ExampleFly BBBC021": "openhcs_example_corpus_map",
        "official30 native CellProfiler reference": "openhcs_example_corpus_map",
        "official30 benchmark recipe": "openhcs_official30_benchmark_recipes",
        "30 benchmark pipeline recipes": "openhcs_official30_benchmark_recipes",
        "recipe": "openhcs_official30_benchmark_recipes",
        "benchmark pipelines preset pipelines": "openhcs_example_corpus_map",
        "complete examples FunctionStep dictionary GPU zarr": (
            "openhcs_complete_examples"
        ),
        "production examples cell analysis neurite tracing": (
            "openhcs_complete_examples"
        ),
    }

    for query, expected_document_id in expected_documents_by_query.items():
        result = service.search(KnowledgeBaseSearchRequest(query=query, limit=10))
        document_ids = {hit.document.document_id for hit in result.hits}

        assert expected_document_id in document_ids


def test_example_corpus_document_points_to_live_plate_inspection_tools():
    service = KnowledgeBaseService()

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_example_corpus_map",
            section_id="live-data-inspection",
            max_chars=8_000,
        )
    )

    assert document.selected_section_id == "live-data-inspection"
    assert "Live Data Inspection" in document.content
    assert "inspect-plate" in document.content
    assert "query-plate-files" in document.content
    assert "selected-plate-images" in document.content
    assert "selected-plate-files" in document.content
    assert "Until that tool exists" not in document.content


def test_example_corpus_document_exposes_native_python_source():
    service = KnowledgeBaseService()

    index = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_example_corpus_map",
            section_id="native-example-source-index",
            max_chars=12_000,
        )
    )
    source = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_example_corpus_map",
            section_id="openhcs-processing-presets-mfd-specs-py",
            max_chars=40_000,
        )
    )

    assert index.selected_section_id == "native-example-source-index"
    assert "Generated from the Python paths declared" in index.content
    assert "openhcs/processing/presets/mfd_specs.py" in index.content
    assert "openhcs/processing/presets/pipelines/10x_mfd_crop_analyze.py" in (
        index.content
    )
    assert "benchmark/pipelines/" not in index.content
    assert "openhcs/debug/example_export.py" not in index.content
    assert source.selected_section_id == ("openhcs-processing-presets-mfd-specs-py")
    assert "Source path: openhcs/processing/presets/mfd_specs.py" in source.content
    assert ".. code-block:: python" in source.content
    assert "from openhcs.core.steps.function_step import FunctionStep" in (
        source.content
    )
    assert "class MfdPresetDefinition" in source.content
    assert "def build_mfd_preset" in source.content


@pytest.mark.parametrize("installed", (False, True))
def test_native_examples_use_original_python_root_without_copying_sources(
    tmp_path, monkeypatch, installed
):
    source_root = tmp_path / "site-packages"
    packaged_root = source_root / "openhcs" / "agent" / "resources" / "knowledge"
    monkeypatch.setattr(knowledge_manifest, "source_checkout_root", lambda: source_root)
    monkeypatch.setattr(
        knowledge_manifest, "packaged_knowledge_base_root", lambda: packaged_root
    )
    knowledge_root = packaged_root if installed else tmp_path / "explicit-checkout"
    python_root = source_root if installed else knowledge_root
    reference = "openhcs/preset.py"
    source = python_root / reference
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text(
        "raise RuntimeError('Source must never execute')\n", encoding="utf-8"
    )
    document = knowledge_root / "docs/examples.rst"
    document.parent.mkdir(parents=True)
    document.write_text(
        "Examples\n========\n\nNative OpenHCS Examples\n"
        "-----------------------\n\n``openhcs/preset.py``\n",
        encoding="utf-8",
    )
    service = KnowledgeBaseService(
        repo_root=knowledge_root,
        document_specs=(
            _document_spec(
                document_id="openhcs_example_corpus_map",
                title="Examples",
                source_path="docs/examples.rst",
            ),
        ),
    )

    result = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_example_corpus_map",
            section_id="openhcs-preset-py",
        )
    )

    assert not result.errors
    assert "Source must never execute" in result.content
    assert knowledge_manifest.python_source_root(knowledge_root) == python_root
    if installed:
        assert not (knowledge_root / reference).exists()


def test_explicit_knowledge_root_does_not_fall_back_to_installed_examples(
    tmp_path, monkeypatch
):
    source_root = tmp_path / "site-packages"
    source = source_root / "openhcs/preset.py"
    source.parent.mkdir(parents=True)
    source.write_text("INSTALLED_ONLY = True\n", encoding="utf-8")
    monkeypatch.setattr(knowledge_manifest, "source_checkout_root", lambda: source_root)
    explicit_root = tmp_path / "explicit-checkout"
    explicit_root.mkdir()
    lines = (
        "Native OpenHCS Examples",
        "-----------------------",
        "",
        "``openhcs/preset.py``",
    )

    assert (
        KnowledgeBaseService._native_example_source_projection_lines(
            lines, explicit_root
        )
        == ()
    )


def test_knowledge_base_search_covers_native_python_source():
    service = KnowledgeBaseService()

    result = service.search(
        KnowledgeBaseSearchRequest(
            query="MfdPresetDefinition build_mfd_preset FunctionStep",
            limit=5,
        )
    )

    assert any(
        hit.document.document_id == "openhcs_example_corpus_map"
        and hit.section is not None
        and hit.section.section_id == "openhcs-processing-presets-mfd-specs-py"
        for hit in result.hits
    )


def test_official30_recipe_document_renders_generated_case_index():
    service = KnowledgeBaseService()

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_official30_benchmark_recipes",
            max_chars=6_000,
        )
    )

    assert "Recipe count: 30" in document.content
    assert (
        "1. ExampleColocalization: dataset=ExampleColocalization "
        "cppipe=ExampleColocalization/ExampleColocalization.cppipe"
    ) in document.content
    assert (
        "30. cp_tutorial_translocation_start: dataset=CellProfiler_tutorials"
    ) in document.content
    assert "Module Usage Index" in document.content
    assert "Default source-schema selection" not in document.content
    assert "Raw manifest:" not in document.content
    assert len(document.sections) == 63
    assert any(section.section_id == "examplehuman" for section in document.sections)
    assert any(
        section.section_id == "examplehuman-openhcs-python"
        for section in document.sections
    )
    assert any(
        section.section_id == "module-usage-index" for section in document.sections
    )


def test_official30_recipe_document_supports_case_sections():
    service = KnowledgeBaseService()

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_official30_benchmark_recipes",
            section_id="examplehuman",
            max_chars=2_000,
        )
    )

    assert document.selected_section_id == "examplehuman"
    assert "ExampleHuman" in document.content
    assert "dataset_id: ExampleHuman" in document.content
    assert "dataset_path: ExampleHuman/images" in document.content
    assert "cppipe_path: ExampleHuman/ExampleHuman.cppipe" in document.content
    assert "modules: Images, Metadata, NamesAndTypes, Groups" in document.content
    assert "IdentifyPrimaryObjects" in document.content
    assert "MeasureObjectIntensity" in document.content
    assert "resolved_cppipe_path:" in document.content
    assert "ExampleFly" not in document.content


def test_official30_recipe_document_supports_module_usage_section():
    service = KnowledgeBaseService()

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_official30_benchmark_recipes",
            section_id="module-usage-index",
            max_chars=10_000,
        )
    )

    assert document.selected_section_id == "module-usage-index"
    assert "Module Usage Index" in document.content
    assert "ExampleTrackObjects:" in document.content
    assert "TrackObjects" in document.content
    assert "IdentifyPrimaryObjects" in document.content
    assert "MeasureObjectIntensity" in document.content


def test_knowledge_base_search_covers_official30_case_sections():
    service = KnowledgeBaseService()

    result = service.search(
        KnowledgeBaseSearchRequest(
            query="ExampleHuman cppipe",
            limit=5,
        )
    )

    assert any(
        hit.document.document_id == "openhcs_official30_benchmark_recipes"
        and hit.section is not None
        and hit.section.section_id == "examplehuman"
        for hit in result.hits
    )


def test_knowledge_base_search_covers_official30_module_usage():
    service = KnowledgeBaseService()

    result = service.search(
        KnowledgeBaseSearchRequest(
            query="IdentifyPrimaryObjects MeasureObjectIntensity TrackObjects",
            limit=5,
        )
    )

    assert any(
        hit.document.document_id == "openhcs_official30_benchmark_recipes"
        and hit.section is not None
        and hit.section.section_id == "module-usage-index"
        for hit in result.hits
    )


def test_knowledge_base_search_handles_broad_biology_workflow_query():
    service = KnowledgeBaseService()

    result = service.search(
        KnowledgeBaseSearchRequest(
            query=(
                "I have fluorescence plate images. Segment nuclei, expand to "
                "cells, measure cell intensity, and maybe colocalization."
            ),
            limit=5,
        )
    )

    assert result.hits
    document_ids = {hit.document.document_id for hit in result.hits}
    assert "openhcs_domain_expert_onboarding" in document_ids
    assert "openhcs_for_biologists_intro" in document_ids
    assert any(
        {"fluorescence", "plate", "segment", "nuclei", "cell", "intensity"}
        & set(hit.matched_terms)
        for hit in result.hits
    )
    assert all(hit.score > 0 for hit in result.hits)


def test_knowledge_base_search_covers_technical_operator_terms():
    service = KnowledgeBaseService()
    expected_documents_by_query = {
        "what is openhcs core model": "openhcs_core_model",
        "compiler runtime FunctionStep ObjectState code documents": (
            "openhcs_core_model"
        ),
        "UI code interconversion revision tokens": ("openhcs_code_ui_interconversion"),
        "GlobalPipelineConfig registered step config": (
            "openhcs_configuration_reference"
        ),
        "ObjectState semantics": "openhcs_code_ui_interconversion",
        "MaterializationSpec writer": "openhcs_artifact_contract_system",
        "ReadPipelineStart input_source": "openhcs_architecture_quick_start",
        "how to add custom functions": "openhcs_custom_functions",
        "inspect in Napari": "openhcs_viewer_management",
    }

    for query, expected_document_id in expected_documents_by_query.items():
        result = service.search(KnowledgeBaseSearchRequest(query=query, limit=10))
        document_ids = {hit.document.document_id for hit in result.hits}

        assert expected_document_id in document_ids


def test_knowledge_base_exposes_preprocessing_decision_guidance():
    service = KnowledgeBaseService()

    result = service.search(
        KnowledgeBaseSearchRequest(
            query="preprocessing method selection validation",
            limit=10,
        )
    )
    document_ids = {hit.document.document_id for hit in result.hits}
    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="openhcs_function_library",
            max_chars=20_000,
        )
    )

    assert "openhcs_function_library" in document_ids
    assert document.document is not None
    assert document.truncated is False
    normalized_content = " ".join(document.content.split())
    assert "Choosing preprocessing" in normalized_content
    assert "Per-plane normalization" in normalized_content
    assert "Local top-hat subtraction and global flat-field correction" in (
        normalized_content
    )
    assert "OpenHCS can expose and execute these checks" in normalized_content


def test_knowledge_base_unknown_document_returns_structured_error():
    service = KnowledgeBaseService()

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(document_id="missing_document")
    )

    assert document.document is None
    assert document.errors[0].code == "knowledge_document_unknown"


def test_knowledge_base_accepts_explicit_custom_document_root(tmp_path):
    active_root = tmp_path / "active"
    doc_path = active_root / "docs" / "kb.md"
    doc_path.parent.mkdir(parents=True)
    doc_path.write_text("# Active KB\n\nCurrent checkout docs.\n", encoding="utf-8")
    specs = (
        _document_spec(
            document_id="active_kb",
            title="Active KB",
            source_path="docs/kb.md",
        ),
    )
    service = KnowledgeBaseService(
        repo_root=active_root,
        document_specs=specs,
    )
    catalog = service.list_documents()

    assert catalog.documents[0].document_id == "active_kb"
    assert catalog.documents[0].section_count == 1
    assert catalog.warnings == ()


def test_default_knowledge_root_uses_packaged_projection_without_checkout_docs(
    tmp_path,
    monkeypatch,
):
    source_root = tmp_path / "site-packages"
    packaged_root = source_root / "openhcs" / "agent" / "resources" / "knowledge"
    packaged_manifest = (
        packaged_root / knowledge_manifest.DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH
    )
    packaged_manifest.parent.mkdir(parents=True)
    packaged_manifest.write_text('{"documents": []}\n', encoding="utf-8")
    monkeypatch.setattr(
        knowledge_manifest,
        "source_checkout_root",
        lambda: source_root,
    )
    monkeypatch.setattr(
        knowledge_manifest,
        "packaged_knowledge_base_root",
        lambda: packaged_root,
    )

    assert knowledge_manifest.default_repo_root() == packaged_root
    assert knowledge_manifest.default_knowledge_base_manifest_path() == (
        packaged_manifest
    )


def test_knowledge_base_accepts_explicit_packaged_document_root(
    tmp_path,
    monkeypatch,
):
    install_root = tmp_path / "site-packages"
    packaged_root = install_root / "openhcs" / "agent" / "resources" / "knowledge"
    document_path = packaged_root / "docs" / "kb.md"
    document_path.parent.mkdir(parents=True)
    document_path.write_text("# Packaged KB\n\nInstalled docs.\n", encoding="utf-8")
    monkeypatch.setattr(
        knowledge_base_service_module,
        "default_repo_root",
        lambda: packaged_root,
    )
    service = KnowledgeBaseService(
        document_specs=(
            _document_spec(
                document_id="packaged_kb",
                title="Packaged KB",
                source_path="docs/kb.md",
            ),
        ),
    )
    catalog = service.list_documents()

    assert catalog.documents[0].document_id == "packaged_kb"
    assert catalog.warnings == ()


@pytest.mark.parametrize("include_install_root", [False, True])
def test_packaged_knowledge_remains_available_with_explicit_data_roots(
    tmp_path,
    monkeypatch,
    include_install_root,
):
    packaged_root = (
        tmp_path / "site-packages" / "openhcs" / "agent" / "resources" / "knowledge"
    )
    document_path = packaged_root / "docs" / "kb.md"
    document_path.parent.mkdir(parents=True)
    document_path.write_text("# Packaged KB\n\nInstalled docs.\n", encoding="utf-8")
    source_root = tmp_path / "site-packages"
    monkeypatch.setattr(
        knowledge_manifest,
        "source_checkout_root",
        lambda: source_root,
    )
    monkeypatch.setattr(
        knowledge_manifest,
        "packaged_knowledge_base_root",
        lambda: packaged_root,
    )
    spec = _document_spec("packaged_kb", "Packaged KB", "docs/kb.md")
    manifest_path = (
        packaged_root / knowledge_manifest.DEFAULT_KNOWLEDGE_BASE_MANIFEST_PATH
    )
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_text(
        json.dumps({"documents": [to_jsonable(spec.document)]}), encoding="utf-8"
    )
    # Read this fixture's canonical manifest without retaining its specs in the
    # process-global cache after monkeypatch restores the real installation.
    monkeypatch.setattr(
        knowledge_base_service_module,
        "default_document_specs",
        knowledge_base_service_module.default_document_specs.__wrapped__,
    )
    tenant_root = tmp_path / "tenant"
    tenant_root.mkdir()
    policy = AgentPathPolicy.with_roots(
        readable_roots=(
            (tenant_root, source_root) if include_install_root else (tenant_root,)
        ),
        writable_roots=(tenant_root,),
    )

    context = OpenHCSAgentContext(path_policy=policy)
    catalog = context.knowledge_base_service.list_documents()
    assert catalog.documents[0].document_id == "packaged_kb"
    assert catalog.warnings == ()
    assert knowledge_manifest.default_repo_root() == packaged_root
    assert knowledge_manifest.python_source_root(packaged_root) == source_root
    assert knowledge_manifest.knowledge_base_source_paths_from_manifest() == (
        manifest_path,
        document_path,
    )
    if not include_install_root:
        with pytest.raises(AgentPathPolicyError, match="outside allowed roots"):
            policy.assert_readable(document_path)


def test_explicit_custom_knowledge_root_does_not_select_another_checkout(
    tmp_path, monkeypatch
):
    checkout_root = tmp_path / "other-checkout"
    outside_document = (
        checkout_root / "docs/source/guide_for_biologists/domain_expert_onboarding.rst"
    )
    outside_document.parent.mkdir(parents=True)
    outside_document.write_text("Other checkout\n==============\n", encoding="utf-8")
    monkeypatch.setattr(
        knowledge_base_service_module, "default_repo_root", lambda: checkout_root
    )
    active_root = tmp_path / "active"
    active_root.mkdir()
    specs = (
        _document_spec(
            document_id="installed_only",
            title="Installed Only",
            source_path="docs/source/guide_for_biologists/domain_expert_onboarding.rst",
        ),
    )

    service = KnowledgeBaseService(
        repo_root=active_root,
        document_specs=specs,
    )
    catalog = service.list_documents()

    assert catalog.documents == ()
    assert catalog.warnings[0].code == "knowledge_document_missing"
    assert catalog.warnings[0].hint == (
        "docs/source/guide_for_biologists/domain_expert_onboarding.rst"
    )


def test_context_knowledge_resources_do_not_expand_scientific_file_permissions(
    tmp_path,
):
    data_root = tmp_path / "development"
    data_root.mkdir()
    private_trial = tmp_path / "private-trial" / "labels.json"
    private_trial.parent.mkdir()
    private_trial.write_text("{}", encoding="utf-8")
    policy = AgentPathPolicy.with_roots(
        readable_roots=(data_root,), writable_roots=(data_root,)
    )
    context = OpenHCSAgentContext(path_policy=policy)
    catalog = context.knowledge_base_service.list_documents()
    specs = knowledge_base_service_module.default_document_specs()
    assert len(catalog.documents) == len(specs)
    assert catalog.warnings == ()
    source_paths = knowledge_manifest.knowledge_base_source_paths_from_manifest()
    assert len(source_paths) > len(catalog.documents) + 1
    assert any(path.suffix == ".cppipe" for path in source_paths)
    assert all(path.is_file() for path in source_paths)
    for document_id in ("openhcs_source_model", "openhcs_artifact_contract_system"):
        result = context.knowledge_base_service.get_document(
            KnowledgeBaseDocumentRequest.from_fields(document_id=document_id)
        )
        assert result.document is not None
        assert result.content
        assert result.errors == ()
        document_path = context.knowledge_base_service.document_source_path(
            result.document
        )
        with pytest.raises(AgentPathPolicyError, match="outside allowed roots"):
            policy.assert_readable(document_path)
    with pytest.raises(AgentPathPolicyError, match="outside allowed roots"):
        policy.assert_readable(private_trial)
    assert policy.readable_roots.roots == (data_root,)
    assert policy.writable_roots.roots == (data_root,)


def test_knowledge_base_reports_missing_allowlisted_documents(tmp_path):
    existing_doc = tmp_path / "docs" / "present.md"
    existing_doc.parent.mkdir(parents=True)
    existing_doc.write_text("# Present\n", encoding="utf-8")
    specs = (
        _document_spec("present", "Present", "docs/present.md"),
        _document_spec("missing", "Missing", "docs/missing.md"),
    )
    service = KnowledgeBaseService(repo_root=tmp_path, document_specs=specs)

    catalog = service.list_documents()
    search = service.search(KnowledgeBaseSearchRequest(query="Present"))
    missing = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(document_id="missing")
    )

    assert [document.document_id for document in catalog.documents] == ["present"]
    assert catalog.warnings[0].code == "knowledge_document_missing"
    assert catalog.warnings[0].hint == "docs/missing.md"
    assert search.warnings[0].code == "knowledge_document_missing"
    assert missing.errors[0].path == "docs/missing.md"


def test_knowledge_base_rejects_parallel_document_source_authorities(tmp_path):
    specs = (
        _document_spec("canonical", "Canonical", "docs/architecture.rst"),
        _document_spec("compatibility", "Compatibility", "docs/architecture.rst"),
    )

    with pytest.raises(ValueError, match="Duplicate knowledge-base document source"):
        KnowledgeBaseService(repo_root=tmp_path, document_specs=specs)


def test_knowledge_base_parent_section_includes_child_sections(tmp_path):
    doc_path = tmp_path / "docs" / "hierarchy.md"
    doc_path.parent.mkdir(parents=True)
    doc_path.write_text(
        "# Root\n\n## Parent\nParent body.\n\n### Child\nChild body.\n\n## Next\nNext body.\n",
        encoding="utf-8",
    )
    service = KnowledgeBaseService(
        repo_root=tmp_path,
        document_specs=(_document_spec("hierarchy", "Hierarchy", "docs/hierarchy.md"),),
    )

    document = service.get_document(
        KnowledgeBaseDocumentRequest.from_fields(
            document_id="hierarchy",
            section_id="parent",
        )
    )

    assert "### Child" in document.content
    assert "Child body." in document.content
    assert "## Next" not in document.content


def _document_spec(
    document_id: str,
    title: str,
    source_path: str,
) -> KnowledgeBaseDocumentSpec:
    return KnowledgeBaseDocumentSpec(
        KnowledgeBaseDocumentSummary(
            document_id=document_id,
            title=title,
            summary=f"{title} summary.",
            source_path=source_path,
            tags=("test",),
            section_count=0,
        )
    )

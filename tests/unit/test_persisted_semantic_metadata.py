"""Persisted semantic image metadata across source-projection replay."""

import json
import os
import subprocess
import sys
from collections.abc import Mapping
from pathlib import Path

import openhcs
import numpy as np
import pytest
from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.payload.runtime_image_values import (
    ImageMetadataPayload,
    ImagePayloadMetadata,
)
from openhcs.core.source.source_binding_selection import SourcePatternResolutionContext
from openhcs.core.source.source_image_provenance import (
    SourceImageProvenance,
    SourceImageProvenancePlanes,
)
from openhcs.core.source.source_projection import (
    OpenHCSPlaneAddress,
    SourceArtifactProjection,
    SourcePlaneProjection,
    SourceProjectionMetadataSerializer,
    SourceProjectionSet,
)
from openhcs.core.source.source_workspace_projection import (
    VirtualWorkspacePathLookup,
    VirtualWorkspaceSourceProjection,
)
from openhcs.core.io.virtual_workspace_metadata import VirtualWorkspaceSourceProjectionEntries
from openhcs.core.dataset_sources.source_schema import SourceSchemaFilenameParser
from python_introspect import to_jsonable
from openhcs.domains.microscopy.axes import Microscopy

VIRTUAL_PATH = "A01_s001_w1_z001_t001.tif"


def _collapsed_metadata() -> ImagePayloadMetadata:
    return ImagePayloadMetadata(
        source_provenance=SourceImageProvenance(
            source_component_metadata={
                "well": "A01",
                "channel": "1",
                "z_index": "1",
                "timepoint": "1",
            },
            source_image_provenance_planes=SourceImageProvenancePlanes.from_contributor_components(
                paths=("/source/site-1.tif", "/source/site-2.tif"),
                component_metadata=({"site": "1"}, {"site": "2"}),
            ),
        ),
        source_dtype="uint16",
    )


def _projection(
    image_metadata: ImagePayloadMetadata | None,
    source_metadata: Mapping[str, object] | None = None,
) -> SourcePlaneProjection:
    return SourcePlaneProjection(
        address=OpenHCSPlaneAddress(((Microscopy.Well, "A01"), (Microscopy.Site, 1), (Microscopy.Channel, 1), (Microscopy.ZIndex, 1), (Microscopy.Timepoint, 1))),
        ref=SourcePixelRef("disk", VIRTUAL_PATH),
        image_metadata=image_metadata,
        source_metadata={} if source_metadata is None else source_metadata,
    )


def _serialized_metadata(
    image_metadata: ImagePayloadMetadata | None,
    source_metadata: Mapping[str, object] | None = None,
) -> dict[str, object]:
    projection_set = SourceProjectionSet(
        (_projection(image_metadata, source_metadata),)
    )
    subdirectory = projection_set.metadata_dict(
        parser=SourceSchemaFilenameParser(),
        microscope_handler_name="openhcs",
        source_filename_parser_name="SourceSchemaFilenameParser",
        grid_dimensions=[1, 1],
        pixel_size=1.0,
    )
    return json.loads(json.dumps({"subdirectories": {".": subdirectory}}))


def _resolve_persisted_nested_metadata_in_spawned_runtime(
    document: dict[str, object],
) -> dict[str, object]:
    """Exercise the worker's normalized metadata-to-selector path."""

    projection = VirtualWorkspaceSourceProjection.from_openhcs_metadata(
        Path("/plate"), document
    )
    selection_context = SourcePatternResolutionContext.from_sources(
        parser=SourceSchemaFilenameParser(),
        source_paths_by_virtual_path={VIRTUAL_PATH: VIRTUAL_PATH},
        source_metadata_by_path=projection.source_metadata_by_path,
    )
    metadata = selection_context.metadata_for_path(VIRTUAL_PATH)
    if metadata is None:
        raise AssertionError("Persisted source metadata was not resolved.")
    nested = metadata["source_tile_geometry"]
    if not isinstance(nested, Mapping):
        raise TypeError("Nested source metadata lost its mapping contract.")
    return dict(nested)


def test_image_payload_metadata_codec_preserves_collapsed_contributors() -> None:
    metadata = _collapsed_metadata()

    restored = ImagePayloadMetadata.from_mapping(to_jsonable(metadata))

    assert restored == metadata
    assert "site" not in restored.source_component_metadata
    assert len(restored.source_provenance.represented_source_identities) == 2


def test_source_projection_serialization_decodes_typed_image_metadata() -> None:
    document = _serialized_metadata(_collapsed_metadata())
    projection = VirtualWorkspaceSourceProjection.from_openhcs_metadata(
        Path("/plate"), document
    ).require_source_projection_for(
        VirtualWorkspacePathLookup.from_paths(VIRTUAL_PATH, VIRTUAL_PATH)
    )

    assert projection.address.value_for(Microscopy.Site) == "1"
    assert projection.image_metadata == _collapsed_metadata()


def test_publication_retains_typed_provenance_and_exact_wire_document() -> None:
    subdirectory = _serialized_metadata(_collapsed_metadata())["subdirectories"]["."]
    original = json.dumps(subdirectory)
    typed = VirtualWorkspaceSourceProjectionEntries.from_subdirectory(subdirectory)
    retained = typed.publish_into_subdirectory(
        subdirectory, saved_image_paths=(VIRTUAL_PATH,), reconcile_directory=".",
        accepted_entries=typed,
    )

    assert retained.entries[VIRTUAL_PATH].image_metadata == _collapsed_metadata()
    assert json.dumps(subdirectory) == original


def test_retained_corrupt_provenance_fails_at_admission() -> None:
    subdirectory = _serialized_metadata(_collapsed_metadata())["subdirectories"]["."]
    subdirectory["source_projection"][0]["image_metadata"]["source_provenance"][
        "source_image_provenance_planes"
    ]["planes"][0]["undeclared_field"] = "corrupt"
    with pytest.raises(ValueError, match="Unknown provenance plane fields"):
        VirtualWorkspaceSourceProjectionEntries.from_subdirectory(subdirectory)


def test_image_artifact_projection_round_trips_typed_pixel_metadata() -> None:
    metadata = ImagePayloadMetadata(
        source_component_metadata={
            "well": "A01",
            "site": "1",
            "channel": "2",
            "z_index": "1",
            "timepoint": "1",
        },
        source_dtype="uint8",
    )
    projection = SourceArtifactProjection(
        address=OpenHCSPlaneAddress(((Microscopy.Well, "A01"), (Microscopy.Site, 1), (Microscopy.Channel, 2), (Microscopy.ZIndex, 1), (Microscopy.Timepoint, 1))),
        ref=SourcePixelRef("disk", "analysis/A01_candidate.checkpoint.tif"),
        source_alias="neurite_candidate_mask",
        artifact_kind=ImageArtifactType,
        source_metadata=metadata.source_component_metadata,
        image_metadata=metadata,
    )
    virtual_path = "analysis/A01_candidate.checkpoint.tif"
    projection_set = SourceProjectionSet((projection,))
    subdirectory = SourceProjectionMetadataSerializer(
        SourceSchemaFilenameParser()
    ).metadata_dict(
        projection_set,
        microscope_handler_name="openhcs",
        source_filename_parser_name="SourceSchemaFilenameParser",
        grid_dimensions=[1, 1],
        pixel_size=1.0,
        projection_paths=((projection, virtual_path),),
    )
    document = json.loads(json.dumps({"subdirectories": {"analysis": subdirectory}}))

    restored = VirtualWorkspaceSourceProjection.from_openhcs_metadata(
        Path("/plate"), document
    ).require_source_projection_for(
        VirtualWorkspacePathLookup.from_paths(virtual_path, virtual_path)
    )

    assert restored.source_alias == "neurite_candidate_mask"
    assert restored.artifact_kind is ImageArtifactType
    assert restored.image_metadata == metadata


def test_legacy_projection_replay_uses_complete_top_level_source_metadata() -> None:
    document = _serialized_metadata(None)
    workspace = VirtualWorkspaceSourceProjection.from_openhcs_metadata(
        Path("/plate"), document
    )
    payload = ImageMetadataPayload(
        np.zeros((3, 4), dtype=np.uint16),
        ImagePayloadMetadata(source_path="/loaded/legacy.tif"),
    )

    projected = workspace.project_unbound_payload(
        VirtualWorkspacePathLookup.from_paths(VIRTUAL_PATH, VIRTUAL_PATH), payload
    )

    assert projected.metadata.source_component_metadata["site"] == "1"


def test_site_collapsed_serialize_read_project_roundtrip_keeps_semantics() -> None:
    document = _serialized_metadata(_collapsed_metadata())
    subdirectory = document["subdirectories"]["."]
    assert subdirectory["source_metadata"][VIRTUAL_PATH]["site"] == "1"
    workspace = VirtualWorkspaceSourceProjection.from_openhcs_metadata(
        Path("/plate"), document
    )
    payload = ImageMetadataPayload(
        np.zeros((3, 4), dtype=np.uint16),
        ImagePayloadMetadata(
            source_path="/loaded/mosaic.tif",
            source_component_metadata={
                "well": "A01",
                "site": "1",
                "channel": "1",
                "z_index": "1",
                "timepoint": "1",
            },
        ),
    )

    projected = workspace.project_unbound_payload(
        VirtualWorkspacePathLookup.from_paths(VIRTUAL_PATH, VIRTUAL_PATH), payload
    )
    metadata = projected.metadata

    assert dict(metadata.source_component_metadata) == {
        "well": "A01",
        "channel": "1",
        "z_index": "1",
        "timepoint": "1",
    }
    contributors = metadata.source_provenance.represented_source_identities
    assert tuple(
        contributor.component_metadata["site"] for contributor in contributors
    ) == ("1", "2")
    assert (
        workspace.require_source_projection_for(
            VirtualWorkspacePathLookup.from_paths(VIRTUAL_PATH, VIRTUAL_PATH)
        ).address.value_for(Microscopy.Site)
        == "1"
    )


def test_persisted_nested_source_metadata_matches_in_spawned_runtime(
    tmp_path: Path,
) -> None:
    tile_geometry = {
        "x_pixels": -921.5,
        "y_pixels": 17.25,
        "row": 0,
        "column": 1,
        "width_pixels": 1024,
        "height_pixels": 1024,
    }
    document = _serialized_metadata(
        None,
        source_metadata={"source_tile_geometry": tile_geometry},
    )

    script = "\n".join(
        (
            "import json, sys",
            "from collections.abc import Mapping",
            "from pathlib import Path",
            "from openhcs.core.dataset_sources.source_schema import SourceSchemaFilenameParser",
            "from openhcs.core.source.source_binding_selection import SourcePatternResolutionContext",
            "from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection",
            "document = json.loads(sys.argv[1])",
            "virtual_path = sys.argv[2]",
            "projection = VirtualWorkspaceSourceProjection.from_openhcs_metadata(Path('/plate'), document)",
            "ctx = SourcePatternResolutionContext.from_sources(",
            "    parser=SourceSchemaFilenameParser(),",
            "    source_paths_by_virtual_path={virtual_path: virtual_path},",
            "    source_metadata_by_path=projection.source_metadata_by_path,",
            ")",
            "metadata = ctx.metadata_for_path(virtual_path)",
            "assert metadata is not None",
            "nested = metadata['source_tile_geometry']",
            "assert isinstance(nested, Mapping)",
            "print(json.dumps(dict(nested)))",
        )
    )
    import_root = str(Path(openhcs.__file__).resolve().parents[1])
    completed = subprocess.run(
        [sys.executable, "-c", script, json.dumps(document), VIRTUAL_PATH],
        cwd=tmp_path,
        env={
            **os.environ,
            "PYTHONPATH": os.pathsep.join(
                filter(None, (import_root, os.environ.get("PYTHONPATH")))
            ),
        },
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    resolved = json.loads(completed.stdout.strip().splitlines()[-1])

    assert resolved == tile_geometry

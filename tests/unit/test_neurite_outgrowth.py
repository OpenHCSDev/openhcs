from collections import defaultdict
from dataclasses import dataclass, fields, replace
from inspect import signature

import numpy as np
import pytest
import tifffile
from polystore.disk import DiskStorageBackend
from polystore.filemanager import FileManager
from scipy import ndimage as ndi
from skimage.draw import disk, line

from openhcs.core.artifacts.sidecars import QaCheckpoint
from openhcs.core.artifacts.streaming import OnDemandStreaming
from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    SpatialGraphArtifactType,
)
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelVariantData,
    object_label_dense_array,
)
from openhcs.core.measurements.runtime_spatial_graph import SpatialGraph
from openhcs.core.source.source_metadata import SourceVoxelSpacing, SourceVoxelSpacingUnit
from openhcs.processing.backends.analysis.neurite_outgrowth import (
    CELLPROFILER_NEURITE_ENGINE_PROFILE,
    NEURITE_OBJECT_LABEL_MATERIALIZATION,
    MetaXpressCellBodySettings,
    MetaXpressNuclearSettings,
    MetaXpressOutgrowthSettings,
    PixelCellBodySettings,
    PixelNuclearSettings,
    PixelOutgrowthSettings,
    PixelCellProfilerNeuriteEngineProfile,
    NeuriteAdmissionPlanes,
    NeuriteOwnershipPlanes,
    NeuriteAdmissionResult,
    NeuriteIllumination,
    NeuriteTopologyClass,
    _adopt_secondary_owned_path_segments,
    _analyze_owned_topology,
    _analyze_topology,
    _build_neurite_morphology_graph,
    _cell_body_contract_candidates,
    _derive_signal_cell_bodies,
    _expand_skeleton_ownership,
    _identify_cell_bodies_cellprofiler,
    _identify_neurites_cellprofiler,
    _physically_soma_rooted_owner_mask,
    _propagate_neurite_owner_regions,
    _repair_signal_supported_skeleton,
    _render_owned_skeleton,
    _seeded_candidate_components,
    _TopologyResult,
    _ResolvedCrossing,
    _empty_topology,
    count_neuronal_cell_bodies_metaxpress,
    neurite_outgrowth_metaxpress,
    neurite_outgrowth_metaxpress_pixels,
)
from openhcs.core.materialization.core import MaterializationSpec, materialize
from openhcs.core.materialization.options import ImageFileOptions, ROIOptions, SpatialGraphROIOptions, SWCOptions
from openhcs.processing.backends.cellprofiler.primary_object_diagnostics import (
    PrimaryObjectDiagnosticPlanes,
)
from tests.materialization_plans import output_plan as materialization_output_plan
from openhcs.core.artifacts.plans import MAIN_FLOW


def _declared_shaft_admission(response, mask=None):
    support = response > 0 if mask is None else mask
    return NeuriteAdmissionResult(
        mask=support,
        planes=NeuriteAdmissionPlanes(
            response, support, support, response, response > 0, response,
        ),
        outgrowth_width_px=2.0,
    )


def _implementation():
    return CallableContract.from_callable(
        neurite_outgrowth_metaxpress
    ).resolve_raw_runtime_callable()


def _cell_body_count_implementation():
    return CallableContract.from_callable(
        count_neuronal_cell_bodies_metaxpress
    ).resolve_raw_runtime_callable()


@pytest.mark.parametrize("seed_factor", [None, 1.2])
def test_admission_exports_the_original_independent_gates(seed_factor):
    image = _draw_fluorescent_neuron(branched=True)[0]
    settings = MetaXpressOutgrowthSettings(
        maximum_width=3, intensity_above_local_background=100,
        candidate_hysteresis_seed_correction_factor=seed_factor,
    )
    result = _identify_neurites_cellprofiler(
        image, _cell_body_settings(), settings, 1.0, bright_objects=True
    )
    assert isinstance(result, NeuriteAdmissionResult)
    planes = result.planes
    assert result.response is planes.local_response
    np.testing.assert_array_equal(
        planes.local_support, planes.local_response >= 100
    )
    np.testing.assert_array_equal(
        result.mask, planes.retained_support & planes.local_support
    )
    assert np.all(planes.retained_support <= planes.threshold_support)
    if seed_factor is None:
        assert planes.retained_support is planes.threshold_support
    assert np.issubdtype(planes.enhanced_response.dtype, np.floating)
    assert np.issubdtype(planes.local_response.dtype, np.floating)
    for output, field in zip(planes.selected_outputs(2), fields(planes), strict=True):
        original = getattr(planes, field.name)
        assert np.shares_memory(output.data, original)
        np.testing.assert_array_equal(output.data[0], original)
        assert output.source_indices == (2,)


@pytest.mark.parametrize("bright_objects", [False, True])
def test_disabled_enhancement_preserves_local_signal_and_rejects_background(
    bright_objects,
):
    image = np.full((64, 64), 100.0)
    image[30:33, 8:56] = 300.0
    if not bright_objects:
        image = 400.0 - image
    settings = MetaXpressOutgrowthSettings(
        maximum_width=4,
        intensity_above_local_background=50,
        enhance_neurites=False,
        # Inactive settings must not alter the direct local-response route.
        candidate_threshold_correction_factor=np.nan,
        candidate_hysteresis_seed_correction_factor=-1,
    )
    settings.validate()
    result = _identify_neurites_cellprofiler(
        image, _cell_body_settings(), settings, 1.0,
        bright_objects=bright_objects,
    )
    assert np.all(result.mask[30:33, 8:56])
    assert not np.any(result.mask[:20])
    assert not np.any(result.mask[40:])
    assert result.mask is result.planes.local_support
    assert result.planes.threshold_support is result.mask
    assert result.planes.retained_support is result.mask
    assert np.isnan(result.planes.enhanced_response).all()


@pytest.mark.parametrize("value", [None, 0, 1, "false"])
def test_enhancement_switch_rejects_non_boolean_values(value):
    with pytest.raises(ValueError, match="enhance_neurites must be a boolean"):
        MetaXpressOutgrowthSettings(enhance_neurites=value).validate()


@pytest.mark.parametrize("enhance_neurites", [False, True])
@pytest.mark.parametrize("branched", [False, True])
@pytest.mark.parametrize("with_nuclei", [False, True])
def test_pixel_recipe_matches_physical_detection_and_declares_metric_units(
    branched, with_nuclei, enhance_neurites
):
    image = _draw_fluorescent_neuron(branched=branched)
    if with_nuclei:
        body_and_process = _with_separate_body_channel(image)
        nuclei = np.zeros_like(image[0])
        rows, columns = disk((64, 20), 4, shape=nuclei.shape)
        nuclei[rows, columns] = 1000
        image = np.concatenate((body_and_process, nuclei[None]), axis=0)
    before = image.copy()
    pixel_body = PixelCellBodySettings(
        approximate_max_width=30, minimum_area=100,
        intensity_above_local_background=100,
        channel_index=0 if with_nuclei else None,
    )
    pixel_growth = PixelOutgrowthSettings(
        maximum_width=3, intensity_above_local_background=100,
        minimum_cell_growth_to_log_as_significant=20,
        enhance_neurites=enhance_neurites,
    )
    contract = CallableContract.from_callable(neurite_outgrowth_metaxpress_pixels)
    assert contract.artifact_inputs.names() == ()
    assert "pixel_size" not in signature(contract.resolve_raw_runtime_callable()).parameters
    pixel = contract.resolve_raw_runtime_callable()(
        image, cell_body=pixel_body, outgrowth=pixel_growth,
        neurite_channel_index=1 if with_nuclei else 0,
        use_nuclear_stain=with_nuclei,
        nuclear_stain=PixelNuclearSettings(channel_index=2),
    )
    physical = _implementation()(
        image,
        cell_body=MetaXpressCellBodySettings(
            approximate_max_width=15, minimum_area=25,
            intensity_above_local_background=100,
            channel_index=0 if with_nuclei else None,
        ),
        outgrowth=MetaXpressOutgrowthSettings(
            maximum_width=1.5, intensity_above_local_background=100,
            minimum_cell_growth_to_log_as_significant=10,
            enhance_neurites=enhance_neurites,
        ),
        pixel_size=0.5,
        neurite_channel_index=1 if with_nuclei else 0,
        use_nuclear_stain=with_nuclei,
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=2, approx_min_width=2.5, approx_max_width=15
        ),
    )
    assert pixel[0] is physical[0] is image
    np.testing.assert_array_equal(image, before)
    for actual, expected in zip(pixel[3:7], physical[3:7], strict=True):
        np.testing.assert_array_equal(actual, expected)
    assert _rows(pixel[1])[0]["number_of_cells"] > 0
    assert pixel[-1].edges
    assert pixel[-1].coordinate_spacing == SourceVoxelSpacing(
        (1, 1), unit=SourceVoxelSpacingUnit.PIXELS
    )
    for px, um in zip(_rows(pixel[2]), _rows(physical[2]), strict=True):
        assert px["coordinate_unit"] is SourceVoxelSpacingUnit.PIXELS
        assert um["coordinate_unit"] is SourceVoxelSpacingUnit.MICROMETERS
        assert px["cell"] == um["cell"]
        assert px["total_outgrowth"] == pytest.approx(2 * um["total_outgrowth"])
        assert px["cell_body_area"] == pytest.approx(4 * um["cell_body_area"])
        assert px["significant_growth"] == um["significant_growth"]
    for px, um in zip(pixel[-1].edges, physical[-1].edges, strict=True):
        np.testing.assert_array_equal(px.coordinates, um.coordinates)
        assert px.feature_mapping()["coordinate_unit"] == "pixels"
        assert px.feature_mapping()["branch_distance"] == pytest.approx(
            2 * um.feature_mapping()["branch_distance"]
        )
    morphology = contract.artifact_outputs[-1]
    assert tuple(type(option) for option in morphology.materialization.outputs) == (
        SpatialGraphROIOptions,
    )
    assert morphology.relations == CallableContract.from_callable(
        neurite_outgrowth_metaxpress
    ).artifact_outputs[-1].relations


@pytest.mark.parametrize(
    "spacing",
    (
        SourceVoxelSpacing(),
        SourceVoxelSpacing((1, 1), unit=SourceVoxelSpacingUnit.RELATIVE),
        SourceVoxelSpacing((1.3556, 1.3556)),
    ),
)
def test_pixel_recipe_rows_csv_and_native_graph_roi_keep_distinct_source_units(
    tmp_path, spacing
):
    import csv
    from pathlib import Path
    from polystore.roi import load_rois_from_zip
    from openhcs.core.io.roi_source_metadata import ROIArchiveSourceMetadata
    from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
    from openhcs.core.source.source_image_provenance import SourceImageProvenancePlanes

    image = _draw_fluorescent_neuron(branched=True)
    result = CallableContract.from_callable(
        neurite_outgrowth_metaxpress_pixels
    ).resolve_raw_runtime_callable()(
        image,
        cell_body=PixelCellBodySettings(
            approximate_max_width=30, minimum_area=100,
            intensity_above_local_background=100,
        ),
        outgrowth=PixelOutgrowthSettings(
            maximum_width=3, intensity_above_local_background=100,
            minimum_cell_growth_to_log_as_significant=20,
        ),
    )
    metadata = ImagePayloadMetadata(
        source_voxel_spacing=spacing,
        source_image_provenance_planes=SourceImageProvenancePlanes.from_components(
            paths=("/engineering/A01_s1_w2.tif",),
            component_metadata=({
                "well": "A01", "site": 1, "channel": 2,
                "z_index": 1, "timepoint": 1,
            },),
        ),
    )
    source = metadata.payload_with(image)
    graph = SpatialGraphArtifactType.contextualize_output(
        source, result[-1], MAIN_FLOW, None
    )
    assert graph.source_voxel_spacing == spacing
    assert graph.coordinate_spacing.unit is SourceVoxelSpacingUnit.PIXELS
    manager = FileManager({"disk": DiskStorageBackend()})
    declarations = CallableContract.from_callable(
        neurite_outgrowth_metaxpress_pixels
    ).artifact_outputs
    csv_path = materialize(
        declarations[1].materialization, data=result[2],
        path=str(tmp_path / "cells.csv"), filemanager=manager,
        backends=["disk"], backend_kwargs={}, output_plan=materialization_output_plan()
    )
    with open(csv_path, newline="") as stream:
        rows = tuple(csv.DictReader(stream))
    assert rows
    assert {row["coordinate_unit"] for row in rows} == {"pixels"}
    assert float(rows[0]["total_outgrowth"]) > 0
    zip_path = materialize(
        declarations[-1].materialization, data=graph,
        path=str(tmp_path / "morphology.roi.zip"), filemanager=manager,
        backends=["disk"], backend_kwargs={}, output_plan=materialization_output_plan()
    )
    restored = load_rois_from_zip(Path(zip_path))
    saved = ROIArchiveSourceMetadata.decode(restored)
    assert saved.source_voxel_spacing == spacing
    assert saved.source_path == "/engineering/A01_s1_w2.tif"
    geometry = ROIArchiveSourceMetadata.geometry(restored)
    assert len(geometry) == len(graph.edges)
    for roi, edge in zip(geometry, graph.edges, strict=True):
        # ImageJ ROI's external coordinate format is float32, unlike the
        # double-precision centreline used for measurement.
        np.testing.assert_array_equal(roi.shapes[0].coordinates, edge.coordinates.astype(np.float32))
        assert roi.metadata["coordinate_unit"] == "pixels"
        assert roi.metadata["branch_distance"] == edge.feature_mapping()["branch_distance"]
    assert not tuple(tmp_path.glob("*.swc"))
    with pytest.raises(ValueError, match="explicit micrometer spacing"):
        materialize(
            MaterializationSpec(SWCOptions()), data=graph,
            path=str(tmp_path / "forbidden.swc"), filemanager=manager,
            backends=["disk"], backend_kwargs={}, output_plan=materialization_output_plan()
        )
    assert not tuple(tmp_path.glob("*.swc"))


def test_new_metric_capability_executes_cooperative_hooks_without_consumer_edits():
    events = []

    class MetricAudit:
        @classmethod
        def morphology_output(cls):
            events.append("export-before")
            result = super().morphology_output()
            events.append("export-after")
            return result

        def analyze(self, *args, **kwargs):
            events.append("analysis-before")
            result = super().analyze(*args, **kwargs)
            events.append("analysis-after")
            return result

    class AuditedPixelRecipe(MetricAudit, PixelCellProfilerNeuriteEngineProfile):
        pass

    profile = AuditedPixelRecipe()
    outputs = profile.artifact_outputs()
    result = profile.analyze(
        _draw_fluorescent_neuron(),
        neurite_channel_index=0,
        illumination=NeuriteIllumination.FLUORESCENCE,
        cell_body=PixelCellBodySettings(),
        outgrowth=PixelOutgrowthSettings(),
        use_nuclear_stain=False,
        nuclear_stain=PixelNuclearSettings(),
        coordinate_spacing=profile.analysis_spacing(),
    )
    assert _rows(result[1])[0]["number_of_cells"] > 0
    assert result[-1].edges
    assert tuple(type(option) for option in outputs[-1].materialization.outputs) == (
        SpatialGraphROIOptions,
    )
    assert events == [
        "export-before", "export-after", "analysis-before", "analysis-after"
    ]


def _rows(rows):
    return rows.row_mappings()


def _draw_fluorescent_neuron(*, crossing=False, branched=False):
    image = np.zeros((1, 128, 128), dtype=np.uint16)
    rows, columns = disk((64, 20), 9, shape=image.shape[1:])
    image[0, rows, columns] = 1000
    rows, columns = line(64, 28, 64, 115)
    image[0, rows, columns] = 700
    if crossing:
        rows, columns = line(20, 75, 110, 75)
        image[0, rows, columns] = 700
    if branched:
        rows, columns = line(64, 75, 35, 105)
        image[0, rows, columns] = 700
        rows, columns = line(64, 75, 93, 105)
        image[0, rows, columns] = 700
    return image


def _cell_body_settings(channel_index=None):
    return MetaXpressCellBodySettings(
        approximate_max_width=30.0,
        minimum_area=100.0,
        intensity_above_local_background=100.0,
        channel_index=channel_index,
    )


def _outgrowth_settings(significant_threshold=20.0):
    return MetaXpressOutgrowthSettings(
        maximum_width=3.0,
        intensity_above_local_background=100.0,
        minimum_cell_growth_to_log_as_significant=significant_threshold,
    )


def _with_separate_body_channel(neurite_stack):
    body_image = np.zeros_like(neurite_stack[0])
    rows, columns = disk((64, 20), 9, shape=body_image.shape)
    body_image[rows, columns] = 1000
    return np.stack((body_image, neurite_stack[0]))


def test_compact_physical_recipe_uses_declared_dimension_hooks_without_consumer_edits():
    projections = []

    class ProjectionAudit:
        def maximum_width_px(self, pixel_size_um):
            projections.append(type(self))
            return super().maximum_width_px(pixel_size_um)

    class HalfWidthProjection:
        def maximum_width_px(self, pixel_size_um):
            return super().maximum_width_px(pixel_size_um) / 2.0

    class QuarterAreaProjection:
        def minimum_area_px(self, pixel_size_um):
            return super().minimum_area_px(pixel_size_um) / 4.0

    @dataclass(frozen=True)
    class DeclaredBody(
        ProjectionAudit, HalfWidthProjection, QuarterAreaProjection,
        MetaXpressCellBodySettings,
    ):
        pass

    @dataclass(frozen=True)
    class DeclaredOutgrowth(
        ProjectionAudit, HalfWidthProjection, MetaXpressOutgrowthSettings
    ):
        pass

    image = _draw_fluorescent_neuron(branched=True)
    original = image.copy()
    expected = _implementation()(
        image, cell_body=_cell_body_settings(), outgrowth=_outgrowth_settings(),
        pixel_size=1.3556,
    )
    actual = _implementation()(
        image,
        cell_body=DeclaredBody(
            approximate_max_width=60.0, minimum_area=400.0,
            intensity_above_local_background=100.0,
        ),
        outgrowth=DeclaredOutgrowth(
            maximum_width=6.0, intensity_above_local_background=100.0,
            minimum_cell_growth_to_log_as_significant=20.0,
        ),
        pixel_size=1.3556,
    )
    np.testing.assert_array_equal(image, original)
    assert actual[0] is expected[0] is image
    assert _rows(actual[1]) == _rows(expected[1])
    assert _rows(actual[2]) == _rows(expected[2])
    assert _rows(actual[1])[0]["number_of_cells"] > 0
    for actual_labels, expected_labels in zip(actual[3:7], expected[3:7]):
        np.testing.assert_array_equal(actual_labels, expected_labels)
    assert actual[-1] == expected[-1]
    assert DeclaredBody in projections and DeclaredOutgrowth in projections


def test_signature_exposes_metaxpress_controls_and_declared_openhcs_extensions():
    parameters = signature(_implementation()).parameters
    contract = CallableContract.from_callable(neurite_outgrowth_metaxpress)
    runtime_artifact_parameter_names = contract.artifact_inputs.names()
    exposed = [
        name for name in parameters if name not in runtime_artifact_parameter_names
    ]

    assert exposed == [
        "image",
        "neurite_channel_index",
        "illumination",
        "cell_body",
        "outgrowth",
        "use_nuclear_stain",
        "nuclear_stain",
    ]
    assert runtime_artifact_parameter_names == ("pixel_size",)
    assert signature(_implementation(), eval_str=True).parameters["pixel_size"].annotation._ui_hidden is True
    assert [field.name for field in fields(MetaXpressCellBodySettings)] == [
        "approximate_max_width",
        "minimum_area",
        "intensity_above_local_background",
        "channel_index",
        "minimum_inscribed_diameter_px",
        "candidate_threshold_correction_factor",
    ]
    assert [field.name for field in fields(MetaXpressOutgrowthSettings)] == [
        "maximum_width",
        "intensity_above_local_background",
        "minimum_cell_growth_to_log_as_significant",
        "candidate_threshold_correction_factor",
        "candidate_hysteresis_seed_correction_factor",
        "enhance_neurites",
        "minimum_branch_length",
        "centerline_smoothing_sigma_px",
        "minimum_soma_extension",
    ]
    assert [field.name for field in fields(MetaXpressNuclearSettings)] == [
        "channel_index",
        "approx_min_width",
        "approx_max_width",
        "intensity_above_local_background",
    ]
    assert [choice.value for choice in NeuriteIllumination] == [
        "fluorescence",
        "transmission",
    ]
    assert contract.artifact_outputs.names() == (
        "neurite_outgrowth_summary",
        "neurite_outgrowth_cells",
        "cell_bodies",
        "neurite_outgrowth",
        "neurons",
        "nuclei",
        "neurite_candidate_mask",
        "neurite_unrooted_residual",
        "neurite_secondary_ownership",
        "neurite_topology_dropped_trace",
        "neurite_topology_added_trace",
        *(spec.name for spec in NeuriteAdmissionPlanes.artifact_specs()),
        *(spec.name for spec in NeuriteOwnershipPlanes.artifact_specs()),
        "neurite_morphology",
    )
    (
        summary_spec,
        cell_spec,
        body_spec,
        neurite_spec,
        neurons_spec,
        nuclei_spec,
        candidate_spec,
        residual_spec,
        secondary_ownership_spec,
        topology_dropped_trace_spec,
        topology_added_trace_spec,
        *admission_specs,
        morphology_spec,
    ) = contract.artifact_outputs
    assert summary_spec.artifact_type is MeasurementsArtifactType
    assert cell_spec.artifact_type is MeasurementsArtifactType
    assert cell_spec.relations[0].measurement_subject().name == neurons_spec.name
    assert cell_spec.relations[0].measurement_subject().id_field == "cell"
    assert all(
        spec.artifact_type is ObjectLabelsArtifactType
        for spec in (body_spec, neurite_spec, neurons_spec, nuclei_spec)
    )
    for spec in (body_spec, neurite_spec, neurons_spec, nuclei_spec):
        assert spec.materialization is NEURITE_OBJECT_LABEL_MATERIALIZATION
        assert tuple(type(output) for output in spec.materialization.outputs) == (
            ROIOptions,
            ImageFileOptions,
        )
        assert spec.materialization.primary == 0
    for spec in (
        candidate_spec,
        residual_spec,
        secondary_ownership_spec,
        topology_dropped_trace_spec,
        topology_added_trace_spec,
        *admission_specs,
    ):
        assert spec.artifact_type is ImageArtifactType
        assert spec.sidecar_role is QaCheckpoint
        assert spec.viewer_streaming is OnDemandStreaming
        assert tuple(type(output) for output in spec.materialization.outputs) == (
            ImageFileOptions,
        )
        assert spec.materialization.primary == 0
    assert morphology_spec.artifact_type is SpatialGraphArtifactType
    morphology_subject = morphology_spec.relations[0].object_subject_binding()
    assert morphology_subject.source == neurons_spec.ref()
    assert morphology_subject.id_field == "label"
    assert tuple(
        type(output) for output in morphology_spec.materialization.outputs
    ) == (
        SWCOptions,
        SpatialGraphROIOptions,
    )


def test_neurite_label_materialization_preserves_exact_pixels_below_roi_area_cutoff(
    tmp_path,
):
    labels = np.zeros((16, 24), dtype=np.int32)
    labels[1, 2] = 70001
    labels[5:9, 8:13] = 123
    payload = ObjectLabelPayload(variant_data=ObjectLabelVariantData(labels=labels))
    filemanager = FileManager({"disk": DiskStorageBackend()})
    materialize(
        NEURITE_OBJECT_LABEL_MATERIALIZATION,
        data=payload,
        path=str(tmp_path / "neurons.roi.zip"),
        filemanager=filemanager,
        backends=["disk"],
        backend_kwargs={}, output_plan=materialization_output_plan()
    )
    paths = tuple(tmp_path.glob("*.labels.tif"))
    assert len(paths) == 1
    retained = tifffile.imread(paths[0])
    assert retained.dtype == labels.dtype
    np.testing.assert_array_equal(retained, labels)
    assert tuple(tmp_path.glob("*rois.roi.zip"))


def test_cell_body_minimum_area_does_not_impose_hidden_roundness(monkeypatch):
    image = np.zeros((96, 96), dtype=np.uint16)
    image[42:54, 30:60] = 2000
    detected_labels = np.zeros(image.shape, dtype=np.int32)
    detected_labels[42:54, 30:60] = 1

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth.identify_primary_objects",
        lambda *_args, **_kwargs: (
            image, image, detected_labels,
            *(object() for _ in PrimaryObjectDiagnosticPlanes._fields),
        ),
    )

    payload = _identify_cell_bodies_cellprofiler(
        image,
        MetaXpressCellBodySettings(
            approximate_max_width=30.0,
            minimum_area=300.0,
            intensity_above_local_background=100.0,
        ),
        1.0,
        bright_objects=True,
    )

    assert np.array_equal(
        object_label_dense_array(payload, dtype=np.int32),
        detected_labels,
    )


def test_nuclear_support_ignores_rejected_nearer_body_candidate(monkeypatch):
    image = np.zeros((96, 96), dtype=np.uint16)
    image[38:60, 28:50] = 2000
    image[47:50, 54:57] = 2000
    detected_labels = np.zeros(image.shape, dtype=np.int32)
    detected_labels[38:60, 28:50] = 1
    detected_labels[47:50, 54:57] = 2
    nuclei_labels = np.zeros(image.shape, dtype=np.int32)
    nuclei_labels[46:51, 53:58] = 1

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth.identify_primary_objects",
        lambda *_args, **_kwargs: (
            image, image, detected_labels,
            *(object() for _ in PrimaryObjectDiagnosticPlanes._fields),
        ),
    )
    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth.local_background_response",
        lambda *_args, **_kwargs: np.where(image > 0, 1000.0, 0.0),
    )

    payload = _identify_cell_bodies_cellprofiler(
        image,
        MetaXpressCellBodySettings(
            approximate_max_width=30.0,
            minimum_area=100.0,
            intensity_above_local_background=100.0,
        ),
        1.0,
        bright_objects=True,
        nuclei_labels=nuclei_labels,
    )

    expected = np.zeros(image.shape, dtype=np.int32)
    expected[38:60, 28:50] = 1
    assert np.array_equal(
        object_label_dense_array(payload, dtype=np.int32),
        expected,
    )


def test_independent_neuronal_cell_body_counter_has_no_neurite_contract():
    image = np.zeros((2, 128, 128), dtype=np.uint16)
    rows, columns = disk((64, 64), 12, shape=image.shape[1:])
    image[0, rows, columns] = 1200
    rows, columns = disk((64, 64), 6, shape=image.shape[1:])
    image[1, rows, columns] = 1400

    result = _cell_body_count_implementation()(
        image,
        cell_body=MetaXpressCellBodySettings(
            approximate_max_width=30.0,
            minimum_area=100.0,
            intensity_above_local_background=100.0,
            channel_index=0,
        ),
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=1,
            approx_min_width=6.0,
            approx_max_width=20.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    summary = _rows(result[1])[0]
    cells = _rows(result[2])
    assert summary["neuronal_cell_body_count"] == 1
    assert summary["nuclei_detected"] == 1
    assert len(cells) == 1
    assert cells[0]["cell"] == 1
    assert result[3][0].max() == 1
    assert result[4][1].max() == 1
    assert CallableContract.from_callable(
        count_neuronal_cell_bodies_metaxpress
    ).artifact_outputs.names() == (
        "neuronal_cell_body_summary",
        "neuronal_cell_body_measurements",
        "neuronal_cell_bodies",
        "nuclei",
    )


def test_independent_counter_propagates_nuclear_seed_through_soma_signal(monkeypatch):
    image = np.zeros((2, 128, 128), dtype=np.uint16)
    image[0, 50:62, 40:46] = 1200
    image[0, 50:62, 47:53] = 1200
    rows, columns = disk((56, 46), 5, shape=image.shape[1:])
    image[1, rows, columns] = 1400
    calls = []

    def propagated_secondary(body_image, *, primary_labels, **kwargs):
        calls.append((body_image, primary_labels, kwargs))
        propagated = np.zeros(body_image.shape, dtype=np.int32)
        propagated[50:62, 40:53] = 1
        return body_image, primary_labels.with_replacement_labels(propagated)

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth.identify_secondary_objects",
        propagated_secondary,
    )
    result = _cell_body_count_implementation()(
        image,
        cell_body=MetaXpressCellBodySettings(
            approximate_max_width=30.0,
            minimum_area=100.0,
            intensity_above_local_background=100.0,
            channel_index=0,
        ),
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=1,
            approx_min_width=6.0,
            approx_max_width=20.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    assert len(calls) == 1
    assert int(object_label_dense_array(calls[0][1]).max()) == 1
    assert _rows(result[1])[0]["neuronal_cell_body_count"] == 1
    assert result[3][0, 56, 46] == 1


def test_topology_metrics_and_significant_threshold_is_scoring_only():
    image = _with_separate_body_channel(_draw_fluorescent_neuron(branched=True))
    low_threshold = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(20.0),
        pixel_size=1.0,
    )
    high_threshold = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(1000.0),
        pixel_size=1.0,
    )

    low_summary = _rows(low_threshold[1])[0]
    low_cell = _rows(low_threshold[2])[0]
    high_summary = _rows(high_threshold[1])[0]
    high_cell = _rows(high_threshold[2])[0]

    assert low_summary["number_of_cells"] == 1
    assert low_summary["total_processes"] > 0
    assert low_summary["total_processes"] == high_summary["total_processes"]
    assert low_summary["total_branches"] == high_summary["total_branches"]
    assert low_cell["mean_process_length"] == pytest.approx(
        low_cell["total_outgrowth"] / low_cell["processes"]
    )
    assert 0.0 < low_cell["straightness"] <= 1.0
    assert low_cell["significant_growth"] is True
    assert high_cell["significant_growth"] is False
    assert high_summary["cells_significant_growth"] == 0
    assert high_cell["total_outgrowth"] == pytest.approx(
        low_cell["total_outgrowth"]
    )
    assert np.array_equal(
        low_threshold[4],
        high_threshold[4],
    )


def test_unrooted_crossing_arm_is_not_reported_as_a_branch():
    image = _with_separate_body_channel(_draw_fluorescent_neuron(crossing=True))
    _, summary_rows, cell_rows, _, neurite_labels, _, _, _, *_ = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )

    summary = _rows(summary_rows)[0]
    cell = _rows(cell_rows)[0]
    neurite_mask = neurite_labels[1]
    assert summary["resolved_crossovers"] == 0
    assert summary["total_branches"] == cell["branches"] == 0
    assert summary["total_processes"] == cell["processes"] > 0
    assert 0.0 < cell["straightness"] <= 1.0
    assert cell["total_outgrowth"] > 80.0
    assert np.count_nonzero(neurite_mask[:, 75]) == 1
    assert np.count_nonzero(neurite_mask[64, :]) > 80


@pytest.mark.parametrize(
    "coordinates",
    ((), ((16, 16),), ((0, 0), (0, 32), (16, 16), (32, 32))),
)
def test_edgeless_skeleton_has_empty_topology(coordinates):
    skeleton = np.zeros((33, 33), dtype=bool)
    for coordinate in coordinates:
        skeleton[coordinate] = True
    original = skeleton.copy()
    topology = _analyze_topology(
        skeleton, np.zeros(skeleton.shape, np.int32), 1.3556, 3.0, branch_support=skeleton,
    )
    assert topology.owned_paths() == ()
    assert not topology.path_coordinates and not topology.transitions
    assert topology.path_lengths.size == 0 and not topology.root_paths_by_cell
    assert np.array_equal(skeleton, original)


def test_sparse_owned_singleton_regression_has_no_neurite_paths():
    import hashlib

    skeleton = np.zeros((1024, 1024), dtype=bool)
    skeleton[599, 168] = True
    assert (
        hashlib.sha256(skeleton.tobytes()).hexdigest()
        == "20dee1df23f3a7a23408e3d3091477e7cc57aedb726e232a2481fd89f8faa015"
    )
    cell_bodies = np.zeros(skeleton.shape, np.int32)
    cell_bodies[599, 168] = 2
    topology = _analyze_topology(
        skeleton,
        cell_bodies,
        1.3556,
        4.0 / 1.3556,
        assigned_path_labels=cell_bodies,
        branch_support=skeleton,
    )
    assert topology.owned_paths() == ()
    assert not topology.path_coordinates and not topology.transitions
    assert topology.path_lengths.size == 0 and not topology.root_paths_by_cell


@pytest.mark.parametrize("diagonal", (False, True))
def test_isolated_pixels_do_not_change_connected_path_geometry_or_ownership(diagonal):
    skeleton = np.zeros((33, 33), dtype=bool)
    if diagonal:
        skeleton[np.arange(8, 25), np.arange(8, 25)] = True
    else:
        skeleton[16, 8:25] = True
    bodies = np.zeros(skeleton.shape, np.int32)
    bodies[6:10, 6:10] = 1
    bodies[14:19, 6:10] = 1
    expected = _analyze_topology(skeleton, bodies, 1.3556, 3.0, branch_support=skeleton)
    skeleton[0, 0] = skeleton[0, 32] = skeleton[32, 0] = True
    actual = _analyze_topology(skeleton, bodies, 1.3556, 3.0, branch_support=skeleton)
    assert np.array_equal(actual.path_lengths, expected.path_lengths)
    assert np.array_equal(actual.path_owners, expected.path_owners)
    assert np.array_equal(actual.path_distances, expected.path_distances)
    assert actual.path_endpoint_groups == expected.path_endpoint_groups
    assert actual.transitions == expected.transitions
    assert len(actual.path_coordinates) == len(expected.path_coordinates) == 1
    assert all(
        np.array_equal(left, right)
        for left, right in zip(actual.path_coordinates, expected.path_coordinates)
    )


def test_three_pixel_cycle_has_empty_topology():
    skeleton = np.zeros((17, 17), dtype=bool)
    skeleton[7, 7] = skeleton[7, 8] = skeleton[8, 7] = True
    original = skeleton.copy()

    topology = _analyze_topology(
        skeleton,
        np.zeros(skeleton.shape, dtype=np.int32),
        coordinate_scale=1.0,
        outgrowth_width_px=3.0,
        branch_support=skeleton,
    )

    assert topology.owned_paths() == ()
    assert not topology.path_coordinates and not topology.transitions
    assert topology.path_lengths.size == 0 and not topology.root_paths_by_cell
    np.testing.assert_array_equal(skeleton, original)


def test_three_pixel_cycle_does_not_change_valid_path_topology():
    skeleton = np.zeros((33, 33), dtype=bool)
    skeleton[16, 8:25] = True
    bodies = np.zeros(skeleton.shape, dtype=np.int32)
    bodies[14:19, 6:10] = 1
    expected = _analyze_topology(skeleton, bodies, 1.0, 3.0, branch_support=skeleton)

    skeleton[2, 2] = skeleton[2, 3] = skeleton[3, 2] = True
    actual = _analyze_topology(skeleton, bodies, 1.0, 3.0, branch_support=skeleton)

    np.testing.assert_array_equal(actual.path_lengths, expected.path_lengths)
    np.testing.assert_array_equal(actual.path_owners, expected.path_owners)
    np.testing.assert_array_equal(actual.path_distances, expected.path_distances)
    assert actual.path_endpoint_groups == expected.path_endpoint_groups
    assert actual.transitions == expected.transitions
    assert all(
        np.array_equal(left, right)
        for left, right in zip(actual.path_coordinates, expected.path_coordinates)
    )


def test_owned_topology_ignores_three_pixel_cycle_for_separate_owner():
    owned = np.zeros((33, 33), dtype=np.int32)
    owned[16, 8:25] = 1
    owned[2, 2] = owned[2, 3] = owned[3, 2] = 2
    bodies = np.zeros_like(owned)
    bodies[14:19, 6:10] = 1
    bodies[1:5, 1:5] = 2

    topology = _analyze_owned_topology(
        owned,
        bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=3.0,
        crossing_topology=_empty_topology(),
        branch_support=owned > 0,
    )
    rendered = _render_owned_skeleton(owned.shape, topology)

    assert len(topology.path_coordinates) == 1
    assert np.all(topology.path_owners == 1)
    np.testing.assert_array_equal(rendered > 0, owned == 1)


def test_crossing_resolution_retains_two_logical_endpoint_groups():
    skeleton = np.zeros((65, 65), dtype=bool)
    skeleton[32, 5:60] = True
    skeleton[5:60, 32] = True
    cell_bodies = np.zeros(skeleton.shape, dtype=np.int32)
    cell_bodies[30:35, 3:9] = 1

    topology = _analyze_topology(
        skeleton,
        cell_bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=3.0,
        branch_support=skeleton,
    )

    crossing_groups = []
    for coordinates, endpoint_groups in zip(
        topology.path_coordinates,
        topology.path_endpoint_groups,
    ):
        for endpoint_index, coordinate in enumerate((coordinates[0], coordinates[-1])):
            if tuple(coordinate) == (32, 32):
                crossing_groups.append(endpoint_groups[endpoint_index])

    assert len(crossing_groups) == 4
    assert len(set(crossing_groups)) == 2
    assert sorted(crossing_groups.count(group) for group in set(crossing_groups)) == [
        2,
        2,
    ]
    assert np.all(topology.path_branch_types == 0)


def test_owned_geometric_crossing_uses_nominal_owner_as_branch():
    owned = np.zeros((65, 65), dtype=np.int32)
    bodies = np.zeros_like(owned)
    bodies[29:36, 2:9] = 1
    owned[32, 9:57] = 1
    owned[8:57, 32] = 1

    topology = _analyze_owned_topology(
        owned,
        bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=2.0,
        crossing_topology=_empty_topology(),
        branch_support=owned > 0,
    )
    rendered = _render_owned_skeleton(owned.shape, topology)

    np.testing.assert_array_equal(rendered > 0, owned > 0)
    assert np.all(topology.path_owners == 1)
    assert topology.crossing_nodes == frozenset()
    assert len(topology.branch_nodes_by_cell[1]) == 1


def test_crossing_cluster_counts_three_owned_arms_across_physical_nodes():
    labels = np.zeros((70, 70), dtype=np.int32)
    first, second = (32, 30), (35, 34)
    terminals = ((32, 5), (55, 15), (35, 60), (10, 50))
    rows, columns = line(*first, *second)
    labels[rows, columns] = 1
    for junction, terminal, owner in zip(
        (first, first, second, second), terminals, (1, 1, 1, 2), strict=True
    ):
        rows, columns = line(*junction, *terminal)
        labels[rows, columns] = owner
    bodies = np.zeros_like(labels)
    bodies[30:35, 3:9] = 1
    bodies[7:13, 47:53] = 2
    topology = _analyze_topology(
        labels > 0, bodies, 1.0, 8.0, assigned_path_labels=labels, branch_support=labels > 0,
    )
    # Three same-owner arms are now a branch, not a retained two-arm crossover.
    assert topology.crossing_nodes == frozenset()
    assert set(topology.branch_nodes_by_cell) == {1}
    assert len(topology.branch_nodes_by_cell[1]) == 1
    assert set(topology.path_branch_types[topology.path_owners == 1]) == {1}
    assert set(topology.path_branch_types[topology.path_owners == 2]) == {0}


@pytest.mark.parametrize("pixel_size_um", [0.5, 1.0, 1.3556, 2.0])
def test_short_two_junction_crossing_resolves_opposite_rooted_traces(pixel_size_um):
    skeleton = np.zeros((70, 70), dtype=bool)
    first_junction = (32, 30)
    second_junction = (35, 34)
    terminals = ((32, 5), (55, 15), (35, 60), (10, 50))
    for start, end in (
        (first_junction, second_junction),
        (first_junction, terminals[0]),
        (first_junction, terminals[1]),
        (second_junction, terminals[2]),
        (second_junction, terminals[3]),
    ):
        rows, columns = line(*start, *end)
        skeleton[rows, columns] = True
    cell_bodies = np.zeros(skeleton.shape, dtype=np.int32)
    cell_bodies[30:35, 3:9] = 1
    cell_bodies[7:13, 47:53] = 2

    topology = _analyze_topology(
        skeleton,
        cell_bodies,
        coordinate_scale=pixel_size_um,
        outgrowth_width_px=8.0,
        branch_support=skeleton,
    )

    assert len(topology.crossing_nodes) == 1
    assert len(topology.crossing_core_paths) == 1
    assert len(topology.crossing_paths) == 4
    assert topology.branch_nodes_by_cell == {}
    assert topology.path_owners[next(iter(topology.crossing_core_paths))] == 0
    terminal_owners = {
        tuple(coordinate): int(topology.path_owners[path_index])
        for path_index, coordinates in enumerate(topology.path_coordinates)
        for coordinate in (coordinates[0], coordinates[-1])
        if tuple(coordinate) in terminals
    }
    assert terminal_owners == {
        (32, 5): 1,
        (55, 15): 2,
        (35, 60): 1,
        (10, 50): 2,
    }
    assert all(
        len(topology.transitions[path_index]) == 1
        for path_index in topology.crossing_paths
    )
    assert all(
        topology.path_branch_types[path_index] == 0
        for path_index in topology.crossing_paths
    )

    # A resolved logical crossing must survive the same repair stage used by
    # the public profile. Secondary regions deliberately supply no alternate
    # connection; only the original declared core may join these rooted arms.
    owned = _render_owned_skeleton(skeleton.shape, topology)
    response = np.where(skeleton, 150.0, 0.0)
    repaired = _repair_signal_supported_skeleton(
        owned, _declared_shaft_admission(response), np.zeros_like(cell_bodies), cell_bodies,
        minimum_response=100.0, crossing_topology=topology,
    )
    core = topology.crossing_core_mask(skeleton.shape)
    np.testing.assert_array_equal(repaired[core], owned[core])
    # Renumbering reverses physical owner traversal without changing geometry.
    reversed_topology = replace(
        topology, path_owners=np.where(topology.path_owners > 0, 3 - topology.path_owners, 0),
    )
    reversed_owned = np.where(owned > 0, 3 - owned, 0)
    reversed_bodies = np.where(cell_bodies > 0, 3 - cell_bodies, 0)
    reversed_repair = _repair_signal_supported_skeleton(
        reversed_owned, _declared_shaft_admission(response), np.zeros_like(cell_bodies), reversed_bodies,
        minimum_response=100.0, crossing_topology=reversed_topology,
    )
    np.testing.assert_array_equal(
        reversed_repair, np.where(repaired > 0, 3 - repaired, 0),
    )
    foreign_owned = owned.copy()
    foreign_bodies = cell_bodies.copy()
    foreign_owned[core] = 99
    foreign_bodies[20:25, 40:45] = 99
    core_center = np.rint(np.argwhere(core).mean(axis=0)).astype(int)
    foreign_rows, foreign_columns = line(*core_center, 22, 42)
    foreign_owned[foreign_rows, foreign_columns] = 99
    foreign_response = response.copy()
    foreign_response[foreign_rows, foreign_columns] = 150.0
    foreign_repair = _repair_signal_supported_skeleton(
        foreign_owned, _declared_shaft_admission(foreign_response), np.zeros_like(cell_bodies), foreign_bodies,
        minimum_response=100.0, crossing_topology=topology,
    )
    assert np.all(foreign_repair[core] == 99)
    foreign_trace = (foreign_owned == 99) & (foreign_bodies == 0)
    assert np.all(foreign_repair[foreign_trace] == 99)
    for path_index in topology.crossing_paths:
        coordinates = topology.path_coordinates[path_index]
        outside = ~core[tuple(coordinates.T)] & (cell_bodies[tuple(coordinates.T)] == 0)
        assert np.all(repaired[tuple(coordinates[outside].T)] == topology.path_owners[path_index])
    repaired[cell_bodies > 0] = 0  # The profile excludes soma pixels from traces.
    final = _analyze_owned_topology(
        repaired, cell_bodies, pixel_size_um, 8.0, crossing_topology=topology,
        branch_support=response > 0,
    )
    final_terminals = {
        tuple(coordinate): int(final.path_owners[path_index])
        for path_index, coordinates in enumerate(final.path_coordinates)
        for coordinate in (coordinates[0], coordinates[-1])
        if tuple(coordinate) in terminals and cell_bodies[tuple(coordinate)] == 0
    }
    assert final_terminals == {
        coordinate: label for coordinate, label in terminal_owners.items()
        if cell_bodies[coordinate] == 0
    }
    assert final.root_paths_by_cell.keys() == {1, 2}
    final_rendered = _render_owned_skeleton(skeleton.shape, final)
    # The final topology replaces the distorted span around the core with each
    # owner's route through one shared crossing pixel; the rest keeps its owner.
    replaced, _ = topology.crossing_routes(repaired, owner=1, outgrowth_width_px=8.0)
    for path_index in topology.crossing_paths:
        coordinates = topology.path_coordinates[path_index]
        outside = ~replaced[tuple(coordinates.T)] & (cell_bodies[tuple(coordinates.T)] == 0)
        assert np.all(final_rendered[tuple(coordinates[outside].T)] == topology.path_owners[path_index])
    assert set(final.shared_trace_owners().values()) == {(1, 2)}

    unsupported_response = response.copy()
    unsupported_response[core] = 0
    unsupported = _repair_signal_supported_skeleton(
        owned, _declared_shaft_admission(unsupported_response), np.zeros_like(cell_bodies), cell_bodies,
        minimum_response=100.0, crossing_topology=topology,
    )
    unsupported[cell_bodies > 0] = 0
    # Merely declaring a crossing does not license a below-threshold bridge.
    assert np.count_nonzero(unsupported) < np.count_nonzero(repaired)

    morphology = _build_neurite_morphology_graph(
        topology,
        cell_bodies,
        coordinate_spacing=SourceVoxelSpacing((pixel_size_um, pixel_size_um)),
        outgrowth_width_px=8.0,
    )
    morphology.require_directed_forest()
    assert len(morphology.edges) == 4
    assert {edge.feature_mapping()["neuron_label"] for edge in morphology.edges} == {
        1,
        2,
    }
    assert {edge.feature_mapping()["branch_type"] for edge in morphology.edges} == {0}


@pytest.mark.parametrize(
    "arm_owners, expected_branch_cells",
    [((1, 2, 3), ()), ((1, 1, 2), ()), ((1, 1, 1), (1,))],
)
@pytest.mark.parametrize("use_assigned_owners", [False, True])
def test_branch_events_require_three_paths_of_the_same_final_owner(
    arm_owners, expected_branch_cells, use_assigned_owners
):
    labels = np.zeros((41, 41), dtype=np.int32)
    labels[20, 7:21] = arm_owners[0]
    labels[20, 21:34] = arm_owners[1]
    labels[21:34, 20] = arm_owners[2]
    bodies = np.zeros(labels.shape, dtype=np.int32)
    for owner, center in zip(arm_owners, ((20, 4), (20, 36), (36, 20))):
        rows, columns = disk(center, radius=3, shape=bodies.shape)
        bodies[rows, columns] = owner

    topology = _analyze_topology(
        labels > 0,
        bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=1.0,
        assigned_path_labels=labels if use_assigned_owners else None,
        branch_support=labels > 0,
    )

    assert tuple(sorted(topology.branch_nodes_by_cell)) == expected_branch_cells
    assert all(len(nodes) == 1 for nodes in topology.branch_nodes_by_cell.values())
    assert sorted(topology.path_owners) == sorted(arm_owners)
    morphology = _build_neurite_morphology_graph(
        topology,
        bodies,
        coordinate_spacing=SourceVoxelSpacing((1.0, 1.0)),
        outgrowth_width_px=1.0,
    )
    morphology.require_directed_forest()
    assert {edge.feature_mapping()["branch_type"] for edge in morphology.edges} == (
        {1} if expected_branch_cells else {0}
    )


def test_branch_qualification_rejects_medial_stars_inside_a_single_cap():
    center = np.array([20, 20])
    paths = tuple(np.array([center, center + offset]) for offset in (
        [0, 1], [-1, -1], [1, -1],
    ))
    foreground = np.zeros((41, 41), dtype=bool)
    rows, columns = disk(tuple(center), 3, shape=foreground.shape)
    foreground[rows, columns] = True
    topology = replace(
        _empty_topology(), path_owners=np.ones(3, dtype=np.int32),
        path_coordinates=paths, path_endpoint_groups=((0, 1), (0, 2), (0, 3)),
        endpoint_group_coordinates={0: tuple(center), **{i + 1: tuple(path[-1]) for i, path in enumerate(paths)}},
    )
    branch_types, branches = topology.classify_owned_endpoints(
        branch_support=foreground,
        cell_body_labels=np.zeros(foreground.shape, dtype=np.int32), merge_radius=3,
        outgrowth_width_px=3,
    )
    assert branches == {}
    np.testing.assert_array_equal(branch_types, [0, 0, 0])


@pytest.mark.parametrize("body_owner", [1, 2])
def test_branch_qualification_keeps_a_short_real_soma_attachment(body_owner):
    paths = (
        np.array([[20, 20], [21, 20]]),
        np.array([[20, 20], [19, 19], [18, 18], [17, 17]]),
        np.array([[20, 20], [19, 21], [18, 22], [17, 23]]),
    )
    foreground = np.zeros((41, 41), dtype=bool)
    rows, columns = disk((20, 20), 2, shape=foreground.shape)
    foreground[rows, columns] = True
    for path in paths:
        foreground[tuple(path.T)] = True
    bodies = np.zeros(foreground.shape, dtype=np.int32)
    bodies[22:27, 19:22] = body_owner
    topology = replace(
        _empty_topology(), path_owners=np.ones(3, dtype=np.int32),
        path_coordinates=paths, path_endpoint_groups=((0, 1), (0, 2), (0, 3)),
        endpoint_group_coordinates={0: (20, 20), **{i + 1: tuple(path[-1]) for i, path in enumerate(paths)}},
    )
    branch_types, branches = topology.classify_owned_endpoints(
        branch_support=foreground, cell_body_labels=bodies, merge_radius=3,
        outgrowth_width_px=3,
    )
    assert branches == ({1: (0,)} if body_owner == 1 else {})
    np.testing.assert_array_equal(branch_types, [1, 1, 1] if body_owner == 1 else [0, 0, 0])


def test_branch_qualification_resolves_a_short_daughter_beyond_a_thick_junction():
    paths = (
        np.array([[4, 6], [5, 6], [6, 6], [7, 6], [8, 6]]),
        np.array([[8, 6], [9, 7], [10, 8], [10, 9], [11, 10]]),
        np.array([[8, 6], [9, 6], [10, 5], [11, 5], [12, 4], [13, 3]]),
    )
    foreground = np.zeros((20, 20), dtype=bool)
    foreground[4:9, 4:8] = True
    foreground[9, 3:9] = True
    foreground[10, 3:10] = True
    foreground[11, 3:7] = True
    foreground[11, 8:11] = True
    foreground[12:14, 2:6] = True
    topology = replace(
        _empty_topology(), path_owners=np.ones(3, dtype=np.int32),
        path_coordinates=paths, path_endpoint_groups=((1, 0), (0, 2), (0, 3)),
        endpoint_group_coordinates={0: (8, 6), 1: (4, 6), 2: (11, 10), 3: (13, 3)},
    )
    branch_types, branches = topology.classify_owned_endpoints(
        branch_support=foreground,
        cell_body_labels=np.zeros(foreground.shape, dtype=np.int32),
        merge_radius=2.95, outgrowth_width_px=2.95,
    )
    assert branches == {1: (0,)}
    np.testing.assert_array_equal(branch_types, [1, 1, 1])


def test_nearby_nonopposite_junctions_remain_a_branch_event():
    skeleton = np.zeros((70, 70), dtype=bool)
    first_junction = (32, 30)
    second_junction = (35, 34)
    for start, end in (
        (first_junction, second_junction),
        (first_junction, (32, 5)),
        (first_junction, (15, 28)),
        (second_junction, (35, 60)),
        (second_junction, (15, 38)),
    ):
        rows, columns = line(*start, *end)
        skeleton[rows, columns] = True
    cell_bodies = np.zeros(skeleton.shape, dtype=np.int32)
    cell_bodies[30:35, 3:9] = 1

    topology = _analyze_topology(
        skeleton,
        cell_bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=8.0,
        branch_support=skeleton,
    )

    assert topology.crossing_nodes == frozenset()
    assert topology.crossing_core_paths == frozenset()
    assert len(topology.branch_nodes_by_cell[1]) == 1


def test_neurite_morphology_is_soma_rooted_feature_bearing_forest():
    image = _with_separate_body_channel(_draw_fluorescent_neuron(branched=True))

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )
    cell_bodies = result[3][0]
    neurite_labels = result[4][1]
    morphology = result[-1]

    assert isinstance(morphology, SpatialGraph)
    morphology.require_directed_forest()
    assert morphology.name == "neurite_morphology"
    assert morphology.coordinate_spacing == SourceVoxelSpacing((1.0, 1.0))
    assert len(morphology.roots()) == 1
    assert len(morphology.edges) == len(morphology.nodes) - len(morphology.roots())
    assert morphology.roots()[0].feature_mapping() == {
        "label": 1,
        "neuron_label": 1,
        "node_role": "soma_attachment_root",
    }
    root_index = tuple(int(value) for value in morphology.roots()[0].coordinates)
    assert cell_bodies[root_index] == 0
    assert ndi.binary_dilation(cell_bodies == 1)[root_index]
    assert not np.any((neurite_labels > 0) & (cell_bodies > 0))
    expected_edge_features = {
        "label",
        "neuron_label",
        "coordinate_unit",
        "branch_distance",
        "euclidean_distance",
        "tortuosity",
        "distance_from_soma",
        "branch_type",
    }
    for edge in morphology.edges:
        features = edge.feature_mapping()
        assert set(features) == expected_edge_features
        assert features["label"] == features["neuron_label"] == 1
        assert features["branch_distance"] > 0
        assert features["euclidean_distance"] > 0
        assert features["tortuosity"] >= 1.0
        assert features["distance_from_soma"] >= 0
        coordinates = np.rint(edge.coordinates).astype(int)
        assert not np.any(cell_bodies[tuple(coordinates.T)] > 0)


@pytest.mark.parametrize("branched", [False, True])
@pytest.mark.parametrize("pixel_size", [0.5, 1.0, 1.3556])
def test_cell_lengths_measure_the_published_owned_paths(branched, pixel_size):
    image = _with_separate_body_channel(_draw_fluorescent_neuron(branched=branched))
    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=MetaXpressCellBodySettings(
            approximate_max_width=30.0 * pixel_size,
            minimum_area=100.0 * pixel_size**2,
            intensity_above_local_background=100.0,
            channel_index=0,
        ),
        outgrowth=MetaXpressOutgrowthSettings(
            maximum_width=3.0 * pixel_size,
            intensity_above_local_background=100.0,
            minimum_cell_growth_to_log_as_significant=20.0,
        ),
        pixel_size=pixel_size,
    )
    morphology = result[-1]
    cells = _rows(result[2])
    assert cells
    for cell in cells:
        owned_lengths = [
            edge.feature_mapping()["branch_distance"]
            for edge in morphology.edges
            if edge.feature_mapping()["neuron_label"] == cell["cell"]
        ]
        assert owned_lengths
        assert cell["total_outgrowth"] == pytest.approx(sum(owned_lengths))
        assert cell["mean_process_length"] == pytest.approx(
            cell["total_outgrowth"] / cell["processes"]
        )
        assert 0 <= cell["median_process_length"] <= cell["max_process_length"]
        assert cell["max_process_length"] <= cell["total_outgrowth"]
        # At least ceil(N / 2) nonnegative values are at least their median.
        assert cell["median_process_length"] * ((cell["processes"] + 1) // 2) <= (
            cell["total_outgrowth"] + 1e-8
        )


def test_neurite_morphology_provenance_selects_the_neurite_plane():
    image = _with_separate_body_channel(_draw_fluorescent_neuron(branched=True))

    morphology = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )[-1]

    assert morphology.source_plane_index == 1


def test_neurite_morphology_breaks_cycle_without_dropping_path_geometry():
    path_coordinates = (
        np.array([[8, 8], [8, 20]], dtype=int),
        np.array([[8, 20], [20, 20]], dtype=int),
        np.array([[20, 20], [8, 8]], dtype=int),
    )
    topology = _TopologyResult(
        path_owners=np.ones(3, dtype=np.int32),
        path_distances=np.array([0.0, 12.0, 12.0]),
        coordinate_scale=1.0,
        path_coordinates=path_coordinates,
        path_endpoint_groups=((1, 2), (2, 3), (3, 1)),
        path_branch_types=np.full(3, 2, dtype=np.int32),
        endpoint_group_coordinates={
            1: (8.0, 8.0),
            2: (8.0, 20.0),
            3: (20.0, 20.0),
        },
        transitions={0: (1, 2), 1: (0, 2), 2: (0, 1)},
        root_paths_by_cell={1: (0, 2)},
        branch_nodes_by_cell={},
        resolved_crossings=(),
    )
    cell_bodies = np.zeros((32, 32), dtype=np.int32)
    cell_bodies[6:11, 6:11] = 1

    morphology = _build_neurite_morphology_graph(
        topology,
        cell_bodies,
        coordinate_spacing=SourceVoxelSpacing((1.0, 1.0)),
        outgrowth_width_px=3.0,
    )

    morphology.require_directed_forest()
    assert len(morphology.nodes) == 4
    assert len(morphology.edges) == 3
    assert len(morphology.roots()) == 1
    assert (
        sum(
            node.feature_mapping().get("node_role") == "cycle_break"
            for node in morphology.nodes
        )
        == 1
    )
    assert {
        tuple(int(value) for value in coordinate)
        for edge in morphology.edges
        for coordinate in edge.coordinates
    } >= {
        tuple(int(value) for value in coordinate)
        for path in path_coordinates
        for coordinate in path
    }


def test_neurite_morphology_does_not_fabricate_links_between_components():
    topology = _TopologyResult(
        path_owners=np.ones(2, dtype=np.int32),
        path_distances=np.zeros(2, dtype=float),
        coordinate_scale=1.0,
        path_coordinates=(
            np.array([[12, 12], [12, 20]], dtype=int),
            np.array([[14, 12], [24, 12]], dtype=int),
        ),
        path_endpoint_groups=((1, 2), (3, 4)),
        path_branch_types=np.zeros(2, dtype=np.int32),
        endpoint_group_coordinates={
            1: (12.0, 12.0),
            2: (12.0, 20.0),
            3: (14.0, 12.0),
            4: (24.0, 12.0),
        },
        transitions={0: (), 1: ()},
        root_paths_by_cell={1: (0, 1)},
        branch_nodes_by_cell={},
        resolved_crossings=(),
    )
    cell_bodies = np.zeros((32, 32), dtype=np.int32)
    cell_bodies[10:17, 9:14] = 1

    morphology = _build_neurite_morphology_graph(
        topology,
        cell_bodies,
        coordinate_spacing=SourceVoxelSpacing((1.0, 1.0)),
        outgrowth_width_px=3.0,
    )

    assert len(morphology.roots()) == 2
    assert len(morphology.edges) == 2
    assert {edge.source.node_id for edge in morphology.edges} == {
        root.node_id for root in morphology.roots()
    }
    for edge in morphology.edges:
        segment_lengths = np.linalg.norm(np.diff(edge.coordinates, axis=0), axis=1)
        assert edge.feature_mapping()["branch_distance"] == pytest.approx(
            float(segment_lengths.sum())
        )
        assert tuple(edge.coordinates[0]) in {(12.0, 12.0), (14.0, 12.0)}


def test_disconnected_neurites_are_absent_from_owned_output_and_measurements():
    baseline_image = _with_separate_body_channel(_draw_fluorescent_neuron())
    image = baseline_image.copy()
    rows, columns = line(20, 50, 20, 110)
    image[1, rows, columns] = 700

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )
    baseline = _implementation()(
        baseline_image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )

    assert not result[4][1, 20, 80]
    assert result[4][1, 64, 80]
    assert _rows(result[1])[0]["total_outgrowth"] == pytest.approx(
        _rows(baseline[1])[0]["total_outgrowth"]
    )


def test_public_pruning_reports_deliberate_removal_separately_from_rooting_loss():
    # A single lateral arm is a T junction, not the four-arm crossing in the
    # general branched fixture. Use the same local-support mode as the real run.
    neurites = _draw_fluorescent_neuron()
    neurites[0, 58:65, 75] = 700
    image = _with_separate_body_channel(neurites)
    results = [
        _implementation()(
            image, neurite_channel_index=1,
            cell_body=_cell_body_settings(channel_index=0),
            outgrowth=replace(_outgrowth_settings(), minimum_branch_length=minimum,
                              enhance_neurites=False),
            pixel_size=1.0,
        ) for minimum in (0, 10)
    ]
    baseline, pruned = (_rows(result[1])[0] for result in results)
    assert baseline['branch_pruned_trace_pixels'] == 0
    assert pruned['branch_pruned_trace_pixels'] > 0
    assert baseline['final_topology_owned_trace_pixels'] == pruned['final_topology_owned_trace_pixels']
    assert baseline['final_topology_dropped_trace_pixels'] == pruned['final_topology_dropped_trace_pixels']
    assert pruned['published_owned_trace_pixels'] == (
        pruned['final_topology_owned_trace_pixels'] - pruned['branch_pruned_trace_pixels']
    )
    assert pruned['total_outgrowth'] < baseline['total_outgrowth']
    assert pruned['total_branches'] < baseline['total_branches']
    assert pruned['number_of_cells'] == baseline['number_of_cells']


def test_explicit_body_nuclear_and_neurite_channels_are_aligned():
    neurite_image = _draw_fluorescent_neuron()[0]
    body_image = np.zeros_like(neurite_image)
    rows, columns = disk((64, 20), 9, shape=body_image.shape)
    body_image[rows, columns] = 1000
    nucleus_image = np.zeros_like(neurite_image)
    rows, columns = disk((64, 20), 5, shape=nucleus_image.shape)
    nucleus_image[rows, columns] = 1200
    image = np.stack((nucleus_image, body_image, neurite_image))

    (
        _,
        summary_rows,
        cell_rows,
        cell_bodies,
        neurite_labels,
        neurons,
        nuclei,
        candidate_mask,
        unrooted_residual,
        secondary_ownership,
        topology_dropped_trace,
        topology_added_trace,
        *admission_planes,
        morphology,
    ) = _implementation()(
        image,
        neurite_channel_index=2,
        cell_body=_cell_body_settings(channel_index=1),
        outgrowth=_outgrowth_settings(),
        use_nuclear_stain=True,
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=0,
            approx_min_width=6.0,
            approx_max_width=14.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    summary = _rows(summary_rows)[0]
    assert summary["number_of_cells"] == 1
    assert summary["neurite_channel_index"] == 2
    assert summary["cell_body_channel_index"] == 1
    assert summary["nuclear_channel_index"] == 0
    assert {row["slice_index"] for row in _rows(cell_rows)} == {1}
    assert cell_bodies.shape == neurite_labels.shape == nuclei.shape == image.shape
    assert cell_bodies[1].max() == 1
    assert np.count_nonzero(cell_bodies[[0, 2]]) == 0
    assert neurite_labels[2].max() == 1
    assert np.count_nonzero(neurite_labels[[0, 1]]) == 0
    assert neurons[2].max() == 1
    assert neurons[2, 64, 20] == 1
    assert neurons[2, 64, 80] == 1
    assert np.count_nonzero(neurons[[0, 1]]) == 0
    assert nuclei[0].max() == 1
    assert np.count_nonzero(nuclei[[1, 2]]) == 0
    assert isinstance(morphology, SpatialGraph)
    assert candidate_mask.source_indices == (2,)
    assert unrooted_residual.source_indices == (2,)
    assert secondary_ownership.source_indices == (2,)
    assert topology_dropped_trace.source_indices == (2,)
    assert topology_added_trace.source_indices == (2,)
    assert np.asarray(candidate_mask).shape == (1, *image.shape[1:])
    assert np.asarray(unrooted_residual).shape == (1, *image.shape[1:])
    assert np.asarray(secondary_ownership).shape == (1, *image.shape[1:])
    assert np.asarray(topology_dropped_trace).shape == (1, *image.shape[1:])
    assert np.asarray(topology_added_trace).shape == (1, *image.shape[1:])
    assert len(admission_planes) == len(
        NeuriteAdmissionPlanes.artifact_specs() + NeuriteOwnershipPlanes.artifact_specs()
    )
    for plane in admission_planes:
        assert plane.source_indices == (2,)
        assert np.asarray(plane).shape == (1, *image.shape[1:])
    assert not np.any(np.asarray(topology_dropped_trace)[0] & (cell_bodies[1] > 0))
    assert np.all(np.asarray(unrooted_residual) <= np.asarray(candidate_mask))
    assert not np.any(np.asarray(unrooted_residual)[0] & (cell_bodies[1] > 0))
    candidate_neurite = np.asarray(candidate_mask)[0].astype(bool) & (
        cell_bodies[1] == 0
    )
    residual = np.asarray(unrooted_residual)[0].astype(bool)
    secondary_owned_residual = residual & (np.asarray(secondary_ownership)[0] > 0)
    assert summary["candidate_mask_pixels"] == np.count_nonzero(candidate_neurite)
    assert summary["rooted_candidate_mask_pixels"] == np.count_nonzero(
        candidate_neurite & (neurons[2] > 0)
    )
    assert summary["unrooted_residual_pixels"] == np.count_nonzero(residual)
    assert summary["secondary_owned_residual_pixels"] == np.count_nonzero(
        secondary_owned_residual
    )
    assert summary["secondary_unowned_residual_pixels"] == np.count_nonzero(
        residual & ~secondary_owned_residual
    )
    assert summary["secondary_owned_residual_fraction"] == pytest.approx(
        np.count_nonzero(secondary_owned_residual) / np.count_nonzero(residual)
        if np.any(residual)
        else 0.0
    )
    assert (
        summary["rooted_candidate_trace_pixels"]
        + summary["unrooted_candidate_trace_pixels"]
        == summary["candidate_trace_pixels"]
    )
    assert summary["rooted_candidate_trace_yield"] == pytest.approx(
        summary["rooted_candidate_trace_pixels"] / summary["candidate_trace_pixels"]
        if summary["candidate_trace_pixels"]
        else 0.0
    )
    assert (
        summary["secondary_owned_unrooted_trace_pixels"]
        + summary["secondary_unowned_unrooted_trace_pixels"]
        == summary["unrooted_candidate_trace_pixels"]
    )
    assert (
        summary["initial_topology_owned_trace_pixels"]
        <= summary["secondary_adopted_trace_pixels"]
    )
    assert summary["published_owned_trace_pixels"] == np.count_nonzero(
        neurite_labels[2]
    )
    assert (
        summary["published_owned_trace_pixels"]
        == summary["final_topology_owned_trace_pixels"] - summary["branch_pruned_trace_pixels"]
    )
    assert summary["final_topology_dropped_trace_pixels"] == np.count_nonzero(
        np.asarray(topology_dropped_trace)
    )
    assert (
        summary["final_topology_dropped_crossing_support_trace_pixels"]
        <= summary["final_topology_dropped_trace_pixels"]
    )
    assert (
        summary["final_topology_dropped_unrooted_path_trace_pixels"]
        + summary["final_topology_dropped_unrepresented_trace_pixels"]
        == summary["final_topology_dropped_trace_pixels"]
    )
    assert (
        summary["final_topology_dropped_physically_rooted_path_trace_pixels"]
        + summary["final_topology_dropped_physically_unrooted_path_trace_pixels"]
        == summary["final_topology_dropped_unrooted_path_trace_pixels"]
    )
    assert summary["final_topology_added_trace_pixels"] == np.count_nonzero(
        np.asarray(topology_added_trace)
    )
    assert (
        summary["final_topology_added_trace_pixels"]
        <= summary["crossing_core_trace_pixels"]
    )


def test_expanded_ownership_preserves_response_repaired_trace_support():
    final_trace = np.zeros((11, 11), dtype=np.int32)
    final_trace[5, 2:9] = 1
    earlier_detector_foreground = final_trace > 0
    earlier_detector_foreground[5, 4:7] = False

    expanded = _expand_skeleton_ownership(
        final_trace, earlier_detector_foreground, outgrowth_width_px=6.0
    )

    np.testing.assert_array_equal(
        expanded[final_trace > 0], final_trace[final_trace > 0]
    )
    assert not np.any(expanded[~(earlier_detector_foreground | (final_trace > 0))])


def test_filled_two_neuron_crossing_keeps_the_same_owners_as_final_traces():
    image = np.zeros((2, 128, 128), dtype=np.uint16)
    for center in ((64, 20), (20, 75)):
        rr, cc = disk(center, 9, shape=image.shape[1:])
        image[:, rr, cc] = 1000
    for start, end in (((64, 28), (64, 115)), ((28, 75), (115, 75))):
        rr, cc = line(*start, *end)
        image[1, rr, cc] = 700

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )
    summary = _rows(result[1])[0]
    bodies, traces, neurons = result[3][0], result[4][1], result[5][1]
    horizontal_owner = bodies[64, 20]
    vertical_owner = bodies[20, 75]

    assert horizontal_owner > 0 and vertical_owner > 0
    assert horizontal_owner != vertical_owner
    assert summary["resolved_crossovers"] == 1
    assert traces[64, 105] == horizontal_owner
    assert traces[105, 75] == vertical_owner
    assert traces[64, 75] in {horizontal_owner, vertical_owner}
    np.testing.assert_array_equal(neurons[traces > 0], traces[traces > 0])
    np.testing.assert_array_equal(neurons[bodies > 0], bodies[bodies > 0])


_CROSSING_SCENES = {
    # Each neuron: (body centre, neurite segments). Every neurite crosses
    # another neuron's; each is compared with itself drawn alone.
    "orthogonal": (
        ((64, 20), (((64, 28), (64, 115)),)),
        ((20, 75), (((28, 75), (115, 75)),)),
    ),
    "diagonal": (
        ((25, 25), (((32, 32), (115, 115)),)),
        ((25, 115), (((32, 108), (115, 25)),)),
    ),
    "one_neurite_crosses_two": (
        ((64, 12), (((64, 20), (64, 120)),)),
        ((15, 50), (((23, 50), (115, 50)),)),
        ((115, 90), (((107, 90), (12, 90)),)),
    ),
    "crossing_four_pixels_from_a_branch_point": (
        ((64, 20), (((64, 28), (64, 115)), ((64, 79), (44, 89)))),
        ((20, 75), (((28, 75), (115, 75)),)),
    ),
}


def _scene_image(neurons, bright_pixels=()):
    image = np.zeros((2, 128, 128), dtype=np.uint16)
    for centre, segments in neurons:
        rr, cc = disk(centre, 7, shape=image.shape[1:])
        image[:, rr, cc] = 1000
        for start, end in segments:
            rr, cc = line(*start, *end)
            image[1, rr, cc] = 700
    for pixel in bright_pixels:
        image[(1, *pixel)] = 1400
    return image


def _run_scene(neurons, bright_pixels=()):
    result = _implementation()(
        _scene_image(neurons, bright_pixels),
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )
    bodies = result[3][0]
    rows = {row["cell"]: row for row in _rows(result[2])}
    return result, [rows[int(bodies[centre])] for centre, _ in neurons]


@pytest.mark.parametrize("scene", sorted(_CROSSING_SCENES))
def test_crossing_neurons_measure_as_if_drawn_alone(scene):
    neurons = _CROSSING_SCENES[scene]
    result, together = _run_scene(neurons)
    summary = _rows(result[1])[0]
    crossing_count = {"one_neurite_crosses_two": 2}.get(scene, 1)
    assert summary["resolved_crossovers"] == crossing_count

    for neuron, row in zip(neurons, together):
        _, (alone,) = _run_scene((neuron,))
        # The crossing is a node both neurons' paths pass through, so neither
        # pays a detour: within one pixel step, and exact for these geometries.
        assert abs(row["total_outgrowth"] - alone["total_outgrowth"]) <= np.sqrt(2.0)
        assert row["total_outgrowth"] == pytest.approx(alone["total_outgrowth"])
        assert row["straightness"] == pytest.approx(alone["straightness"])
        assert row["processes"] == alone["processes"]
        assert row["branches"] == alone["branches"]

    # Both owners' graph paths traverse the same crossing pixel; the trace
    # image draws it once, for the lowest owner label.
    traces = result[4][1]
    classes = result[-2].data[0]
    values = NeuriteTopologyClass.value_table()
    crossing_pixels = np.argwhere(classes == values["crossing"])
    assert len(crossing_pixels) >= crossing_count
    edge_pixels_by_owner = defaultdict(set)
    for edge in result[-1].edges:
        owner = edge.feature_mapping()["neuron_label"]
        edge_pixels_by_owner[owner].update(map(tuple, np.rint(edge.coordinates).astype(int)))
    for pixel in map(tuple, crossing_pixels):
        owners = {owner for owner, pixels in edge_pixels_by_owner.items() if pixel in pixels}
        assert len(owners) >= 2
        assert traces[pixel] == min(owners)
    assert not np.any(
        (classes == values["branch_point"])
        & ndi.binary_dilation(classes == values["crossing"], iterations=2)
    )
    expected_branch_points = sum(row["branches"] for row in together)
    assert (np.count_nonzero(classes == values["branch_point"]) > 0) == (
        expected_branch_points > 0
    )


def test_crossing_signal_counts_for_every_neuron_passing_through_it():
    neurons = _CROSSING_SCENES["orthogonal"]
    crossing = (64, 75)
    _, together = _run_scene(neurons, bright_pixels=(crossing,))
    for neuron, row in zip(neurons, together):
        _, (alone,) = _run_scene((neuron,), bright_pixels=(crossing,))
        assert row["mean_outgrowth_intensity"] > 700.0
        assert row["mean_outgrowth_intensity"] == pytest.approx(
            alone["mean_outgrowth_intensity"]
        )


@pytest.mark.parametrize(
    "daughters",
    [
        # A T: the shaft ends where two collinear daughters leave (3 arms).
        (((40, 80), (88, 80)),),
        # Two daughters leaving one shaft point on opposite sides at 60°.
        (((64, 80), (43, 92)), ((64, 80), (85, 92))),
    ],
    ids=["T", "same_point_60_degrees"],
)
def test_single_neuron_bifurcation_is_not_a_crossing(daughters):
    shaft_end = (64, 80) if len(daughters) == 1 else (64, 120)
    neuron = ((64, 20), (((64, 28), shaft_end), *daughters))
    result, (row,) = _run_scene((neuron,))
    classes = result[-2].data[0]
    values = NeuriteTopologyClass.value_table()
    assert _rows(result[1])[0]["resolved_crossovers"] == 0
    assert not np.any(classes == values["crossing"])
    # Both daughters stay owned: the trace keeps their full length.
    traces = result[4][1]
    for start, end in daughters:
        rr, cc = line(*start, *end)
        assert np.count_nonzero(traces[rr, cc] == row["cell"]) >= len(rr) - 4
    if len(daughters) == 1:
        assert row["branches"] == 1
        assert np.any(classes == values["branch_point"])


def test_collinear_opposite_daughters_stay_an_unowned_crossing():
    """Open owner decision, default kept: a shaft with two collinear daughters
    leaving one point on opposite sides is the same image as an unrooted
    neurite crossing the shaft (``test_unrooted_crossing_arm_is_not_reported_as_a_branch``).
    It stays a crossing and the daughters stay unowned."""
    neuron = ((64, 20), (((64, 28), (64, 120)), ((40, 80), (88, 80))))
    result, (row,) = _run_scene((neuron,))
    assert row["branches"] == 0
    traces = result[4][1]
    assert np.count_nonzero(traces[:, 80]) == 1


def test_crossing_arms_adopted_after_the_first_topology_stay_joined():
    """Real-field pattern (N1b): the first topology leaves an unrooted neurite's
    crossing arms unowned; secondary adoption then gives them to the neuron
    it crosses. The final topology must route those arms through the crossing
    pixel too, not cut them off at the replaced span."""
    skeleton = np.zeros((128, 128), dtype=bool)
    bodies = np.zeros(skeleton.shape, dtype=np.int32)
    bodies[disk((64, 20), 7, shape=skeleton.shape)] = 1
    for start, end in (((64, 27), (64, 115)), ((20, 75), (110, 75))):
        skeleton[line(*start, *end)] = True
    topology = _analyze_topology(skeleton, bodies, 1.0, 3.0, branch_support=skeleton)
    assert len(topology.resolved_crossings) == 1
    unrooted = [path for path, coordinates in enumerate(topology.path_coordinates)
                if np.all(coordinates[:, 1] == 75)]
    assert unrooted and not np.any(topology.path_owners[unrooted])

    adopted = np.where(skeleton & (bodies == 0), 1, 0).astype(np.int32)
    final = _analyze_owned_topology(
        adopted, bodies, 1.0, 3.0, crossing_topology=topology, branch_support=skeleton,
    )
    rendered = _render_owned_skeleton(skeleton.shape, final)
    assert np.count_nonzero(rendered[:, 75]) == np.count_nonzero(skeleton[:, 75])
    # The shaft (88 px) and the adopted neurite (90 px) both count, crossing
    # once through the shared pixel.
    assert final.path_lengths[final.path_owners == 1].sum() == pytest.approx(178.0)


def test_final_neurons_project_rooted_trace_ownership(monkeypatch):
    image = _with_separate_body_channel(_draw_fluorescent_neuron(branched=True))

    def broad_secondary_ownership(admission, primary_labels, **_kwargs):
        del primary_labels
        return np.ones(admission.mask.shape, dtype=np.int32)

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth."
        "_propagate_neurite_owner_regions",
        broad_secondary_ownership,
    )

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )

    bodies = result[3][0]
    traces = result[4][1]
    neurons = result[5][1]
    np.testing.assert_array_equal(neurons[bodies > 0], bodies[bodies > 0])
    np.testing.assert_array_equal(neurons[traces > 0], traces[traces > 0])
    assert np.count_nonzero(neurons) > np.count_nonzero(traces)
    expected_owners = set(np.unique(bodies)) | set(np.unique(traces))
    assert set(np.unique(neurons)) == expected_owners
    # Deliberately broad secondary propagation is detection evidence only. The
    # published neuron labels remain bounded to soma-rooted trace ownership.
    assert np.count_nonzero(neurons) < neurons.size


def test_neurite_candidate_and_cell_body_growth_thresholds_are_independent():
    engine = CELLPROFILER_NEURITE_ENGINE_PROFILE
    permissive_candidate_factor = 0.05

    assert (
        engine.threshold_kwargs(
            correction_factor=permissive_candidate_factor,
        )["threshold_correction_factor"]
        == permissive_candidate_factor
    )
    assert (
        engine.secondary_kwargs()["threshold_correction_factor"]
        == engine.secondary_ownership_threshold_correction_factor
    )
    assert permissive_candidate_factor < (
        engine.secondary_ownership_threshold_correction_factor
    )


@pytest.mark.parametrize("correction_factor", [0.0, -0.1, np.inf, np.nan])
def test_outgrowth_settings_reject_invalid_candidate_threshold_correction_factor(
    correction_factor,
):
    settings = MetaXpressOutgrowthSettings(
        candidate_threshold_correction_factor=correction_factor,
    )

    with pytest.raises(
        ValueError,
        match="candidate_threshold_correction_factor must be > 0",
    ):
        settings.validate()


@pytest.mark.parametrize("seed_factor", [0.0, -0.1, np.inf, np.nan])
def test_outgrowth_settings_reject_invalid_hysteresis_seed_factor(seed_factor):
    settings = MetaXpressOutgrowthSettings(
        candidate_hysteresis_seed_correction_factor=seed_factor,
    )

    with pytest.raises(
        ValueError,
        match="candidate_hysteresis_seed_correction_factor must be > 0",
    ):
        settings.validate()


def test_outgrowth_settings_reject_seed_more_permissive_than_candidates():
    settings = MetaXpressOutgrowthSettings(
        candidate_threshold_correction_factor=0.25,
        candidate_hysteresis_seed_correction_factor=0.20,
    )

    with pytest.raises(
        ValueError,
        match="seed_correction_factor must be >=",
    ):
        settings.validate()


def test_seeded_candidate_components_keep_only_components_with_strict_seeds():
    candidates = np.zeros((24, 32), dtype=bool)
    candidates[4, 3:14] = True
    candidates[12, 3:14] = True
    candidates[20, 3:14] = True
    seeds = np.zeros(candidates.shape, dtype=bool)
    seeds[4, 8] = True
    seeds[20, 8] = True
    seeds[0, 0] = True

    retained = _seeded_candidate_components(candidates, seeds)

    assert np.all(retained[4, 3:14])
    assert not np.any(retained[12, 3:14])
    assert np.all(retained[20, 3:14])
    assert not retained[0, 0]


def test_overwide_nuclear_guided_foreground_is_not_a_cell_body():
    image = np.zeros((2, 128, 128), dtype=np.uint16)
    rows, columns = disk((64, 20), 9, shape=image.shape[1:])
    image[0, rows, columns] = 1000
    rows, columns = line(64, 28, 64, 115)
    image[0, rows, columns] = 700
    image[0, 20:65, 70:115] = 1000

    rows, columns = disk((64, 20), 5, shape=image.shape[1:])
    image[1, rows, columns] = 1200
    rows, columns = disk((42, 92), 5, shape=image.shape[1:])
    image[1, rows, columns] = 1200

    _, summary_rows, _, cell_bodies, _, _, nuclei, *_ = _implementation()(
        image,
        cell_body=_cell_body_settings(),
        outgrowth=_outgrowth_settings(),
        use_nuclear_stain=True,
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=1,
            approx_min_width=6.0,
            approx_max_width=14.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    assert nuclei[1].max() == 2
    assert _rows(summary_rows)[0]["number_of_cells"] == 1
    assert cell_bodies[0].max() == 1
    assert cell_bodies[0, 64, 20] == 1
    assert cell_bodies[0, 42, 92] == 0


def test_transmission_mode_detects_dark_cell_and_neurite():
    fluorescence = _draw_fluorescent_neuron()[0]
    transmission = np.full(fluorescence.shape, 2000, dtype=np.uint16)
    transmission[fluorescence > 0] = 500

    _, summary_rows, cell_rows, _, _, _, _, *_ = _implementation()(
        transmission[None, ...],
        illumination=NeuriteIllumination.TRANSMISSION,
        cell_body=_cell_body_settings(),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )

    assert _rows(summary_rows)[0]["number_of_cells"] == 1
    assert _rows(summary_rows)[0]["total_processes"] > 0
    assert _rows(cell_rows)[0]["total_outgrowth"] > 60.0


def test_cell_rows_do_not_remeasure_owned_paths_with_cp_seed_propagation(monkeypatch):
    from importlib import import_module

    image = _with_separate_body_channel(_draw_fluorescent_neuron())

    def forbidden_remeasurement(*args, **kwargs):
        raise AssertionError(
            "Final owned topology must not be reassigned by seed propagation"
        )

    monkeypatch.setattr(
        import_module("openhcs.processing.backends.cellprofiler.skeleton"),
        "measure_object_skeleton",
        forbidden_remeasurement,
    )
    _, summary_rows, cell_rows, _, _, _, _, *_ = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=MetaXpressCellBodySettings(
            approximate_max_width=40.0,
            minimum_area=40.0,
            intensity_above_local_background=100.0,
            channel_index=0,
        ),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )

    summary = _rows(summary_rows)[0]
    cell = _rows(cell_rows)[0]
    assert cell["total_outgrowth"] > 60.0
    assert cell["processes"] == 1
    assert cell["mean_process_length"] == cell["median_process_length"]
    assert cell["median_process_length"] == cell["max_process_length"]
    assert cell["max_process_length"] == cell["total_outgrowth"]
    assert cell["branches"] == 0
    assert summary["total_outgrowth"] == cell["total_outgrowth"]
    assert summary["total_processes"] == cell["processes"]
    assert summary["total_branches"] == cell["branches"]


def test_explicit_same_body_channel_remains_valid_and_bounds_are_checked():
    image = _draw_fluorescent_neuron()
    result = _implementation()(
        image,
        neurite_channel_index=0,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        pixel_size=1.0,
    )

    assert _rows(result[1])[0]["cell_body_channel_index"] == 0
    with pytest.raises(ValueError, match="cell_body.channel_index"):
        _implementation()(
            image,
            cell_body=_cell_body_settings(channel_index=1),
            pixel_size=1.0,
        )


def test_body_and_nuclear_channel_may_be_shared():
    neurite_image = _draw_fluorescent_neuron()[0]
    body_and_nucleus = np.zeros_like(neurite_image)
    rows, columns = disk((64, 20), 9, shape=body_and_nucleus.shape)
    body_and_nucleus[rows, columns] = 1200
    image = np.stack((body_and_nucleus, neurite_image))

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        use_nuclear_stain=True,
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=0,
            approx_min_width=6.0,
            approx_max_width=20.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    assert _rows(result[1])[0]["number_of_cells"] == 1
    assert result[3][0].max() == 1
    assert result[6][0].max() == 1


def test_nuclear_body_mode_rejects_non_neuronal_dapi_seed_and_unowned_signal():
    image = np.zeros((2, 160, 160), dtype=np.uint16)
    for center in ((80, 25), (35, 105)):
        rows, columns = disk(center, 9, shape=image.shape[1:])
        image[0, rows, columns] = 1200

    rows, columns = disk((80, 25), 9, shape=image.shape[1:])
    image[1, rows, columns] = 1200
    rows, columns = line(80, 33, 80, 130)
    image[1, rows, columns] = 700
    rows, columns = line(35, 123, 35, 150)
    image[1, rows, columns] = 900

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=_outgrowth_settings(),
        use_nuclear_stain=True,
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=0,
            approx_min_width=6.0,
            approx_max_width=20.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    summary = _rows(result[1])[0]
    assert summary["number_of_cells"] == 1
    assert result[3][0, 80, 25] == 1
    assert result[3][0, 35, 105] == 0
    assert result[5][1, 80, 100] == 1
    assert {row["cell"] for row in _rows(result[2])} == {1}
    for row in _rows(result[2]):
        assert np.any(result[4][1] == row["cell"])
        assert row["total_outgrowth"] > 0
    graph_pixels = np.zeros(image.shape[1:], dtype=bool)
    for edge in result[-1].edges:
        coordinates = np.rint(edge.coordinates).astype(int)
        for start, end in zip(coordinates[:-1], coordinates[1:]):
            rows, columns = line(start[0], start[1], end[0], end[1])
            graph_pixels[rows, columns] = True
    assert np.all(
        ~result[4][1].astype(bool)
        | ndi.binary_dilation(graph_pixels, structure=np.ones((3, 3), dtype=bool))
    )


def test_nuclear_seeds_fill_bounded_signal_bodies_and_keep_zero_growth_cell(
    monkeypatch,
):
    image = np.zeros((2, 160, 160), dtype=np.uint16)
    for center in ((80, 25), (35, 105)):
        rows, columns = disk(center, 5, shape=image.shape[1:])
        image[0, rows, columns] = 1200
        rows, columns = disk(center, 9, shape=image.shape[1:])
        image[1, rows, columns] = 1200
    rows, columns = line(80, 33, 80, 130)
    image[1, rows, columns] = 700

    def reject_discarded_body_segmentation(*args, **kwargs):
        raise AssertionError("nuclear-seeded mode must build directly from its seeds")

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth."
        "_identify_cell_bodies_cellprofiler",
        reject_discarded_body_segmentation,
    )

    def reject_hidden_secondary_threshold(*args, **kwargs):
        raise AssertionError(
            "nuclear-seeded soma admission must use the declared body contract"
        )

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth."
        "_identify_cell_body_growth_regions_cellprofiler",
        reject_hidden_secondary_threshold,
    )

    result = _implementation()(
        image,
        neurite_channel_index=1,
        cell_body=_cell_body_settings(channel_index=1),
        outgrowth=_outgrowth_settings(),
        use_nuclear_stain=True,
        nuclear_stain=MetaXpressNuclearSettings(
            channel_index=0,
            approx_min_width=6.0,
            approx_max_width=14.0,
            intensity_above_local_background=200.0,
        ),
        pixel_size=1.0,
    )

    summary = _rows(result[1])[0]
    cell_rows = _rows(result[2])
    cell_bodies = result[3]
    neurites = result[4]
    nuclei = result[6]
    assert summary["number_of_cells"] == 2
    assert np.count_nonzero(cell_bodies[0]) == 0
    assert cell_bodies[1].max() == 2
    assert nuclei[0].max() == 2
    assert np.count_nonzero(nuclei[1]) == 0
    # The soma used to swallow this thin extension until x41. Keep the broad
    # nucleated core, assign the exposed shaft to neurites, and measure the
    # actual published graph rather than the old leaking-mask length.
    assert cell_bodies[1, 80, 25] > 0
    assert cell_bodies[1, 80, 37] == 0
    assert neurites[1, 80, 37] > 0
    for owner in (1, 2):
        components, count = ndi.label(
            cell_bodies[1] == owner, structure=np.ones((3, 3), dtype=bool),
        )
        assert count == 1
        assert np.any((components > 0) & (nuclei[0] == owner))
    lengths = sorted(row["total_outgrowth"] for row in cell_rows)
    assert lengths[0] == 0.0
    assert lengths[1] > 89.0
    assert lengths[1] == pytest.approx(sum(
        edge.feature_mapping()["branch_distance"] for edge in result[-1].edges
    ))
    zero_growth_cell = next(
        row["cell"] for row in cell_rows if row["total_outgrowth"] == 0.0
    )
    assert not np.any(neurites[1] == zero_growth_cell)
    assert zero_growth_cell not in {
        edge.feature_mapping()["neuron_label"] for edge in result[-1].edges
    }
    assert not np.any((cell_bodies[1] > 0) & (neurites[1] > 0))
    assert result[5][1, 35, 140] == 0


def test_neurite_owner_regions_propagate_only_through_declared_signal_support():
    response = np.zeros((32, 32), dtype=float)
    response[16, 3:29] = 150.0
    response[4:17, 3] = 150.0
    bodies = np.zeros(response.shape, dtype=np.int32)
    bodies[4, 3] = 1
    bodies[16, 28] = 2

    owner_regions = _propagate_neurite_owner_regions(
        _declared_shaft_admission(response),
        bodies,
        minimum_response=100.0,
    )

    assert owner_regions[4, 3] == 1
    assert owner_regions[16, 28] == 2
    assert np.all(owner_regions[4:17, 3] == 1)
    assert np.all(owner_regions[response < 100.0] == 0)
    assert set(np.unique(owner_regions)) == {0, 1, 2}


def test_bright_signal_body_does_not_rethreshold_accepted_shaft_ownership():
    image = _draw_fluorescent_neuron()
    image[image == 1000] = 45000
    result = _implementation()(
        image,
        neurite_channel_index=0,
        cell_body=_cell_body_settings(channel_index=0),
        outgrowth=replace(_outgrowth_settings(), enhance_neurites=False),
        use_nuclear_stain=False,
        pixel_size=1.0,
    )
    bodies, traces, candidate, owners = (
        result[3][0], result[4][0], result[7].data[0], result[9].data[0]
    )
    body_owner = bodies[64, 20]
    assert body_owner > 0
    assert np.all(candidate[64, 40:110])
    assert np.all(owners[64, 40:110] == body_owner)
    assert np.all(traces[64, 40:110] == body_owner)
    assert owners[20, 20] == 0
    assert traces[20, 20] == 0


def test_provisional_owner_cannot_reach_a_shaft_through_unadmitted_background():
    response = np.zeros((32, 32), dtype=float)
    response[16, 3:29] = 150.0
    response[4:17, 15] = 150.0
    bodies = np.zeros(response.shape, dtype=np.int32)
    bodies[16, 3] = 1
    bodies[4, 15] = 2
    support = np.zeros(response.shape, dtype=bool)
    support[16, 3:29] = True
    owner_regions = _propagate_neurite_owner_regions(
        _declared_shaft_admission(response, support), bodies,
        minimum_response=100.0,
    )
    assert np.all(owner_regions[16, 3:29] == 1)
    assert owner_regions[4, 15] == 2
    assert owner_regions[12, 15] == 0


def test_signal_body_derivation_bounds_each_seed_distance_transform(monkeypatch):
    shape = (512, 512)
    seeds = np.zeros(shape, dtype=np.int32)
    image = np.zeros(shape, dtype=np.uint16)
    for owner, center in (
        (1, (80, 80)),
        (2, (430, 430)),
    ):
        rows, columns = disk(center, 4, shape=shape)
        seeds[rows, columns] = owner
        rows, columns = disk(center, 12, shape=shape)
        image[rows, columns] = 1200

    observed_shapes = []
    distance_transform = ndi.distance_transform_edt

    def record_distance_transform(array, *args, **kwargs):
        observed_shapes.append(array.shape)
        return distance_transform(array, *args, **kwargs)

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth."
        "ndi.distance_transform_edt",
        record_distance_transform,
    )

    bodies = _derive_signal_cell_bodies(
        seeds,
        image,
        _cell_body_settings(channel_index=1),
        1.0,
        bright_objects=True,
        maximum_shaft_width_px=MetaXpressOutgrowthSettings().maximum_width_px(1.0),
    )

    assert set(np.unique(bodies)) == {0, 1, 2}
    assert observed_shapes[0] == shape
    # Only the shared foreground transform is full-frame. Nearest-seed,
    # medial support, nuclear distance and body qualification stay bounded.
    assert all(
        rows < shape[0] and columns < shape[1] for rows, columns in observed_shapes[1:]
    )


def test_signal_body_derivation_partitions_shared_signal_by_nearest_nucleus():
    shape = (72, 72)
    seeds = np.zeros(shape, dtype=np.int32)
    for owner, center in ((1, (36, 25)), (2, (36, 47))):
        rows, columns = disk(center, 4, shape=shape)
        seeds[rows, columns] = owner
    image = np.zeros(shape, dtype=np.uint16)
    rows, columns = disk((36, 36), 20, shape=shape)
    image[rows, columns] = 1200

    bodies = _derive_signal_cell_bodies(
        seeds,
        image,
        _cell_body_settings(channel_index=1),
        1.0,
        bright_objects=True,
        maximum_shaft_width_px=MetaXpressOutgrowthSettings().maximum_width_px(1.0),
    )

    assert set(np.unique(bodies)) == {0, 1, 2}
    assert bodies[36, 28] == 1
    assert bodies[36, 44] == 2
    assert np.count_nonzero(bodies == 1) > 100
    assert np.count_nonzero(bodies == 2) > 100


def test_signal_body_derivation_qualifies_short_axis_not_centroid_extent():
    shape = (96, 96)
    seeds = np.zeros(shape, dtype=np.int32)
    seeds[44:52, 20:76] = 1
    image = np.zeros(shape, dtype=np.uint16)
    image[43:53, 10:86] = 1200

    bodies = _derive_signal_cell_bodies(
        seeds,
        image,
        MetaXpressCellBodySettings(
            approximate_max_width=20.0,
            minimum_area=10.0,
            intensity_above_local_background=100.0,
            channel_index=1,
            # This fixture tests the upper extent; its thin rectangular body
            # does not meet the independently tested default lower-size gate.
            minimum_inscribed_diameter_px=0.0,
        ),
        1.0,
        bright_objects=True,
        maximum_shaft_width_px=MetaXpressOutgrowthSettings().maximum_width_px(1.0),
    )

    coordinates = np.argwhere(bodies == 1)
    assert np.ptp(coordinates[:, 0]) <= 20
    assert np.ptp(coordinates[:, 1]) > 20
    assert np.all(bodies[seeds == 1] == 1)


def test_signal_body_derivation_rejects_nearby_signal_without_nuclear_overlap(
    monkeypatch,
):
    shape = (64, 64)
    seeds = np.zeros(shape, dtype=np.int32)
    rows, columns = disk((32, 32), 4, shape=shape)
    seeds[rows, columns] = 1
    response = np.zeros(shape, dtype=float)
    rows, columns = disk((32, 43), 4, shape=shape)
    response[rows, columns] = 200.0
    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth."
        "local_background_response",
        lambda *args, **kwargs: response,
    )

    bodies = _derive_signal_cell_bodies(
        seeds,
        response,
        MetaXpressCellBodySettings(
            approximate_max_width=30.0,
            minimum_area=10.0,
            intensity_above_local_background=100.0,
            channel_index=1,
        ),
        1.0,
        bright_objects=True,
        maximum_shaft_width_px=MetaXpressOutgrowthSettings().maximum_width_px(1.0),
    )

    assert not np.any(bodies)


def test_signal_body_derivation_reapplies_minimum_area_after_shared_pixel_overwrite():
    shape = (72, 72)
    seeds = np.zeros(shape, dtype=np.int32)
    for owner, center in ((1, (36, 25)), (2, (36, 47))):
        rows, columns = disk(center, 4, shape=shape)
        seeds[rows, columns] = owner
    image = np.zeros(shape, dtype=np.uint16)
    rows, columns = disk((36, 36), 20, shape=shape)
    image[rows, columns] = 1200

    bodies = _derive_signal_cell_bodies(
        seeds,
        image,
        MetaXpressCellBodySettings(
            approximate_max_width=30.0,
            minimum_area=500.0,
            intensity_above_local_background=100.0,
            channel_index=1,
        ),
        1.0,
        bright_objects=True,
        maximum_shaft_width_px=MetaXpressOutgrowthSettings().maximum_width_px(1.0),
    )

    body_areas = np.bincount(bodies.ravel(), minlength=3)
    assert body_areas[1] == 0
    assert body_areas[2] >= 500


def test_cell_body_contract_bounds_each_object_distance_transform(monkeypatch):
    shape = (512, 512)
    labels = np.zeros(shape, dtype=np.int32)
    response = np.full(shape, 150.0)
    labels[0:11, 0:11] = 1
    labels[245:256, 245:256] = 2

    observed_shapes = []
    distance_transform = ndi.distance_transform_edt

    def record_distance_transform(array, *args, **kwargs):
        observed_shapes.append(array.shape)
        return distance_transform(array, *args, **kwargs)

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth."
        "ndi.distance_transform_edt",
        record_distance_transform,
    )

    keep = _cell_body_contract_candidates(
        labels,
        response,
        minimum_area_px=100.0,
        minimum_inscribed_diameter_px=MetaXpressCellBodySettings().minimum_inscribed_diameter_px,
        maximum_width_px=20.0,
        intensity_threshold=100.0,
    )

    np.testing.assert_array_equal(keep, np.array([False, True, True]))
    assert len(observed_shapes) == 2
    assert all(
        rows < shape[0] and columns < shape[1] for rows, columns in observed_shapes
    )


def test_signal_supported_repair_follows_curved_trace_instead_of_chord():
    labels = np.zeros((64, 64), dtype=np.int32)
    labels[32, 8:15] = 1
    labels[32, 45:52] = 1
    cell_bodies = np.zeros_like(labels)
    cell_bodies[29:36, 5:12] = 1
    response = np.zeros(labels.shape, dtype=float)
    first_rows, first_columns = line(32, 14, 18, 28)
    second_rows, second_columns = line(18, 28, 32, 45)
    response[first_rows, first_columns] = 150.0
    response[second_rows, second_columns] = 150.0
    response[labels == 1] = 150.0
    owner_regions = np.zeros_like(labels)
    owner_regions[(response >= 100.0) | (cell_bodies == 1)] = 1

    shaft_support = response >= 100.0
    # A locally bright shortcut is not a shaft. The original admission must
    # remain authoritative when repair reconnects the curved supported path.
    response[32, 16:43] = 150.0
    owner_regions[32, 16:43] = 1

    repaired = _repair_signal_supported_skeleton(
        labels,
        _declared_shaft_admission(response, shaft_support),
        owner_regions,
        cell_bodies,
        minimum_response=100.0,
        crossing_topology=_empty_topology(),
    )

    assert ndi.label(repaired == 1, structure=np.ones((3, 3), dtype=bool))[1] == 1
    assert repaired[18, 28] == 1
    assert not np.any(repaired[32, 16:43])


@pytest.mark.parametrize("attachment_response, retained", [(150.0, True), (0.0, False)])
def test_signal_supported_repair_qualifies_the_short_soma_transition(attachment_response, retained):
    labels = np.zeros((32, 48), dtype=np.int32)
    bodies = np.zeros_like(labels)
    bodies[13:20, 3:10] = 1
    labels[16, 13:35] = 1
    response = np.zeros(labels.shape, dtype=float)
    response[16, 13:35] = 150.0
    admission = _declared_shaft_admission(response)
    soma_response = response.copy()
    soma_response[16, 10:13] = attachment_response
    admission = replace(admission, planes=replace(
        admission.planes, soma_attachment_response=soma_response,
    ))
    regions = np.where(response > 0, 1, 0).astype(np.int32)

    repaired = _repair_signal_supported_skeleton(
        labels, admission, regions, bodies,
        minimum_response=100.0, crossing_topology=_empty_topology(),
    )

    assert bool(np.all(repaired[16, 13:35] == 1)) == retained
    assert not np.any(repaired[15, 10:13])


def test_signal_supported_repair_cannot_use_old_ownership_to_cross_a_foreign_soma():
    labels = np.zeros((32, 48), dtype=np.int32)
    bodies = np.zeros_like(labels)
    bodies[13:20, 3:10] = 1
    bodies[13:20, 20:27] = 2
    labels[16, 9:39] = 1
    response = np.zeros(labels.shape, dtype=float)
    response[16, 9:39] = 150.0
    regions = np.where(response > 0, 1, 0).astype(np.int32)

    repaired = _repair_signal_supported_skeleton(
        labels, _declared_shaft_admission(response), regions, bodies,
        minimum_response=100.0, crossing_topology=_empty_topology(),
    )

    assert np.all(repaired[16, 10:20] == 1)
    assert not np.any(repaired[16, 20:39])


def test_process_attachment_groups_daughters_but_preserves_independent_exits():
    bodies = np.zeros((40, 40), dtype=np.int32)
    bodies[10:21, 5:11] = 1
    paths = (
        np.array([[15, 11], [15, 13]]),
        np.array([[15, 13], [13, 15]]),
        np.array([[15, 13], [17, 15]]),
    )
    transitions = {0: (1, 2), 1: (0, 2), 2: (0, 1)}
    # All three are ownership evidence, but only the proximal stem starts a
    # process. Final same-owner transitions determine biological grouping.
    assert _TopologyResult.soma_ownership_seeds(bodies, 2.0, paths) == {
        0: (1,), 1: (1,), 2: (1,),
    }
    assert _TopologyResult.soma_process_roots(
        bodies, 2.0, paths, transitions, np.ones(3, dtype=np.int32),
    ) == {1: (0,)}

    exits = (
        np.array([[12, 11], [12, 16]]),
        np.array([[18, 11], [18, 16]]),
        np.array([[12, 16], [18, 16]]),
    )
    assert _TopologyResult.soma_process_roots(
        bodies, 2.0, exits, {0: (2,), 1: (2,), 2: (0, 1)},
        np.ones(3, dtype=np.int32),
    ) == {1: (0, 1)}


def test_physical_soma_root_mask_distinguishes_attached_and_detached_components():
    owned = np.zeros((32, 48), dtype=np.int32)
    bodies = np.zeros_like(owned)
    bodies[13:20, 3:10] = 1
    owned[16, 10:27] = 1
    owned[5, 34:43] = 1

    rooted = _physically_soma_rooted_owner_mask(
        owned,
        bodies,
        maximum_root_distance=3,
    )

    assert np.all(rooted[16, 10:27])
    assert not np.any(rooted[5, 34:43])


def test_secondary_ownership_adopts_logical_paths_not_whole_components():
    skeleton = np.zeros((33, 33), dtype=bool)
    skeleton[16, 4:29] = True
    skeleton[16:29, 16] = True
    topology = _analyze_topology(
        skeleton,
        np.zeros(skeleton.shape, dtype=np.int32),
        coordinate_scale=1.0,
        outgrowth_width_px=2.0,
        branch_support=skeleton,
    )
    owner_skeleton = np.zeros(skeleton.shape, dtype=np.int32)
    secondary_regions = np.zeros(skeleton.shape, dtype=np.int32)
    secondary_regions[15:18, 3:16] = 1
    secondary_regions[15:18, 17:30] = 2
    secondary_regions[17:30, 15:18] = 3

    adopted = _adopt_secondary_owned_path_segments(
        topology,
        owner_skeleton,
        secondary_regions,
    )

    assert np.all(adopted[16, 4:16] == 1)
    assert np.all(adopted[16, 17:29] == 2)
    assert np.all(adopted[17:29, 16] == 3)
    assert adopted[16, 16] == 0


def test_secondary_ownership_partitions_a_path_at_nominal_owner_boundaries():
    skeleton = np.zeros((24, 32), dtype=bool)
    skeleton[12, 3:29] = True
    topology = _analyze_topology(
        skeleton,
        np.zeros(skeleton.shape, dtype=np.int32),
        coordinate_scale=1.0,
        outgrowth_width_px=2.0,
        branch_support=skeleton,
    )
    secondary_regions = np.zeros(skeleton.shape, dtype=np.int32)
    secondary_regions[11:14, 2:16] = 1
    secondary_regions[11:14, 16:30] = 2

    adopted = _adopt_secondary_owned_path_segments(
        topology,
        np.zeros(skeleton.shape, dtype=np.int32),
        secondary_regions,
    )

    assert np.all(adopted[12, 3:16] == 1)
    assert np.all(adopted[12, 16:29] == 2)


def test_owned_topology_preserves_adjacent_nominal_neuron_paths():
    owned = np.zeros((48, 64), dtype=np.int32)
    bodies = np.zeros_like(owned)
    bodies[20:27, 2:9] = 1
    bodies[20:27, 55:62] = 2
    owned[23, 9:32] = 1
    owned[23, 32:55] = 2

    topology = _analyze_owned_topology(
        owned,
        bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=2.0,
        crossing_topology=_empty_topology(),
        branch_support=owned > 0,
    )
    rendered = np.zeros_like(owned)
    for path_index, coordinates in enumerate(topology.path_coordinates):
        owner = int(topology.path_owners[path_index])
        rendered[tuple(coordinates.T)] = owner

    assert set(topology.path_owners) == {1, 2}
    assert np.all(rendered[23, 9:32] == 1)
    assert np.all(rendered[23, 32:55] == 2)
    assert topology.root_paths_by_cell.keys() == {1, 2}


def test_secondary_path_adoption_survives_only_with_soma_rooted_signal_support():
    shape = (64, 64)
    cell_bodies = np.zeros(shape, dtype=np.int32)
    cell_bodies[29:36, 5:12] = 1
    skeleton = np.zeros(shape, dtype=bool)
    skeleton[32, 30:53] = True
    topology = _analyze_topology(
        skeleton,
        cell_bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=2.0,
        branch_support=skeleton,
    )
    assert not np.any(topology.path_owners)

    def repaired_topology(*, connected: bool):
        owner_regions = np.zeros(shape, dtype=np.int32)
        response = np.zeros(shape, dtype=float)
        owner_regions[32, 30:53] = 1
        response[32, 30:53] = 150.0
        if connected:
            owner_regions[29:36, 5:53] = 1
            response[32, 11:53] = 150.0
        adopted = _adopt_secondary_owned_path_segments(
            topology,
            np.zeros(shape, dtype=np.int32),
            owner_regions,
        )
        assert np.all(adopted[32, 30:53] == 1)
        repaired = _repair_signal_supported_skeleton(
            adopted,
            _declared_shaft_admission(response),
            owner_regions,
            cell_bodies,
            minimum_response=100.0,
            crossing_topology=topology,
        )
        repaired[cell_bodies > 0] = 0
        return repaired, _analyze_topology(
            repaired > 0,
            cell_bodies,
            coordinate_scale=1.0,
            outgrowth_width_px=2.0,
            assigned_path_labels=repaired,
            branch_support=response > 0,
        )

    disconnected_labels, disconnected_topology = repaired_topology(connected=False)
    assert not np.any(disconnected_labels)
    assert not np.any(disconnected_topology.path_owners)

    connected_labels, connected_topology = repaired_topology(connected=True)
    assert np.all(connected_labels[32, 12:53] == 1)
    assert np.all(connected_topology.path_owners == 1)


def test_signal_supported_repair_projects_crossings_regionally_on_eight_megapixels(monkeypatch):
    labels = np.zeros((2000, 4000), dtype=np.int32)
    bodies = np.zeros_like(labels)
    response = np.zeros(labels.shape, dtype=np.float32)
    for index in range(1000):
        y, x = 5 + 40 * (index // 20), 5 + 200 * (index % 20)
        bodies[y, x] = index + 1
        labels[y, x + 1:x + 4] = index + 1
        response[y, x:x + 4] = 5
    projected_shapes = []
    original_projection = _TopologyResult.crossing_core_mask

    def regional_projection(self, shape, **kwargs):
        projected_shapes.append(shape)
        return original_projection(self, shape, **kwargs)

    monkeypatch.setattr(_TopologyResult, 'crossing_core_mask', regional_projection)
    repaired = _repair_signal_supported_skeleton(
        labels, _declared_shaft_admission(response), labels, bodies, minimum_response=3,
        crossing_topology=_empty_topology(),
    )
    np.testing.assert_array_equal(repaired, np.where(bodies > 0, bodies, labels))
    assert len(projected_shapes) == 1000
    assert all(height * width <= 4 for height, width in projected_shapes)


def test_signal_supported_repair_reserves_core_from_unrelated_earlier_owner():
    labels = np.zeros((41, 41), dtype=np.int32)
    labels[20, 5:20] = labels[20, 21:36] = 2
    labels[5:20, 20] = labels[21:36, 20] = 1
    bodies = np.zeros_like(labels)
    bodies[3:8, 18:23] = 1
    bodies[18:23, 3:8] = 2
    response = np.where((labels > 0) | (bodies > 0), 150.0, 0.0)
    response[20, 20] = 150.0
    regions = np.where(response > 0, 1, 0)
    topology = replace(
        _empty_topology(), path_owners=np.array([2, 2, 0]),
        path_coordinates=(np.array([[20, x] for x in range(5, 20)]),
                          np.array([[20, x] for x in range(21, 36)]),
                          np.array([[20, 19], [20, 20], [20, 21]])),
        resolved_crossings=(_ResolvedCrossing(0, ((0, 1), (1, 0)), (2,)),),
    )
    repaired = _repair_signal_supported_skeleton(
        labels, _declared_shaft_admission(response), regions, bodies, minimum_response=100.0,
        crossing_topology=topology,
    )
    assert np.all(repaired[20, 8:20] == 2)
    assert np.all(repaired[20, 21:36] == 2)
    assert repaired[20, 20] == 0  # Shared support is not an exclusive label.
    assert not np.any(repaired[21:36, 20])  # Unrelated owner cannot use that core.
    reversed_topology = replace(topology, path_owners=np.array([1, 1, 0]))
    reverse = lambda image: np.where(image > 0, 3 - image, 0)
    reversed_repair = _repair_signal_supported_skeleton(
        reverse(labels), _declared_shaft_admission(response), reverse(regions), reverse(bodies),
        minimum_response=100.0, crossing_topology=reversed_topology,
    )
    np.testing.assert_array_equal(reversed_repair, reverse(repaired))


def test_crossing_resolution_keeps_branch_arms_in_shared_support_declaration():
    topology = replace(
        _empty_topology(), path_owners=np.array([1, 1, 2, 2, 2, 0]),
        path_coordinates=tuple(np.array([[4, 5]]) for _ in range(6)),
        resolved_crossings=(_ResolvedCrossing(0, tuple((path, 0) for path in range(5)), (5,)),),
    )
    assert topology.crossing_paths == frozenset({0, 1})
    assert topology.resolved_crossings[0].supports_owner(2, topology.path_owners)
    occupied = np.zeros((10, 10), dtype=np.int32)
    occupied[4, 5] = 2
    assert topology.crossing_support_mask(occupied, owner=1, origin=(0, 0))[4, 5]
    assert topology.crossing_support_mask(occupied, owner=2, origin=(0, 0))[4, 5]
    occupied[4, 5] = 99
    assert not np.any(topology.crossing_support_mask(occupied, owner=2, origin=(0, 0)))


def test_signal_supported_repair_bounds_compiled_search_to_owner_regions(monkeypatch):
    shape = (512, 512)
    labels = np.zeros(shape, dtype=np.int32)
    cell_bodies = np.zeros(shape, dtype=np.int32)
    response = np.zeros(shape, dtype=float)
    owner_regions = np.zeros(shape, dtype=np.int32)
    for owner, row, column in ((1, 80, 60), (2, 400, 360)):
        cell_bodies[row - 3 : row + 4, column - 8 : column] = owner
        labels[row, column : column + 8] = owner
        labels[row, column + 50 : column + 58] = owner
        response[row, column : column + 58] = 150.0
        owner_regions[
            row - 20 : row + 21,
            column - 20 : column + 81,
        ] = owner

    observed_shapes = []
    from skimage.graph import MCP_Geometric as CompiledPathFinder

    def record_path_finder(costs, *args, **kwargs):
        observed_shapes.append(costs.shape)
        return CompiledPathFinder(costs, *args, **kwargs)

    monkeypatch.setattr(
        "openhcs.processing.backends.analysis.neurite_outgrowth.MCP_Geometric",
        record_path_finder,
    )

    repaired = _repair_signal_supported_skeleton(
        labels,
        _declared_shaft_admission(response),
        owner_regions,
        cell_bodies,
        minimum_response=100.0,
        crossing_topology=_empty_topology(),
    )

    assert len(observed_shapes) == 4
    assert all(
        rows < shape[0] and columns < shape[1] for rows, columns in observed_shapes
    )
    for owner, row, column in ((1, 80, 60), (2, 400, 360)):
        assert (
            ndi.label(
                repaired == owner,
                structure=np.ones((3, 3), dtype=bool),
            )[1]
            == 1
        )
        assert np.all(repaired[row, column : column + 58] == owner)


def test_signal_supported_repair_rejects_unsupported_and_foreign_owner_routes():
    labels = np.zeros((48, 48), dtype=np.int32)
    labels[20, 5:10] = 1
    labels[20, 38:43] = 1
    labels[8:40, 24] = 2
    cell_bodies = np.zeros_like(labels)
    cell_bodies[17:24, 2:8] = 1
    cell_bodies[5:11, 21:28] = 2
    response = np.zeros(labels.shape, dtype=float)
    response[20, 5:43] = 150.0
    response[labels > 0] = 150.0
    owner_regions = np.zeros_like(labels)
    owner_regions[20, 5:24] = 1
    owner_regions[20, 25:43] = 1
    owner_regions[8:40, 24] = 2
    owner_regions[cell_bodies > 0] = cell_bodies[cell_bodies > 0]

    repaired = _repair_signal_supported_skeleton(
        labels,
        _declared_shaft_admission(response),
        owner_regions,
        cell_bodies,
        minimum_response=100.0,
        crossing_topology=_empty_topology(),
    )

    assert np.all(repaired[20, 5:10] == 1)
    assert not np.any(repaired[20, 38:43] == 1)
    assert np.all(repaired[8:40, 24] == 2)
    assert not np.any(repaired[:, 24] == 1)


def test_topology_discards_assigned_paths_detached_from_the_soma():
    labels = np.zeros((32, 32), dtype=np.int32)
    labels[16, 9:16] = 1
    labels[5, 20:26] = 1
    cell_bodies = np.zeros_like(labels)
    rows, columns = disk((16, 5), 4, shape=labels.shape)
    cell_bodies[rows, columns] = 1

    topology = _analyze_topology(
        labels > 0,
        cell_bodies,
        coordinate_scale=1.0,
        outgrowth_width_px=3.0,
        assigned_path_labels=labels,
        branch_support=labels > 0,
    )
    owned_skeleton = np.zeros_like(labels)
    for path_index, coordinates in enumerate(topology.path_coordinates):
        if topology.path_owners[path_index] == 1:
            owned_skeleton[tuple(coordinates.T)] = 1

    assert np.all(owned_skeleton[16, 9:16] == 1)
    assert not np.any(owned_skeleton[5, 20:26])


def test_rejects_a_plain_2d_image_because_channels_must_be_explicit():
    with pytest.raises(ValueError, match="2D channel stack"):
        _implementation()(np.zeros((32, 32)), pixel_size=1.0)


def test_morphology_retains_topology_owners_when_shared_endpoints_collide():
    from openhcs.processing.backends.analysis.neurite_outgrowth import (
        _render_owned_skeleton,
    )

    paths = (
        np.array([[2, 2], [2, 3]], dtype=int),
        np.array([[2, 2], [3, 2], [2, 3]], dtype=int),
    )
    topology = _TopologyResult(
        path_owners=np.array([1, 2], dtype=np.int32),
        path_distances=np.zeros(2),
        coordinate_scale=1.0,
        path_coordinates=paths,
        path_endpoint_groups=((1, 2), (1, 2)),
        path_branch_types=np.zeros(2, dtype=np.int32),
        endpoint_group_coordinates={1: (2.0, 2.0), 2: (2.0, 3.0)},
        transitions={0: (1,), 1: (0,)},
        root_paths_by_cell={1: (0,), 2: (1,)},
        branch_nodes_by_cell={},
        resolved_crossings=(),
    )
    bodies = np.zeros((8, 8), dtype=np.int32)
    bodies[1, 2] = 1
    bodies[4, 2] = 2

    # A scalar raster cannot encode both owners at their shared endpoints.
    rendered = _render_owned_skeleton(bodies.shape, topology)
    assert rendered[tuple(paths[1].T)].tolist() == [1, 2, 1]

    graph = _build_neurite_morphology_graph(
        topology, bodies, coordinate_spacing=SourceVoxelSpacing((1.0, 1.0)), outgrowth_width_px=1.0
    )
    graph.require_directed_forest()
    assert len(graph.edges) == 2
    for owner, expected_length in ((1, 1.0), (2, 1.0 + np.sqrt(2.0))):
        owned_edges = [
            edge
            for edge in graph.edges
            if edge.feature_mapping()["neuron_label"] == owner
        ]
        assert len(owned_edges) == 1
        assert owned_edges[0].feature_mapping()["branch_distance"] == (
            pytest.approx(expected_length)
        )
        assert np.asarray(owned_edges[0].coordinates) == pytest.approx(paths[owner - 1])

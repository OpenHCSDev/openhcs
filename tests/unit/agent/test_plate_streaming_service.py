from pathlib import Path
from types import SimpleNamespace

import numpy as np
import pytest
import tifffile
from polystore.bioformats_storage import BioFormatsPlaneRef
from polystore.virtual_workspace import SourcePixelRef
from zmqruntime.config import TransportMode

from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.agent.dto.plate import (
    PlateFileStreamRequest,
    PlatePathInspectionRequest,
)
from openhcs.agent.path_policy import AgentPathPolicy
from openhcs.agent.services.plate_inspection_service import PlateInspectionContext
from openhcs.agent.services.plate_inspection_service import PlateInspectionService
from openhcs.agent.services.plate_streaming_service import PlateStreamingService
from openhcs.constants.constants import Backend
from openhcs.core.io.result_file_formats import (
    CsvResultFile,
    JsonResultFile,
    RoiArchiveResultFile,
    TiffResultFile,
)
from openhcs.core.plate.plate_image_inventory import (
    PlateFileInventory,
    PlateFileRecord,
    PlateFileKind,
    PlateImageRecord,
    PlateResultFileRecord,
)
from openhcs.core.config.streaming_config_declarations import NapariViewer, ViewerType
from openhcs.core.source.source_workspace_projection import VirtualWorkspacePathLookup
from openhcs.core.measurements.measurement_row_materialization import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
    MeasurementTable,
    ObjectCoreMeasurementFeature,
)
from openhcs.core.payload.runtime_tabular_values import FieldSpec
from openhcs.core.source.source_image_provenance import SourceImageProvenancePlanes
from openhcs.core.io.viewer_streaming_service import ViewerStreamingSource
from openhcs.core.materialization.core import MaterializationSpec, materialize
from openhcs.core.materialization.options import PointROIOptions
from polystore.disk import DiskStorageBackend
from polystore.filemanager import FileManager
from openhcs.mcp.context import OpenHCSAgentContext
from openhcs.runtime.viewer.viewer_protocol import (
    DetachedViewerLaunchFailure,
    ViewerGraphicalSessionUnavailableError,
    ViewerLaunchContext,
)
from openhcs.domains.microscopy.axes import Microscopy
from tests.materialization_plans import output_plan as materialization_output_plan


# A metadata owner that anchors workspace-relative addresses at the plate.
PLATE_ROOT_METADATA = SimpleNamespace(source_workspace_root=Path)


class FakeHandler:
    source_name = "openhcsdata"
    metadata_handler = PLATE_ROOT_METADATA

    def get_primary_backend(self, plate_path, filemanager):
        del plate_path, filemanager
        return "disk"


def test_saved_site_free_image_inventory_and_loading_preserve_original_scope(tmp_path):
    from types import SimpleNamespace
    from openhcs.core.artifacts.kinds import ImageArtifactType
    from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
    from openhcs.core.plate.plate_image_inventory import PlateImageInventory
    from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
    from openhcs.core.source.source_image_provenance import (
        SourceImageIdentity, SourceImageProvenance, SourceImageProvenanceContributor,
    )
    from openhcs.core.source.source_projection import SourceArtifactProjection
    from openhcs.core.source.source_metadata import SourceVoxelSpacing
    from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjectionBuilder
    from openhcs.core.io.virtual_workspace_metadata import VirtualWorkspaceSourceProjectionEntries
    from openhcs.core.dataset_sources.source_schema import SourceSchemaFilenameParser

    filename = "A01_s001_w1_z001_t001.tif"
    pixels = np.concatenate((
        np.full((4, 6), 11, dtype=np.uint16),
        np.full((4, 6), 13, dtype=np.uint16),
    ), axis=1)
    tifffile.imwrite(tmp_path / filename, pixels)
    components = {"well": "A01", "channel": "1", "z_index": "1", "timepoint": "1"}
    contributors = tuple(
        SourceImageProvenanceContributor(
            SourceImageIdentity(
                str(tmp_path / f"original-s{site}.tif"),
                {**components, "site": site},
            ),
        ) for site in ("1", "3")
    )
    metadata = ImagePayloadMetadata(
        source_provenance=SourceImageProvenance(
            source_component_metadata=components,
            source_image_provenance_planes=SourceImageProvenancePlanes(contributors),
        ),
        source_voxel_spacing=SourceVoxelSpacing((0.25, 0.5)),
    )
    ref = SourcePixelRef(backend="disk", backend_address=filename)
    source = SourceArtifactProjection(
        address=None, ref=ref, source_alias="Signal", artifact_kind=ImageArtifactType,
        source_metadata=components, image_metadata=metadata,
        execution_scope=RuntimeExecutionAxisScope.from_raw(
            "A01", component=Microscopy.Channel, value="1",
            fixed_component_values=((Microscopy.ZIndex, "1"), (Microscopy.Timepoint, "1")),
        ),
    )
    builder = VirtualWorkspaceSourceProjectionBuilder(tmp_path)
    builder.record_workspace_source_path(filename, ref)
    builder.record_source_metadata(filename, components)
    builder.ingest_source_projections(VirtualWorkspaceSourceProjectionEntries({filename: source}))
    filemanager = FileManager({"disk": DiskStorageBackend()})
    handler = SimpleNamespace(
        parse_image_path=SourceSchemaFilenameParser().parse_filename,
        metadata_handler=PLATE_ROOT_METADATA,
    )
    record = PlateImageInventory._record(
        plate_path=tmp_path, image_file=filename, handler=handler,
        projection=builder.projection(), filemanager=filemanager, backend="disk",
    )
    assert "site" not in record.metadata
    context = PlateInspectionContext(
        plate_path=tmp_path, filemanager=filemanager, handler=handler, parser=None,
    )
    projection = PlateStreamingService._inventory_source_projection(
        (PlateFileRecord.from_image(record),), context,
    )
    stream_source = ViewerStreamingSource(
        plate_path=tmp_path, filemanager=filemanager, microscope_handler=handler,
    )
    actual = stream_source.load_image(
        filename, "disk", source_projection=projection, component_metadata=record.metadata,
    )
    np.testing.assert_array_equal(actual.data, pixels)
    actual_metadata = actual.metadata
    assert "site" not in actual_metadata.source_component_metadata
    assert actual_metadata.plane_axis.unstacked
    assert actual_metadata.source_voxel_spacing.values_zyx == (0.25, 0.5)
    assert actual_metadata.source_provenance.source_image_provenance_planes == metadata.source_provenance.source_image_provenance_planes


class FakeInspectionService:
    def __init__(self, inventory: PlateFileInventory) -> None:
        self.inventory = inventory
        self.open_requests = []
        self.resolve_requests = []
        self.inventory_contexts = []
        self.inventory_kinds = []

    def open_context(self, request):
        self.open_requests.append(request)
        return (
            PlateInspectionContext(
                plate_path=Path(request.plate_path),
                filemanager=object(),
                handler=FakeHandler(),
                parser=None,
            ),
            (),
            (),
        )

    def resolve_plate_path(self, plate_path):
        self.resolve_requests.append(plate_path)
        return Path(plate_path), ()

    def file_inventory(self, context, *, kind):
        self.inventory_contexts.append(context)
        self.inventory_kinds.append(kind)
        return self.inventory, ()

    def resolve_readable_path(self, path):
        self.resolve_requests.append(path)
        return Path(path)

    def result_directory_inventory(self, path):
        assert path == self.inventory.plate_path
        return self.inventory


class FakeViewer:
    port = 5565


class FakeUiBridgeService:
    def __init__(self, launch_context: ViewerLaunchContext) -> None:
        self.launch_context = launch_context
        self.connections = []

    def viewer_launch_context(self, connection):
        self.connections.append(connection)
        return self.launch_context


def graphical_launch_context() -> ViewerLaunchContext:
    return ViewerLaunchContext.projected_graphical_session(
        {
            "DISPLAY": ":41",
            "XAUTHORITY": "/run/user/1000/xauth",
            "XDG_RUNTIME_DIR": "/run/user/1000",
        },
    )


def plate_streaming_service(
    inspection_service,
    *,
    launch_context: ViewerLaunchContext | None = None,
) -> PlateStreamingService:
    return PlateStreamingService(
        inspection_service,
        ui_bridge_service=FakeUiBridgeService(
            launch_context or graphical_launch_context()
        ),
    )


def test_agent_context_injects_its_shared_ui_bridge_service():
    inspection_service = object()
    ui_bridge_service = object()
    context = OpenHCSAgentContext(
        path_policy=object(),
        plate_inspection_service=inspection_service,
        ui_bridge_service=ui_bridge_service,
    )

    streaming_service = context.plate_streaming_service

    assert streaming_service._plate_inspection_service is inspection_service
    assert streaming_service._ui_bridge_service is ui_bridge_service
    assert context.ui_bridge_service is ui_bridge_service


def test_plate_streaming_service_resolves_gui_context_for_direct_route(monkeypatch):
    captured = {}
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(
            PlateImageRecord(
                virtual_path="A01_s001_w1_z001_t001.tif",
                full_virtual_path="/plate/A01_s001_w1_z001_t001.tif",
                backend="virtual_workspace",
                source_path="/raw/source_A01.tif",
                metadata={"well": "A01"},
            ),
        ),
        result_records=(),
    )

    def fake_viewer(**kwargs):
        captured["launch_context"] = kwargs["launch_context"]
        return FakeViewer()

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        fake_viewer,
    )
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service.StreamingService.stream_images",
        lambda self, request: None,
    )
    launch_context = graphical_launch_context()
    ui_bridge_service = FakeUiBridgeService(launch_context)

    result = PlateStreamingService(
        FakeInspectionService(inventory),
        ui_bridge_service=ui_bridge_service,
    ).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("A01_s001_w1_z001_t001.tif",),
        ),
    )

    assert result.errors == ()
    assert captured["launch_context"] is launch_context
    assert len(ui_bridge_service.connections) == 1


def test_plate_streaming_service_returns_typed_headless_result(monkeypatch):
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(
            PlateImageRecord(
                virtual_path="A01_s001_w1_z001_t001.tif",
                full_virtual_path="/plate/A01_s001_w1_z001_t001.tif",
                backend="virtual_workspace",
                source_path="/raw/source_A01.tif",
                metadata={"well": "A01"},
            ),
        ),
        result_records=(),
    )
    headless_context = ViewerLaunchContext.headless()

    def reject_headless(**kwargs):
        assert kwargs["launch_context"] is headless_context
        raise ViewerGraphicalSessionUnavailableError(
            viewer_family=NapariViewer,
            port=5555,
        )

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        reject_headless,
    )

    result = plate_streaming_service(
        FakeInspectionService(inventory),
        launch_context=headless_context,
    ).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("A01_s001_w1_z001_t001.tif",),
        )
    )

    error = result.errors[0]
    assert error.code == "interactive_viewer_unavailable"
    assert error.path == "/plate"
    assert "no authoritative graphical session" in error.message
    assert "validated UI bridge descriptor automatically" in error.hint


def test_plate_streaming_service_projects_detached_log_diagnostics(
    monkeypatch, tmp_path
):
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(
            PlateImageRecord(
                virtual_path="A01_s001_w1_z001_t001.tif",
                full_virtual_path="/plate/A01_s001_w1_z001_t001.tif",
                backend="virtual_workspace",
                source_path="/raw/source_A01.tif",
                metadata={"well": "A01"},
            ),
        ),
        result_records=(),
    )
    log_file = tmp_path / "napari_detached_port_5555.log"
    failure = DetachedViewerLaunchFailure(
        viewer_family=NapariViewer,
        port=5555,
        cause=RuntimeError("Qt/xcb could not connect to display"),
        log_file=log_file,
        log_tail="qt.qpa.plugin: Could not load the Qt platform plugin xcb",
    )
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: (_ for _ in ()).throw(failure),
    )

    result = plate_streaming_service(FakeInspectionService(inventory)).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("A01_s001_w1_z001_t001.tif",),
        )
    )

    error = result.errors[0]
    assert error.code == "plate_file_stream_failed"
    assert error.path == str(log_file)
    assert "Qt platform plugin xcb" in error.message
    assert "bounded tail" in error.hint


def test_plate_streaming_service_streams_virtual_image_path(monkeypatch):
    captured = {}
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(
            PlateImageRecord(
                virtual_path="A01_s001_w1_z001_t001.tif",
                full_virtual_path="/plate/A01_s001_w1_z001_t001.tif",
                backend="virtual_workspace",
                source_path="/raw/source_A01.tif",
                metadata={"well": "A01"},
            ),
        ),
        result_records=(),
    )

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: FakeViewer(),
    )

    def fake_stream_images(self, request):
        del self
        captured["filenames"] = request.filenames
        captured["read_backend"] = request.read_backend
        request.status_callback("streamed image")

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingService.stream_images",
        fake_stream_images,
    )

    result = plate_streaming_service(FakeInspectionService(inventory)).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("A01_s001_w1_z001_t001.tif",),
            connection=ExecutionConnectionSpec(
                port=5565,
                transport_mode=TransportMode.IPC,
            ),
        )
    )

    assert result.errors == ()
    assert result.viewer_type is ViewerType.NAPARI
    assert result.connection.port == 5565
    assert result.streamed_image_paths == ("A01_s001_w1_z001_t001.tif",)
    assert result.streamed_roi_paths == ()
    assert captured == {
        "filenames": ("A01_s001_w1_z001_t001.tif",),
        "read_backend": "disk",
    }
    assert result.status_messages == ("streamed image",)
    assert result.resolved_records[0].virtual_path == "A01_s001_w1_z001_t001.tif"


def test_plate_streaming_service_preserves_inventory_source_refs_for_each_plane(
    monkeypatch,
):
    plate = Path("/plate")
    records = tuple(
        PlateImageRecord(
            virtual_path=f"virtual_z{z}.tif",
            full_virtual_path=str(plate / f"virtual_z{z}.tif"),
            backend=Backend.BIOFORMATS.value,
            source_path="/plate/image.ome.tif",
            metadata={"well": "A01", "z_index": z},
            source_ref=SourcePixelRef(
                backend=Backend.BIOFORMATS.value,
                backend_address=BioFormatsPlaneRef(
                    source_path=Path("image.ome.tif"),
                    series_index=0,
                    plane_index=z - 1,
                ).to_backend_address(),
            ),
        )
        for z in (1, 2)
    )
    inventory = PlateFileInventory(
        plate_path=plate, image_records=records, result_records=()
    )
    captured = {}
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: FakeViewer(),
    )

    def fake_stream_images(self, request):
        del self
        captured["request"] = request

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service.StreamingService.stream_images",
        fake_stream_images,
    )

    result = plate_streaming_service(FakeInspectionService(inventory)).stream_files(
        PlateFileStreamRequest(plate_path=str(plate), kind=PlateFileKind.IMAGE, limit=2)
    )

    assert result.errors == ()
    projection = captured["request"].source_projection
    assert projection is not None
    for record in records:
        lookup = VirtualWorkspacePathLookup.from_paths(
            record.virtual_path, record.full_virtual_path
        )
        assert projection.source_ref_for(lookup) == record.source_ref
        assert (
            projection.source_metadata_for(lookup)["z_index"]
            == record.metadata["z_index"]
        )


def test_inventory_source_projection_loads_exact_ome_stack_planes(tmp_path):
    from polystore.bioformats_java import (
        BioFormatsJavaContext,
        BioFormatsJavaUnavailableError,
    )
    from polystore.imagej_distribution import ImageJDistributionUnavailableError
    from polystore.imagej_runtime import FIJI_IMAGEJ_RUNTIME

    try:
        FIJI_IMAGEJ_RUNTIME.distribution.materialize()
        BioFormatsJavaContext.instance().ensure_initialized()
    except (ImageJDistributionUnavailableError, BioFormatsJavaUnavailableError) as exc:
        pytest.skip(str(exc))
    plate = tmp_path / "plate"
    plate.mkdir()
    pixels = np.stack(
        [np.full((8, 8), value, dtype=np.uint16) for value in (11, 22, 33, 44)]
    )
    pixels[2, 1:3, 3:5] = 2048
    tifffile.imwrite(
        plate / "image.ome.tif", pixels, ome=True, metadata={"axes": "ZYX"}
    )
    inspection = PlateInspectionService(
        AgentPathPolicy.with_roots(
            readable_roots=(tmp_path,), writable_roots=(tmp_path,)
        )
    )
    context, errors, _warnings = inspection.open_context(
        PlatePathInspectionRequest(plate_path=str(plate))
    )
    assert errors == ()
    assert context is not None
    inventory, _warnings = inspection.file_inventory(context, kind=PlateFileKind.IMAGE)
    records = inventory.file_records(kinds=(PlateFileKind.IMAGE,))
    assert len(records) == 4
    projection = PlateStreamingService._inventory_source_projection(records, context)
    assert projection is not None
    source = ViewerStreamingSource(
        filemanager=context.filemanager,
        microscope_handler=context.handler,
        plate_path=str(plate),
    )
    for index, record in enumerate(records):
        image = source.load_image(
            record.streamable_image_path,
            record.source_ref.backend,
            source_projection=projection,
            component_metadata=record.metadata,
        )
        np.testing.assert_array_equal(image.data, pixels[index])
        assert record.metadata["z_index"] == str(index + 1)

    table = MeasurementTable(
        name="centres",
        rows=MeasurementSparseColumnarRows.from_rows(
            (
                {
                    "object_label": 7,
                    "center_z": 2.375,
                    "center_y": 1.25,
                    "center_x": 3.5,
                    "response": 4.75,
                },
            ),
            fields=(
                FieldSpec("object_label", int),
                FieldSpec("center_z", float),
                FieldSpec("center_y", float),
                FieldSpec("center_x", float),
                FieldSpec("response", float),
            ),
        ),
        source_path=records[0].full_virtual_path,
        source_image_provenance_planes=SourceImageProvenancePlanes.from_components(
            paths=tuple(record.full_virtual_path for record in records),
            component_metadata=tuple(
                {
                    component: record.metadata[component]
                    for component in ("well", "site", "channel", "z_index", "timepoint")
                }
                for record in records
            ),
        ),
        subject=MeasurementSubject(MeasurementScope.OBJECT, "nuclei", "object_label"),
    )
    features = ObjectCoreMeasurementFeature
    archive = materialize(
        MaterializationSpec(
            PointROIOptions(
                z_feature=features.CENTER_Z,
                y_feature=features.CENTER_Y,
                x_feature=features.CENTER_X,
            )
        ),
        data=table,
        path=str(tmp_path / "centres"),
        filemanager=FileManager({"disk": DiskStorageBackend()}),
        backends=["disk"],
        backend_kwargs={}, output_plan=materialization_output_plan()
    )
    assert Path(archive).exists()


def test_inventory_source_projection_loads_exact_ordinary_tiff(tmp_path):
    plate = tmp_path / "plate"
    plate.mkdir()
    pixels = np.arange(64, dtype=np.uint16).reshape(8, 8)
    physical_path = plate / "A01_s001_w1_z001_t001.tif"
    tifffile.imwrite(physical_path, pixels)
    inspection = PlateInspectionService(
        AgentPathPolicy.with_roots(
            readable_roots=(tmp_path,), writable_roots=(tmp_path,)
        )
    )
    context, errors, _warnings = inspection.open_context(
        PlatePathInspectionRequest(plate_path=str(plate))
    )
    assert errors == ()
    assert context is not None
    inventory, _warnings = inspection.file_inventory(context, kind=PlateFileKind.IMAGE)
    (record,) = inventory.file_records(kinds=(PlateFileKind.IMAGE,))
    assert record.streamable_image_path != physical_path.name
    assert record.source_path == str(physical_path)
    projection = PlateStreamingService._inventory_source_projection((record,), context)
    assert projection is not None
    source = ViewerStreamingSource(
        filemanager=context.filemanager,
        microscope_handler=context.handler,
        plate_path=str(plate),
    )
    image = source.load_image(
        record.streamable_image_path,
        record.source_ref.backend,
        source_projection=projection,
        component_metadata=record.metadata,
    )
    np.testing.assert_array_equal(image.data, pixels)


def test_plate_streaming_service_rejects_non_roi_result_files(monkeypatch):
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(),
        result_records=(
            PlateResultFileRecord(
                relative_path="images_results/A01_counts.csv",
                full_path="/plate/images_results/A01_counts.csv",
                file_format=CsvResultFile,
                metadata={"well": "A01"},
            ),
        ),
    )
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: (_ for _ in ()).throw(AssertionError("viewer launched")),
    )

    result = plate_streaming_service(FakeInspectionService(inventory)).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("images_results/A01_counts.csv",),
            kind=PlateFileKind.RESULT,
        )
    )

    assert result.errors[0].code == "plate_file_stream_no_streamable_records"
    assert result.skipped_records[0].relative_path == "images_results/A01_counts.csv"
    assert result.streamed_image_paths == ()
    assert result.streamed_roi_paths == ()


def test_plate_streaming_service_streams_roi_result_full_path_and_metadata(monkeypatch):
    captured = {}
    roi_full_path = "/plate_openhcs/images_results/A01_w1_rois.roi.zip"
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(),
        result_records=(
            PlateResultFileRecord(
                relative_path="images_results/A01_w1_rois.roi.zip",
                full_path=roi_full_path,
                file_format=RoiArchiveResultFile,
                metadata={
                    "well": "A01",
                    "site": 1,
                    "channel": 1,
                    "z_index": 1,
                    "timepoint": 1,
                },
            ),
        ),
    )
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: FakeViewer(),
    )

    def fake_stream_rois(self, request):
        del self
        captured["roi_filenames"] = request.roi_filenames
        captured["component_metadata_by_path"] = request.component_metadata_by_path
        request.status_callback("streamed rois")

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingService.stream_rois",
        fake_stream_rois,
    )

    result = plate_streaming_service(FakeInspectionService(inventory)).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("images_results/A01_w1_rois.roi.zip",),
            kind=PlateFileKind.RESULT,
        )
    )

    assert result.errors == ()
    assert result.streamed_image_paths == ()
    assert result.streamed_roi_paths == (roi_full_path,)
    assert captured == {
        "roi_filenames": (roi_full_path,),
        "component_metadata_by_path": {
            roi_full_path: {
                "well": "A01",
                "site": 1,
                "channel": 1,
                "z_index": 1,
                "timepoint": 1,
            }
        },
    }
    assert result.status_messages == ("streamed rois",)


def test_plate_streaming_service_reports_explicit_result_excluded_by_default_kind(
    monkeypatch,
):
    roi_full_path = "/plate/images_results/A01_w1_rois.roi.zip"
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(),
        result_records=(
            PlateResultFileRecord(
                relative_path="images_results/A01_w1_rois.roi.zip",
                full_path=roi_full_path,
                file_format=RoiArchiveResultFile,
                metadata={"well": "A01", "channel": 1},
            ),
        ),
    )
    inspection_service = FakeInspectionService(inventory)
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: (_ for _ in ()).throw(AssertionError("viewer launched")),
    )

    result = plate_streaming_service(inspection_service).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=("images_results/A01_w1_rois.roi.zip",),
        )
    )

    assert inspection_service.inventory_kinds == [None]
    assert result.errors[0].code == "plate_file_stream_failed"
    assert "exists as kind 'result'" in result.errors[0].message
    assert "excluded by the requested kind filter (image)" in result.errors[0].message


def test_explicit_stream_path_selects_its_declared_dual_projection():
    relative_path = "images_results/A01_objects_step1.labels.tif"
    full_path = f"/plate/{relative_path}"
    inventory = PlateFileInventory(
        plate_path=Path("/plate"),
        image_records=(
            PlateImageRecord(
                virtual_path=relative_path,
                full_virtual_path=full_path,
                backend="virtual_workspace",
                source_path=full_path,
            ),
        ),
        result_records=(
            PlateResultFileRecord(
                relative_path=relative_path,
                full_path=full_path,
                file_format=TiffResultFile,
            ),
        ),
    )

    records = PlateStreamingService._resolve_records(
        PlateFileStreamRequest(
            plate_path="/plate",
            file_paths=(relative_path,),
            kind=None,
        ),
        inventory,
    )

    assert len(records) == 1
    assert records[0].kind is PlateFileKind.IMAGE
    assert records[0].streamable_image_path == relative_path


def test_plate_streaming_service_query_limit_counts_streamable_roi_results(monkeypatch):
    captured = {}
    roi_one_path = "/plate_openhcs/checkpoints_step7_results/A01_w1_rois.roi.zip"
    roi_two_path = "/plate_openhcs/checkpoints_step7_results/A01_w2_rois.roi.zip"
    inventory = PlateFileInventory(
        plate_path=Path("/plate_openhcs"),
        image_records=(),
        result_records=(
            PlateResultFileRecord(
                relative_path="checkpoints_step7_results/A01_measurements.json",
                full_path="/plate_openhcs/checkpoints_step7_results/A01_measurements.json",
                file_format=JsonResultFile,
                metadata={"well": "A01"},
            ),
            PlateResultFileRecord(
                relative_path="checkpoints_step7_results/A01_summary.csv",
                full_path="/plate_openhcs/checkpoints_step7_results/A01_summary.csv",
                file_format=CsvResultFile,
                metadata={"well": "A01"},
            ),
            PlateResultFileRecord(
                relative_path="checkpoints_step7_results/A01_w1_rois.roi.zip",
                full_path=roi_one_path,
                file_format=RoiArchiveResultFile,
                metadata={"well": "A01", "channel": 1},
            ),
            PlateResultFileRecord(
                relative_path="checkpoints_step7_results/A01_w2_rois.roi.zip",
                full_path=roi_two_path,
                file_format=RoiArchiveResultFile,
                metadata={"well": "A01", "channel": 2},
            ),
        ),
    )
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: FakeViewer(),
    )

    def fake_stream_rois(self, request):
        del self
        captured["roi_filenames"] = request.roi_filenames
        captured["component_metadata_by_path"] = request.component_metadata_by_path
        captured["producer_output_keys"] = tuple(
            identity.output_key for identity in request.producer.identities
        )
        request.status_callback("streamed query rois")

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingService.stream_rois",
        fake_stream_rois,
    )

    result = plate_streaming_service(FakeInspectionService(inventory)).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate_openhcs",
            kind=PlateFileKind.RESULT,
            path_contains="checkpoints_step7_results",
            limit=2,
        )
    )

    assert result.errors == ()
    assert result.streamed_image_paths == ()
    assert result.streamed_roi_paths == (roi_one_path, roi_two_path)
    assert result.skipped_records == ()
    assert tuple(record.relative_path for record in result.resolved_records) == (
        "checkpoints_step7_results/A01_w1_rois.roi.zip",
        "checkpoints_step7_results/A01_w2_rois.roi.zip",
    )
    assert captured == {
        "roi_filenames": (roi_one_path, roi_two_path),
        "component_metadata_by_path": {
            roi_one_path: {"well": "A01", "channel": 1},
            roi_two_path: {"well": "A01", "channel": 2},
        },
        "producer_output_keys": (
            "checkpoints_step7_results/A01_w1_rois.roi.zip",
            "checkpoints_step7_results/A01_w2_rois.roi.zip",
        ),
    }
    assert result.status_messages == ("streamed query rois",)


def test_plate_streaming_service_uses_context_plate_for_output_roi_stream(monkeypatch):
    captured = {}
    roi_full_path = "/plate_openhcs/images_results/A01_w1_rois.roi.zip"
    inventory = PlateFileInventory(
        plate_path=Path("/plate_openhcs"),
        image_records=(),
        result_records=(
            PlateResultFileRecord(
                relative_path="images_results/A01_w1_rois.roi.zip",
                full_path=roi_full_path,
                file_format=RoiArchiveResultFile,
                metadata={},
            ),
        ),
    )
    inspection_service = FakeInspectionService(inventory)
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: FakeViewer(),
    )

    def fake_stream_rois(self, request):
        captured["stream_plate_path"] = self.source.plate_path
        captured["roi_filenames"] = request.roi_filenames
        captured["component_metadata_by_path"] = request.component_metadata_by_path
        request.status_callback("streamed output rois")

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service."
        "StreamingService.stream_rois",
        fake_stream_rois,
    )

    result = plate_streaming_service(inspection_service).stream_files(
        PlateFileStreamRequest(
            plate_path="/plate_openhcs",
            context_plate_path="/plate",
            file_paths=("images_results/A01_w1_rois.roi.zip",),
            kind=PlateFileKind.RESULT,
        )
    )

    assert result.errors == ()
    assert result.plate_path == "/plate_openhcs"
    assert inspection_service.open_requests[0].plate_path == "/plate"
    assert inspection_service.resolve_requests == ["/plate_openhcs"]
    assert inspection_service.inventory_contexts[0].plate_path == Path("/plate_openhcs")
    assert inspection_service.inventory_kinds == [None]
    assert captured == {
        "stream_plate_path": Path("/plate"),
        "roi_filenames": (roi_full_path,),
        "component_metadata_by_path": {},
    }
    assert result.status_messages == ("streamed output rois",)


def test_explicit_result_route_keeps_source_context_and_requires_native_binding(
    monkeypatch,
):
    path = "/retained/misleading_A01_w2.roi.zip"
    inventory = PlateFileInventory(
        plate_path=Path("/retained"),
        image_records=(),
        result_records=(
            PlateResultFileRecord(
                relative_path="misleading_A01_w2.roi.zip",
                full_path=path,
                file_format=RoiArchiveResultFile,
                metadata={},
            ),
        ),
    )
    inspection = FakeInspectionService(inventory)
    captured = {}
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service.StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: FakeViewer(),
    )

    def capture(self, request):
        captured["source"] = self.source.plate_path
        captured["request"] = request

    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service.StreamingService.stream_rois",
        capture,
    )
    request = PlateFileStreamRequest.from_fields(
        plate_path="/actual_source",
        result_directory="/retained",
        kind="result",
        file_paths=["misleading_A01_w2.roi.zip"],
    )
    assert request.as_tool_arguments()["result_directory"] == "/retained"
    result = plate_streaming_service(inspection).stream_files(request)
    assert result.errors == ()
    assert inspection.inventory_contexts == []
    assert captured["source"] == Path("/actual_source")
    assert captured["request"].require_source_metadata is True
    assert captured["request"].roi_filenames == (path,)


def test_explicit_result_route_rejects_acquisition_selection_before_launch(monkeypatch):
    import pytest

    inspection = FakeInspectionService(PlateFileInventory(Path("/retained"), (), ()))
    monkeypatch.setattr(
        "openhcs.agent.services.plate_streaming_service.StreamingViewerLifecycle.get_or_create_visualizer",
        lambda **_kwargs: pytest.fail("Invalid selection must not launch a viewer"),
    )
    result = plate_streaming_service(inspection).stream_files(
        PlateFileStreamRequest.from_fields(
            plate_path="/actual_source",
            result_directory="/retained",
            kind="result",
            component_filters={"well": ["A01"]},
        )
    )
    assert result.errors
    assert "no acquisition-component filter" in result.errors[0].message

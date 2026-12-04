from openhcs.core.object_labels.runtime_object_label_domains import PlaneLabelScope
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis, SourceBindingPlaneAxis
from dataclasses import dataclass
import inspect
from typing import Any, get_args, get_origin

import numpy as np
import pytest
from arraybridge.decorators import PRESERVE_INPUT_DTYPE_CONFIG

import openhcs.processing.backends.cellprofiler  # noqa: F401
from openhcs.core.payload.aligned_image_payload import (
    AlignedImageSliceContext,
    AlignedImageStack,
    AlignedStackExecution,
    ImageOutputBundle,
    ImagePayloadComposition,
)
from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
    MeasurementSparseColumnarRows,
)
from openhcs.core.payload.runtime_image_values import (
    ImagePayloadMetadata,
    RuntimeSliceProjectionDeclarationError,
)
from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
    MeasurementTable,
)
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelSet,
    ObjectLabelVariantData,
    object_label_dense_array,
)
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
)
from openhcs.core.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from openhcs.core.payload.runtime_slice_projection import (
    OptionalSourceIdentity,
    RuntimeProjectionSourceIdentityRequest,
    RuntimeSliceProjection,
)
from openhcs.core.measurements.runtime_spatial_graph import SpatialGraph, SpatialGraphNode
from openhcs.core.measurements.runtime_spatial_grid import (
    SpatialGrid,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows, FieldSpec
from openhcs.core.source.source_image_provenance import SourceImageProvenancePlanes
from openhcs.core.source.source_metadata import SourceVoxelSpacing
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.core.payload.payload_axes import PayloadAxes
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.payload.runtime_array_values import RuntimeArrayPayload
from openhcs.core.payload.runtime_plane_projection import RuntimeSliceProjectableValue


def _subclasses(root: type) -> tuple[type, ...]:
    children = root.__subclasses__()
    return tuple(children) + tuple(
        descendant for child in children for descendant in _subclasses(child)
    )


def _annotation_leaf_types(annotation: object) -> tuple[type, ...]:
    if annotation is Any:
        return ()
    origin = get_origin(annotation)
    if origin is None:
        return (annotation,) if isinstance(annotation, type) else ()
    return tuple(
        leaf
        for argument in get_args(annotation)
        if argument is not Ellipsis
        for leaf in _annotation_leaf_types(argument)
    )


def test_cellprofiler_runtime_parameter_types_declare_slice_projection() -> None:
    missing: list[str] = []
    for parameter_type in _subclasses(KeywordRuntimeParameter):
        if inspect.isabstract(parameter_type):
            continue
        if not parameter_type.__module__.startswith(
            ("openhcs.processing.backends.cellprofiler", "openhcs.interop.cellprofiler")
        ):
            continue
        for value_type in _annotation_leaf_types(parameter_type.annotation_type):
            if not issubclass(
                value_type,
                (
                    RuntimeSliceProjectableValue,
                    RuntimeArrayPayload,
                    tuple,
                    list,
                    *RuntimeSliceProjection.FOREIGN_VALUE_TYPES,
                ),
            ):
                missing.append(f"{parameter_type.__name__}: {value_type.__name__}")

    assert (
        not missing
    ), "CellProfiler runtime parameter types lack projection: " + ", ".join(
        sorted(missing)
    )


def _declared_plane_metadata(count: int) -> ImagePayloadMetadata:
    return ImagePayloadMetadata(
        plane_axis=RuntimeSlicePlaneAxis,
        source_image_provenance_planes=SourceImageProvenancePlanes.from_components(
            paths=tuple(f"/tmp/source_{index}.tif" for index in range(count)),
            component_metadata=tuple(
                {"site": str(index + 1)} for index in range(count)
            ),
        ),
    )


def test_runtime_slice_projection_rejects_undeclared_value_type() -> None:
    class UndeclaredValue:
        pass

    with pytest.raises(RuntimeSliceProjectionDeclarationError, match="no declaration"):
        RuntimeSliceProjection.value_for_slice(
            UndeclaredValue(),
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis, plane_index=0, axis_size=1,
            ),
        )


def test_runtime_slice_projection_accepts_arraybridge_payloads(monkeypatch) -> None:
    """Optional framework arrays use one protocol adapter, not type mirrors."""

    class ExternalArray:
        pass

    value = ExternalArray()
    def fake_detect(candidate):
        if candidate is value:
            return "tensor"
        raise ValueError("not an array")

    monkeypatch.setattr(
        "openhcs.core.payload.runtime_array_values.detect_memory_type",
        fake_detect,
    )

    assert (
        RuntimeSliceProjection.value_for_slice(
            value,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis,
                plane_index=1,
                axis_size=2,
            ),
        )
        is value
    )


def test_spatial_graph_declares_scalar_pass_through_projection() -> None:
    graph = SpatialGraph(
        name="morphology",
        nodes=(SpatialGraphNode(1, (2.0, 3.0)),),
        edges=(),
        coordinate_spacing=SourceVoxelSpacing((1.0, 1.0)),
    )

    assert RuntimeSliceProjection.slice_count_from_values((graph,)) is None
    assert (
        RuntimeSliceProjection.value_for_slice(
            graph,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis,
                plane_index=1,
                axis_size=2,
            ),
        )
        is graph
    )
    assert (
        RuntimeSliceProjection.identity_projected_value(
            graph,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis,
                plane_index=1,
                axis_size=2,
            ),
        )
        is graph
    )


def test_object_label_payload_selects_nominal_object_label_projection() -> None:
    payload = ObjectLabelPayload(
        variant_data=ObjectLabelVariantData(
            labels=np.zeros((2, 3), dtype=np.int32),
        ),
    )

    projected = RuntimeSliceProjection.value_for_slice(
        payload,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis, plane_index=0, axis_size=1,
        ),
    )
    assert projected is payload
    assert RuntimeSliceProjection.slice_count_from_values((payload,)) is None


def test_runtime_slice_projection_preserves_nominal_dtype_config() -> None:
    projected = RuntimeSliceProjection.kwargs_for_slice(
        {"dtype_config": PRESERVE_INPUT_DTYPE_CONFIG},
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis, plane_index=1, axis_size=2
        ),
    )

    assert projected["dtype_config"] is PRESERVE_INPUT_DTYPE_CONFIG


def test_runtime_slice_projection_projects_all_columnar_row_carriers() -> None:
    @dataclass(frozen=True, slots=True)
    class ProjectionRow:
        slice_index: int
        value: float

    rows = DataclassMeasurementColumnarRows((ProjectionRow(0, 2.5),))

    projected = RuntimeSliceProjection.value_for_slice(
        rows,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=2,
        ),
    )

    assert isinstance(projected, ColumnarRows)
    assert tuple(projected.column_values("slice_index")) == (1,)
    assert tuple(projected.column_values("value")) == (2.5,)


def test_runtime_slice_projection_selects_runtime_plane_projection_parameter() -> None:
    preserved = RuntimePlaneAxisValueProjection.preserve(
        axis=RuntimeSlicePlaneAxis,
        axis_size=2,
    )
    selected = RuntimePlaneAxisValueProjection.from_selected_plane(
        axis=RuntimeSlicePlaneAxis,
        plane_index=1,
        axis_size=2,
    )

    projected = RuntimeSliceProjection.kwargs_for_slice(
        {"runtime_plane_projection": preserved},
        selected,
    )

    assert projected["runtime_plane_projection"] == selected


def test_runtime_slice_projection_does_not_infer_high_rank_array_axis() -> None:
    value = np.zeros((3, 2, 4, 5), dtype=np.float32)

    assert RuntimeSliceProjection.slice_count_from_values((value,)) is None
    assert (
        RuntimeSliceProjection.value_for_slice(
            value,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis, plane_index=2, axis_size=3
            ),
        )
        is value
    )


def test_runtime_slice_projection_projects_declared_color_image_stack() -> None:
    data = np.stack(
        tuple(np.full((4, 5, 3), index, dtype=np.float32) for index in range(2))
    )
    payload = ImagePayloadMetadata(
        plane_axis=RuntimeSlicePlaneAxis,
        axes=PayloadAxes.colour_samples(-1),
    ).payload_with(data, None)

    projected = RuntimeSliceProjection.value_for_slice(
        payload,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=2,
        ),
    )

    np.testing.assert_array_equal(projected.data, data[1])
    assert projected.metadata.plane_axis.unstacked
    assert RuntimeSliceProjection.preserved_context_for_value(payload) == (
        RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis,
            axis_size=2,
        )
    )


def test_runtime_slice_projection_preserves_device_array_without_host_conversion() -> (
    None
):
    class DeviceArray:
        def __init__(self, data: np.ndarray) -> None:
            self._data = data

        @property
        def shape(self) -> tuple[int, ...]:
            return self._data.shape

        @property
        def ndim(self) -> int:
            return self._data.ndim

        def __getitem__(self, key: object) -> np.ndarray:
            return self._data[key]

        def __array__(self, dtype: object = None) -> np.ndarray:
            del dtype
            raise TypeError("implicit host conversion is forbidden")

    data = DeviceArray(np.zeros((2, 4, 5), dtype=np.float32))
    payload = ImagePayloadMetadata(
        plane_axis=RuntimeSlicePlaneAxis
    ).payload_with(data, None)

    assert RuntimeSliceProjection.slice_count_from_values((payload,)) == 2
    projected = RuntimeSliceProjection.value_for_slice(
        payload,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=2,
        ),
    )

    assert projected.data.shape == (4, 5)


def test_aligned_image_stack_projects_inner_source_axis_across_runtime_slices() -> None:
    runtime_slices = tuple(
        ImagePayloadMetadata(
            plane_axis=SourceBindingPlaneAxis,
            source_image_provenance_planes=(
                SourceImageProvenancePlanes.from_components(
                    component_metadata=(
                        {"channel": "1", "timepoint": str(runtime_index)},
                        {"channel": "2", "timepoint": str(runtime_index)},
                    )
                )
            ),
        ).payload_with(
            np.stack(
                (
                    np.full((2, 3), runtime_index, dtype=np.float32),
                    np.full((2, 3), runtime_index + 10, dtype=np.float32),
                )
            ),
            None,
        )
        for runtime_index in range(2)
    )
    aligned = AlignedImageStack(runtime_slices)

    selected_source = RuntimeSliceProjection.value_for_slice(
        aligned,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=SourceBindingPlaneAxis,
            plane_index=0,
            axis_size=2,
        ),
    )

    assert isinstance(selected_source, AlignedImageStack)
    assert RuntimeSliceProjection.slice_count_from_values((selected_source,)) == 2
    for runtime_index, payload in enumerate(selected_source.slices):
        np.testing.assert_array_equal(
            payload.data,
            np.full((2, 3), runtime_index, dtype=np.float32),
        )
        assert payload.metadata.source_component_metadata == {
            "channel": "1",
            "timepoint": str(runtime_index),
        }


def test_image_output_bundle_projects_shared_runtime_axis_not_output_count() -> None:
    outputs = tuple(
        _declared_plane_metadata(3).payload_with(
            np.stack(
                tuple(
                    np.full((2, 3), output_index * 10 + plane_index, dtype=np.float32)
                    for plane_index in range(3)
                )
            ),
            None,
        )
        for output_index in range(2)
    )
    contexts = tuple(
        AlignedImageSliceContext.main_flow(output_name)
        for output_name in ("First", "Second")
    )
    bundle = ImageOutputBundle(outputs, contexts)

    assert RuntimeSliceProjection.slice_count_from_values((bundle,)) == 3

    projected = RuntimeSliceProjection.value_for_slice(
        bundle,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=3,
        ),
    )

    assert isinstance(projected, ImageOutputBundle)
    assert projected.slice_contexts == contexts
    for output_index, output in enumerate(projected.slices):
        np.testing.assert_array_equal(
            output.data,
            np.full((2, 3), output_index * 10 + 1, dtype=np.float32),
        )
        assert output.metadata.plane_axis.unstacked


def test_image_output_bundle_uses_outer_axis_without_inner_declaration() -> None:
    outputs = tuple(
        ImagePayloadMetadata().payload_with(
            np.full((2, 3), output_index, dtype=np.float32),
            None,
        )
        for output_index in range(2)
    )
    bundle = ImageOutputBundle(
        outputs,
        tuple(
            AlignedImageSliceContext.main_flow(output_name)
            for output_name in ("First", "Second")
        ),
    )
    composition = ImagePayloadComposition(
        payload=bundle,
        execution_mode=AlignedStackExecution,
    )

    assert composition.plane_axis is RuntimeSlicePlaneAxis
    assert RuntimeSliceProjection.slice_count_from_values((bundle,)) == 2
    assert RuntimeSliceProjection.preserved_context_for_value(bundle) == (
        RuntimePlaneAxisValueProjection.preserve(
            axis=composition.plane_axis,
            axis_size=2,
        )
    )
    assert (
        RuntimeSliceProjection.value_for_slice(
            bundle,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis,
                plane_index=1,
                axis_size=2,
            ),
        )
        is outputs[1]
    )


def test_selected_image_projection_stays_consumed_on_derived_output() -> None:
    data = np.stack(
        tuple(np.full((4, 5), index, dtype=np.float32) for index in range(2))
    )
    payload = _declared_plane_metadata(2).payload_with(data, None)
    projection = RuntimePlaneAxisValueProjection.from_selected_plane(
        axis=RuntimeSlicePlaneAxis,
        plane_index=1,
        axis_size=2,
    )
    projected = RuntimeSliceProjection.value_for_slice(payload, projection)

    derived = projected.metadata.derive_payload(
        ImagePayload.of(projected),
        ImagePayload.of(np.ones((4, 5), dtype=np.float32)),
        plane_projection=projection,
    )

    assert projected.metadata.plane_axis.unstacked
    assert derived.metadata.plane_axis.unstacked
    assert derived.metadata.source_path == "/tmp/source_1.tif"


def test_runtime_slice_projection_validates_declared_image_cardinality() -> None:
    payload = ImagePayloadMetadata(
        plane_axis=RuntimeSlicePlaneAxis,
    ).payload_with(np.zeros((3, 4, 5), dtype=np.float32), None)

    with pytest.raises(ValueError, match="axis of size 2"):
        RuntimeSliceProjection.value_for_slice(
            payload,
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis,
                plane_index=1,
                axis_size=2,
            ),
        )


@pytest.mark.parametrize(
    ("axis_size", "shape", "expected"),
    (
        (1, (5, 7), False),
        (1, (1, 5, 7), True),
        (2, (2, 5, 7), True),
        (2, (1, 5, 7), False),
    ),
)
def test_runtime_plane_projection_owns_dense_axis_shape_validation(
    axis_size: int,
    shape: tuple[int, ...],
    expected: bool,
) -> None:
    projection = RuntimePlaneAxisValueProjection.preserve(
        axis=RuntimeSlicePlaneAxis,
        axis_size=axis_size,
    )

    assert projection.dense_shape_carries_axis(shape) is expected
    if expected:
        projection.validate_shape(shape, value_name="Dense image")
    else:
        with pytest.raises(ValueError, match=f"axis of size {axis_size}"):
            projection.validate_shape(shape, value_name="Dense image")


def test_runtime_slice_projection_projects_aligned_kwargs_from_one_coordinate() -> None:
    grids = RuntimeSliceAlignedValues(
        (
            SpatialGrid(
                name="Grid",
                rows=1,
                columns=1,
                x_spacing=1.0,
                y_spacing=1.0,
                x_origin=1.0,
                y_origin=1.0,
            ),
            SpatialGrid(
                name="Grid",
                rows=1,
                columns=1,
                x_spacing=1.0,
                y_spacing=1.0,
                x_origin=2.0,
                y_origin=2.0,
            ),
        )
    )
    projected = RuntimeSliceProjection.kwargs_for_slice(
        {
            "grid": grids,
            "values": RuntimeSliceAlignedValues((np.asarray([1.0]), np.asarray([2.0]))),
            "shape_choice": "natural_shape_and_location",
        },
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=2,
        ),
    )

    assert projected["grid"].x_origin == 2.0
    np.testing.assert_array_equal(projected["values"], np.asarray([2.0]))
    assert projected["shape_choice"] == "natural_shape_and_location"


def test_runtime_slice_projection_rejects_aligned_kwarg_cardinality_mismatch() -> None:
    with pytest.raises(ValueError, match="must exactly match"):
        RuntimeSliceProjection.kwargs_for_slice(
            {"values": RuntimeSliceAlignedValues((np.asarray([1.0]),))},
            RuntimePlaneAxisValueProjection.from_selected_plane(
                axis=RuntimeSlicePlaneAxis,
                plane_index=1,
                axis_size=2,
            ),
        )


def test_runtime_slice_projection_projects_declared_object_label_plane() -> None:
    label_planes = np.stack(
        (
            np.full((5, 5), 3, dtype=np.int32),
            np.full((5, 5), 7, dtype=np.int32),
        )
    )
    labels = ObjectLabelSet(
        name="Cells",
        variant_data=ObjectLabelVariantData(labels=label_planes),
        plane_axis=RuntimeSlicePlaneAxis,
        domain=ObjectLabelDomain(
            scope=PlaneLabelScope,
            declared_object_id_domains=((3,), (7,)),
        ),
    )

    projected = RuntimeSliceProjection.value_for_slice(
        labels,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=2,
        ),
    )

    assert isinstance(projected, ObjectLabelSet)
    assert projected.domain.scope.ids_span_payload
    assert projected.plane_axis.unstacked
    np.testing.assert_array_equal(projected.labels, label_planes[1])


def test_runtime_slice_projection_preserves_image_mask_and_plane_metadata() -> None:
    data = np.stack(
        tuple(np.full((4, 5), index, dtype=np.float32) for index in range(2))
    )
    mask = np.stack(
        tuple(np.full((4, 5), index == 1, dtype=bool) for index in range(2))
    )
    payload = _declared_plane_metadata(2).payload_with(data, mask)

    projected = RuntimeSliceProjection.value_for_slice(
        payload,
        RuntimePlaneAxisValueProjection.from_selected_plane(
            axis=RuntimeSlicePlaneAxis,
            plane_index=1,
            axis_size=2,
        ),
    )

    np.testing.assert_array_equal(projected.data, data[1])
    np.testing.assert_array_equal(projected.mask, mask[1])
    assert projected.metadata.source_path == "/tmp/source_1.tif"
    assert projected.metadata.plane_axis.unstacked


def test_variable_component_projection_requires_declared_plane_provenance() -> None:
    request = RuntimeProjectionSourceIdentityRequest(
        value=np.zeros((2, 4, 5), dtype=np.float32),
        source_description="undeclared image stack",
        variable_components=(Microscopy.Site,),
    )

    with pytest.raises(
        RuntimeSliceProjectionDeclarationError,
        match="nominal payload.*RuntimeSlicePlaneAxis",
    ):
        OptionalSourceIdentity.project_payload_items(
            request
        )


def test_variable_component_projection_validates_declared_cardinality() -> None:
    payload = _declared_plane_metadata(2).payload_with(
        np.zeros((3, 4, 5), dtype=np.float32), None
    )
    request = RuntimeProjectionSourceIdentityRequest(
        value=payload,
        source_description="mismatched image stack",
        variable_components=(Microscopy.Site,),
        plane_projection=RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis,
            axis_size=2,
        ),
    )

    with pytest.raises(ValueError, match="declared 'runtime_slice' axis of size 2"):
        OptionalSourceIdentity.project_payload_items(
            request
        )


def test_variable_component_projection_rejects_expanded_source_provenance() -> None:
    payload = _declared_plane_metadata(9).payload_with(
        np.zeros((3, 4, 5), dtype=np.float32), None
    )
    request = RuntimeProjectionSourceIdentityRequest(
        value=payload,
        source_description="expanded-provenance image stack",
        variable_components=(Microscopy.Site,),
        plane_projection=RuntimePlaneAxisValueProjection.preserve(
            axis=RuntimeSlicePlaneAxis,
            axis_size=3,
        ),
    )

    with pytest.raises(
        ValueError,
        match="source provenance must exactly match.*9 != 3",
    ):
        OptionalSourceIdentity.project_payload_items(
            request
        )


def test_variable_component_projection_uses_declared_plane_axis() -> None:
    stack = np.stack(
        tuple(np.full((4, 5), index, dtype=np.float32) for index in range(2))
    )
    payload = _declared_plane_metadata(2).payload_with(stack, None)

    projected = (
        OptionalSourceIdentity.project_payload_items(
            RuntimeProjectionSourceIdentityRequest(
                value=payload,
                source_description="declared image stack",
                variable_components=(Microscopy.Site,),
                plane_projection=RuntimePlaneAxisValueProjection.preserve(
                    axis=RuntimeSlicePlaneAxis,
                    axis_size=2,
                ),
            )
        )
    )

    assert len(projected) == 2
    np.testing.assert_array_equal(projected[0].data, stack[0])
    np.testing.assert_array_equal(projected[1].data, stack[1])
    assert projected[0].runtime_plane_metadata is not None
    assert projected[0].runtime_plane_metadata.plane_shape == (2,)
    assert projected[1].runtime_plane_metadata is not None
    assert projected[1].runtime_plane_metadata.source_plane_indices == (1,)


def test_source_binding_projection_projects_object_labels_through_same_axis() -> None:
    planes = np.array(
        (
            ((1, 0), (0, 0)),
            ((0, 0), (0, 2)),
        ),
        dtype=np.int32,
    )
    labels = ObjectLabelSet(
        name="Objects",
        variant_data=ObjectLabelVariantData(labels=planes),
        plane_axis=SourceBindingPlaneAxis,
        source_image_names=("First", "Second"),
        domain=ObjectLabelDomain(
            declared_object_id_domains=((1,), (2,)),
            scope=PlaneLabelScope,
        ),
    )
    projection = RuntimePlaneAxisValueProjection.preserve(
        axis=SourceBindingPlaneAxis,
        axis_size=2,
        source_aliases=("First", "Second"),
    ).selected_plane(1)

    projected = RuntimeSliceProjection.value_for_slice(labels, projection)

    assert isinstance(projected, ObjectLabelSet)
    np.testing.assert_array_equal(projected.labels, planes[1])
    assert projected.plane_axis.unstacked


def test_source_identity_request_projects_explicit_source_binding_label_planes() -> (
    None
):
    planes = np.array(
        (
            ((1, 0), (0, 0)),
            ((0, 0), (0, 2)),
        ),
        dtype=np.int32,
    )
    labels = ObjectLabelSet(
        name="Objects",
        variant_data=ObjectLabelVariantData(labels=planes),
        plane_axis=SourceBindingPlaneAxis,
        source_image_names=("First", "Second"),
        domain=ObjectLabelDomain(
            declared_object_id_domains=((1,), (2,)),
            scope=PlaneLabelScope,
        ),
    )

    projected = (
        OptionalSourceIdentity.project_payload_items(
            RuntimeProjectionSourceIdentityRequest(
                value=labels,
                source_description="source-bound labels",
                plane_projection=labels.declared_plane_projection(),
            )
        )
    )

    assert len(projected) == 2
    np.testing.assert_array_equal(
        object_label_dense_array(projected[0].value),
        planes[0],
    )
    np.testing.assert_array_equal(
        object_label_dense_array(projected[1].value),
        planes[1],
    )
    assert projected[0].runtime_plane_metadata is not None
    assert projected[0].runtime_plane_metadata.plane_indices == (0,)
    assert projected[1].runtime_plane_metadata is not None
    assert projected[1].runtime_plane_metadata.plane_indices == (1,)


def test_measurement_row_names_and_order_do_not_declare_slice_count() -> None:
    table = MeasurementTable(
        name="Measurements",
        rows=MeasurementSparseColumnarRows.from_rows(
            (
                {"slice_index": 0, "value": 1.0},
                {"slice_index": 1, "value": 2.0},
            ),
            fields=(FieldSpec("slice_index", int), FieldSpec("value", float)),
        ),
        subject=MeasurementSubject(MeasurementScope.OBJECT, name="Objects"),
    )

    with pytest.raises(
        RuntimeSliceProjectionDeclarationError,
        match="source-plane provenance",
    ):
        RuntimeSliceProjection.slice_count_from_values((table,))


def test_axisless_object_measurement_is_not_runtime_slice_projected() -> None:
    table = MeasurementTable(
        name="Measurements",
        rows=MeasurementSparseColumnarRows.from_rows(
            ({"object_label": 1, "value": 1.0},),
            fields=(FieldSpec("object_label", int), FieldSpec("value", float)),
        ),
        subject=MeasurementSubject(MeasurementScope.OBJECT, name="Objects"),
    )
    projection = RuntimePlaneAxisValueProjection.from_selected_plane(
        axis=RuntimeSlicePlaneAxis,
        plane_index=0,
        axis_size=1,
    )

    assert RuntimeSliceProjection.slice_count_from_values((table,)) is None
    assert RuntimeSliceProjection.value_for_slice(table, projection) is table


def test_measurement_table_source_provenance_declares_slice_count() -> None:
    table = MeasurementTable(
        name="Measurements",
        rows=MeasurementSparseColumnarRows.from_rows(
            (
                {"slice_index": 0, "value": 1.0},
                {"slice_index": 1, "value": 2.0},
            ),
            fields=(FieldSpec("slice_index", int), FieldSpec("value", float)),
        ),
        subject=MeasurementSubject(MeasurementScope.OBJECT, name="Objects"),
        source_image_provenance_planes=_declared_plane_metadata(
            2
        ).source_image_provenance_planes,
    )

    assert RuntimeSliceProjection.slice_count_from_values((table,)) == 2


def test_measurement_table_scalar_source_provenance_is_already_projected() -> None:
    table = MeasurementTable(
        name="Measurements",
        rows=MeasurementSparseColumnarRows.from_rows(
            ({"slice_index": 1, "value": 2.0},),
            fields=(FieldSpec("slice_index", int), FieldSpec("value", float)),
        ),
        subject=MeasurementSubject(MeasurementScope.OBJECT, name="Objects"),
        source_path="/tmp/source_1.tif",
        source_component_metadata={"site": "2"},
    )

    assert RuntimeSliceProjection.slice_count_from_values((table,)) is None

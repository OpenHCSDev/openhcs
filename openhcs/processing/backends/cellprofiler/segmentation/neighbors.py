"""Neighbor-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.memory import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
)
from arraypipe.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import PlainImagePayload
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    special_inputs,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
import logging
import time
from typing import Annotated
import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.neighbors_backend import (
    neighbor_topology_backend,
    variant_numbers_for_final_labels,
)
from openhcs.processing.backends.cellprofiler.segmentation.outlines import ObjectOutlineBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    MethodKeyedStrategy,
)
from openhcs.interop.cellprofiler.object_label_variants import SmallRemovedLabels
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from openhcs.interop.cellprofiler.setting_names import (
    RepeatedSettingSequence,
    SettingNameFamily,
    optional_setting_value,
    setting_name_matches,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)

logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


def _profile_elapsed(label: str, start: float, **fields: object) -> float:
    now = time.perf_counter()
    runtime_profiler.log(label, now - start, **fields)
    return now


class DistanceMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler MeasureObjectNeighbors distance method."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> DistanceMethod:
        obj = object.__new__(cls)
        obj._value_ = absorbed_value
        obj.cellprofiler_literals = (absorbed_value, *cellprofiler_literals)
        return obj

    ADJACENT = ("adjacent",)
    EXPAND = ("expand", "Expand until adjacent")
    WITHIN = ("within", "Within a specified distance")


@dataclass(frozen=True, slots=True)
class NeighborMeasurements(MeasurementFeatureRecord):
    """Per-object neighbor measurements."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_id: Annotated[int, MeasurementRowAxisField.OBJECT_ID]
    scale: Annotated[int | str, MeasurementRowAxisField.SCALE]
    number_of_neighbors: int
    percent_touching: float
    first_closest_object_number: int
    first_closest_distance: float
    second_closest_object_number: int
    second_closest_distance: float
    angle_between_neighbors: float

    @classmethod
    def empty(
        cls,
        *,
        slice_index: int,
        object_id: int,
        scale: int | str,
    ) -> NeighborMeasurements:
        """Build a zero-neighbor measurement row for an isolated object."""
        return cls(
            slice_index=slice_index,
            object_id=object_id,
            scale=scale,
            number_of_neighbors=0,
            percent_touching=0.0,
            first_closest_object_number=0,
            first_closest_distance=0.0,
            second_closest_object_number=0,
            second_closest_distance=0.0,
            angle_between_neighbors=0.0,
        )


@dataclass(frozen=True, slots=True)
class NeighborDistancePlan:
    """Prepared label state for one neighbor distance method."""

    working_labels: np.ndarray
    distance: int
    measurement_scale: int | str


class NeighborDistancePlanner(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[DistanceMethod], ABC, metaclass=AutoRegisterMeta
):
    """Prepare neighbor-distance state for one closed distance method."""

    __registry_key__ = "method_label"

    @classmethod
    def for_method(cls, method: DistanceMethod) -> NeighborDistancePlanner:
        if not isinstance(method, DistanceMethod):
            raise TypeError(
                "Neighbor distance planning requires a DistanceMethod, "
                f"got {type(method).__name__}."
            )
        return cls.for_enum_member(method)

    def working_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return the label array used to measure neighborhoods."""
        return labels.copy()

    def effective_distance(self, neighbor_distance: int) -> int:
        """Return the pixel neighborhood radius for this distance policy."""
        del neighbor_distance
        return 1

    def plan(self, labels: np.ndarray, neighbor_distance: int) -> NeighborDistancePlan:
        """Return working labels and neighborhood distance."""
        return NeighborDistancePlan(
            self.working_labels(labels),
            self.effective_distance(neighbor_distance),
            self.measurement_scale(neighbor_distance),
        )

    @abstractmethod
    def measurement_scale(self, neighbor_distance: int) -> int | str:
        """Return the exact feature qualifier for this distance policy."""


class AdjacentNeighborDistancePlanner(NeighborDistancePlanner):
    """Adjacent-neighbor topology without label expansion."""

    method = DistanceMethod.ADJACENT

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        del neighbor_distance
        return "Adjacent"


class ExpandedNeighborDistancePlanner(NeighborDistancePlanner):
    """Expand labels until adjacent before measuring neighbors."""

    method = DistanceMethod.EXPAND

    def working_labels(self, labels: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt

        i, j = distance_transform_edt(
            labels == 0, return_distances=False, return_indices=True
        )
        return labels[i, j]

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        del neighbor_distance
        return "Expanded"


class WithinNeighborDistancePlanner(NeighborDistancePlanner):
    """Measure neighbors within a fixed distance."""

    method = DistanceMethod.WITHIN

    def effective_distance(self, neighbor_distance: int) -> int:
        return neighbor_distance

    def measurement_scale(self, neighbor_distance: int) -> int | str:
        return int(neighbor_distance)


class _NeighborsAreSameObjectsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound topology derived from the object input contract."""

    parameter_name = "neighbors_are_same_objects"
    annotation_type = bool
    parameter_default = True


class MeasureObjectNeighborsInputPolicy:
    """Bind MeasureObjectNeighbors object-label inputs."""

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use measured objects, not neighboring objects, as the image domain."""

        return cls.measured_objects_binding

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        same_objects = len(ArtifactSpecCollection(request.object_inputs).ref_set()) == 1
        bound = super().bind_runtime_inputs(request)
        bound[_NeighborsAreSameObjectsRuntimeParameter.require_parameter_name()] = (
            same_objects
        )
        return bound


@dataclass(frozen=True, slots=True)
class NeighborRetainedImageRequest:
    """Own sidecar image materialization and return ordering for neighbor metrics."""

    labels: np.ndarray
    retain_neighbor_count_image: bool
    neighbor_count_colormap: str
    retain_percent_touching_image: bool
    percent_touching_colormap: str

    def empty_metric_image(self) -> np.ndarray:
        return np.zeros_like(self.labels, dtype=float)

    def output(
        self,
        image: np.ndarray,
        relationship: DirectedObjectRelationshipPayload,
        measurements: list[NeighborMeasurements],
        *,
        neighbor_count_image: np.ndarray,
        percent_touching_image: np.ndarray,
    ) -> tuple:
        retained = self.retained_images(
            image=image,
            neighbor_count_image=neighbor_count_image,
            percent_touching_image=percent_touching_image,
        )
        measurement_rows = DataclassMeasurementColumnarRows(
            tuple(measurements),
            row_type=NeighborMeasurements,
        )
        if len(retained) == 1:
            return (retained[0], relationship, measurement_rows)
        if len(retained) > 1:
            return (AlignedImageStack(retained), relationship, measurement_rows)
        return (image, relationship, measurement_rows)

    def retained_images(
        self,
        *,
        image: np.ndarray,
        neighbor_count_image: np.ndarray,
        percent_touching_image: np.ndarray,
    ) -> tuple[RuntimeArrayData, ...]:
        retained: list[RuntimeArrayData] = []
        # The neighbor callable receives bare pixels; its retained images
        # declare only their RGB colour samples.
        bare_image = PlainImagePayload(image)
        output_metadata = bare_image.metadata.with_axis(ColourSampleAxisSpec(), -1)
        if self.retain_neighbor_count_image:
            retained.append(
                bare_image.with_pixels(self.colored_metric_image(
                        neighbor_count_image, self.neighbor_count_colormap
                    ),
                    metadata=output_metadata,)
            )
        if self.retain_percent_touching_image:
            retained.append(
                bare_image.with_pixels(self.colored_metric_image(
                        percent_touching_image, self.percent_touching_colormap
                    ),
                    metadata=output_metadata,)
            )
        return tuple(retained)

    def colored_metric_image(
        self, metric_image: np.ndarray, colormap_name: str
    ) -> np.ndarray:
        """Color one object metric image using CellProfiler-style masked RGB output."""
        import matplotlib
        from matplotlib.cm import ScalarMappable

        cmap_name = str(colormap_name).strip() or "Default"
        if cmap_name.lower() == "default":
            cmap_name = "viridis"
        scalar_mappable = ScalarMappable(cmap=matplotlib.colormaps[cmap_name])
        rgb = scalar_mappable.to_rgba(metric_image)[:, :, :3]
        rgb[self.labels <= 0] = 0
        return rgb


def require_matching_shape(
    labels: np.ndarray, variant: np.ndarray, variant_name: str
) -> None:
    """Validate that one neighbor label variant shares the final label shape."""
    if labels.shape != variant.shape:
        raise ValueError(
            f"{variant_name} shape {variant.shape!r} does not match final labels shape={labels.shape!r}."
        )


@numpy(contract=Pure2DContract)
@special_inputs("labels", "neighbor_labels")
@runtime_bound_parameters(
    _NeighborsAreSameObjectsRuntimeParameter,
    SliceIndexRuntimeParameter,
)
def measure_object_neighbors(
    image: np.ndarray,
    labels: ObjectLabelValue,
    neighbor_labels: ObjectLabelValue | None = None,
    neighbors_are_same_objects: bool = True,
    *,
    distance_method: DistanceMethod,
    neighbor_distance: int,
    consider_discarded_objects: bool = True,
    retain_neighbor_count_image: bool = False,
    neighbor_count_colormap: str = "Default",
    retain_percent_touching_image: bool = False,
    percent_touching_colormap: str = "Default",
    neighbor_topology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    outline_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int | None = None,
) -> tuple[
    np.ndarray | AlignedImageStack,
    DirectedObjectRelationshipPayload,
    DataclassMeasurementColumnarRows,
]:
    """Measure neighbor relationships between objects.

    Args:
        labels: Primary object-label plane whose objects receive neighbor
            measurements.
        neighbor_labels: Optional second object-label plane used as the neighbor
            population; leave unset when objects should be compared with their
            own set.
        neighbor_count_colormap: Colormap for the retained neighbor-count image;
            used only when ``retain_neighbor_count_image`` is enabled.
        percent_touching_colormap: Colormap for the retained percent-touching
            image; used only when ``retain_percent_touching_image`` is enabled.
    """

    profile_start = time.perf_counter()
    profile_mark = profile_start
    distance_planner = NeighborDistancePlanner.for_method(distance_method)
    slice_index = 0 if slice_index is None else int(slice_index)
    relationship = DirectedObjectRelationshipPayload(
        source_ids=(),
        target_ids=(),
        slice_count=slice_index + 1,
    )
    image_array = np.asarray(image)
    final_labels = object_label_dense_array(labels, dtype=np.int32)
    if final_labels.ndim != 2 or image_array.ndim != 2:
        raise ValueError(
            "MeasureObjectNeighbors requires image and object labels already "
            f"projected to one 2-D plane, got image {image_array.shape!r} and "
            f"labels {final_labels.shape!r}."
        )
    if final_labels.shape != image_array.shape:
        raise ValueError(
            "MeasureObjectNeighbors image and projected labels must share a "
            f"shape; got image {image_array.shape!r} and labels "
            f"{final_labels.shape!r}."
        )
    retained_image_request = NeighborRetainedImageRequest(
        labels=final_labels,
        retain_neighbor_count_image=retain_neighbor_count_image,
        neighbor_count_colormap=neighbor_count_colormap,
        retain_percent_touching_image=retain_percent_touching_image,
        percent_touching_colormap=percent_touching_colormap,
    )
    neighbor_final_labels = (
        final_labels
        if neighbor_labels is None
        else object_label_dense_array(neighbor_labels, dtype=np.int32)
    )
    measured_variant_labels = object_label_dense_array(
        (
            labels.variant_labels(SmallRemovedLabels)
            if labels.variant_labels(SmallRemovedLabels) is not None
            else labels
        ),
        dtype=np.int32,
    )
    neighbor_payload = labels if neighbor_labels is None else neighbor_labels
    neighbor_variant_labels = object_label_dense_array(
        (
            neighbor_payload.variant_labels(SmallRemovedLabels)
            if neighbor_payload.variant_labels(SmallRemovedLabels) is not None
            else neighbor_payload
        ),
        dtype=np.int32,
    )
    require_matching_shape(
        final_labels, measured_variant_labels, "small_removed_labels"
    )
    require_matching_shape(
        neighbor_final_labels, neighbor_variant_labels, "small_removed_neighbor_labels"
    )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.normalize_inputs",
        profile_mark,
        shape=final_labels.shape,
    )
    final_object_count = int(final_labels.max()) if final_labels.size else 0
    if final_object_count == 0:
        empty_metric_image = retained_image_request.empty_metric_image()
        return retained_image_request.output(
            image,
            relationship,
            [],
            neighbor_count_image=empty_metric_image,
            percent_touching_image=empty_metric_image,
        )
    measured_topology_labels = measured_variant_labels
    neighbor_topology_labels = neighbor_variant_labels
    if not consider_discarded_objects:
        neighbor_topology_labels = neighbor_variant_labels.copy()
        neighbor_topology_labels[neighbor_final_labels <= 0] = 0
    neighbor_backend = neighbor_topology_backend(
        backend_provider=neighbor_topology_backend_provider
    )
    object_numbers = variant_numbers_for_final_labels(
        final_labels, measured_variant_labels, neighbor_backend=neighbor_backend
    )
    neighbor_numbers = (
        object_numbers
        if neighbors_are_same_objects
        else variant_numbers_for_final_labels(
            neighbor_final_labels,
            neighbor_topology_labels,
            neighbor_backend=neighbor_backend,
        )
    )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.variant_mapping",
        profile_mark,
        final_object_count=final_object_count,
        neighbors_are_same_objects=neighbors_are_same_objects,
    )
    final_has_pixels = (
        np.bincount(final_labels.ravel(), minlength=final_object_count + 1)[1:] > 0
    )
    neighbor_final_count = (
        final_object_count
        if neighbors_are_same_objects
        else int(neighbor_final_labels.max()) if neighbor_final_labels.size else 0
    )
    neighbor_has_pixels = (
        final_has_pixels
        if neighbors_are_same_objects
        else np.bincount(
            neighbor_final_labels.ravel(), minlength=neighbor_final_count + 1
        )[1:]
        > 0
    )
    variant_object_count = (
        int(measured_topology_labels.max()) if measured_topology_labels.size else 0
    )
    variant_neighbor_count = (
        int(neighbor_topology_labels.max()) if neighbor_topology_labels.size else 0
    )
    if variant_object_count == 0 or variant_neighbor_count == 0:
        measurements = [
            NeighborMeasurements.empty(
                slice_index=slice_index,
                object_id=i + 1,
                scale=distance_planner.measurement_scale(neighbor_distance),
            )
            for i in range(final_object_count)
        ]
        empty_metric_image = retained_image_request.empty_metric_image()
        return retained_image_request.output(
            image,
            relationship,
            measurements,
            neighbor_count_image=empty_metric_image,
            percent_touching_image=empty_metric_image,
        )
    neighbor_count = np.zeros(variant_object_count)
    first_x_vector = np.zeros(variant_object_count)
    second_x_vector = np.zeros(variant_object_count)
    first_y_vector = np.zeros(variant_object_count)
    second_y_vector = np.zeros(variant_object_count)
    angle = np.zeros(variant_object_count)
    percent_touching = np.zeros(variant_object_count)
    final_first_object_number = np.zeros(final_object_count, dtype=int)
    final_second_object_number = np.zeros(final_object_count, dtype=int)
    distance_plan = distance_planner.plan(measured_topology_labels, neighbor_distance)
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.distance_plan",
        profile_mark,
        method=distance_method.value,
        variant_object_count=variant_object_count,
        variant_neighbor_count=variant_neighbor_count,
    )
    working_labels = distance_plan.working_labels
    distance = distance_plan.distance
    measurement_scale = distance_plan.measurement_scale
    neighbor_working_labels = (
        working_labels
        if neighbors_are_same_objects and distance_method is DistanceMethod.EXPAND
        else neighbor_topology_labels
    )
    if variant_neighbor_count > (1 if neighbors_are_same_objects else 0):
        relationship_backend = ObjectRelationshipBackendStrategy.for_memory_type(
            backend_provider=relationship_backend_provider
        )
        ocenters = relationship_backend.label_centers(measured_variant_labels)
        ncenters = (
            ocenters
            if neighbors_are_same_objects
            else relationship_backend.label_centers(neighbor_variant_labels)
        )
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.centers",
            profile_mark,
            variant_object_count=variant_object_count,
            variant_neighbor_count=variant_neighbor_count,
        )
        perimeter_outlines = ObjectOutlineBackendStrategy.for_memory_type(
            backend_provider=outline_backend_provider
        ).outline(working_labels)
        perimeters = neighbor_backend.perimeter_counts(
            perimeter_outlines, variant_object_count=variant_object_count
        )
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.outline_perimeters",
            profile_mark,
            shape=working_labels.shape,
        )
        if variant_neighbor_count >= (2 if neighbors_are_same_objects else 1):
            closest = neighbor_backend.closest_neighbors(
                ocenters,
                ncenters,
                object_numbers,
                neighbor_numbers,
                final_has_pixels,
                neighbor_has_pixels,
                neighbors_are_same_objects=neighbors_are_same_objects,
                variant_object_count=variant_object_count,
                variant_neighbor_count=variant_neighbor_count,
                final_object_count=final_object_count,
            )
            first_x_vector = closest.first_x_vector
            first_y_vector = closest.first_y_vector
            second_x_vector = closest.second_x_vector
            second_y_vector = closest.second_y_vector
            angle = closest.angle_between_neighbors
            final_first_object_number = closest.final_first_object_number
            final_second_object_number = closest.final_second_object_number
            profile_mark = _profile_elapsed(
                "measure_object_neighbors.closest",
                profile_mark,
                variant_object_count=variant_object_count,
                variant_neighbor_count=variant_neighbor_count,
            )
        morphology_backend = MorphologyBackendStrategy.for_memory_type(
            backend_provider=morphology_backend_provider
        )
        topology = neighbor_backend.measure_topology(
            working_labels,
            neighbor_working_labels,
            perimeter_outlines,
            object_numbers,
            distance=distance,
            neighbors_are_same_objects=neighbors_are_same_objects,
            footprint=morphology_backend.disk_footprint(distance),
            touching_footprint=morphology_backend.disk_footprint(distance + 0.5),
            variant_object_count=variant_object_count,
            variant_neighbor_count=variant_neighbor_count,
        )
        neighbor_count = topology.neighbor_count
        relationship = topology.relationship_payload(
            object_numbers,
            neighbor_numbers,
            slice_index=slice_index,
        )
        percent_touching = topology.touching_pixel_count * 100 / perimeters
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.topology", profile_mark, distance=distance
        )
    neighbor_count_image = np.zeros(final_labels.shape, dtype=float)
    percent_touching_image = np.zeros(final_labels.shape, dtype=float)
    object_mask = final_labels > 0
    if np.any(object_mask):
        final_indexes = final_labels[object_mask] - 1
        variant_numbers = object_numbers[final_indexes]
        valid_variant_mask = variant_numbers > 0
        neighbor_count_values = np.zeros(final_indexes.shape, dtype=float)
        percent_touching_values = np.zeros(final_indexes.shape, dtype=float)
        variant_indexes = variant_numbers[valid_variant_mask] - 1
        neighbor_count_values[valid_variant_mask] = neighbor_count[variant_indexes]
        percent_touching_values[valid_variant_mask] = percent_touching[variant_indexes]
        neighbor_count_image[object_mask] = neighbor_count_values
        percent_touching_image[object_mask] = percent_touching_values
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.metric_images",
        profile_mark,
        final_object_count=final_object_count,
    )
    measurements = []
    for i in range(final_object_count):
        object_number = object_numbers[i]
        object_index = object_number - 1
        if object_number <= 0:
            measurements.append(
                NeighborMeasurements.empty(
                    slice_index=slice_index,
                    object_id=i + 1,
                    scale=measurement_scale,
                )
            )
            continue
        first_dist = np.sqrt(
            first_x_vector[object_index] ** 2 + first_y_vector[object_index] ** 2
        )
        second_dist = np.sqrt(
            second_x_vector[object_index] ** 2 + second_y_vector[object_index] ** 2
        )
        measurements.append(
            NeighborMeasurements(
                slice_index=slice_index,
                object_id=i + 1,
                scale=measurement_scale,
                number_of_neighbors=int(neighbor_count[object_index]),
                percent_touching=float(percent_touching[object_index]),
                first_closest_object_number=int(final_first_object_number[i]),
                first_closest_distance=float(first_dist),
                second_closest_object_number=int(final_second_object_number[i]),
                second_closest_distance=float(second_dist),
                angle_between_neighbors=float(angle[object_index]),
            )
        )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.rows", profile_mark, row_count=len(measurements)
    )
    del profile_mark
    runtime_profiler.log(
        "measure_object_neighbors.total",
        time.perf_counter() - profile_start,
        final_object_count=final_object_count,
        variant_object_count=variant_object_count,
        variant_neighbor_count=variant_neighbor_count,
    )
    return retained_image_request.output(
        image,
        relationship,
        measurements,
        neighbor_count_image=neighbor_count_image,
        percent_touching_image=percent_touching_image,
    )


def _prepare_measure_object_neighbors() -> None:
    """Compile neighbor topology kernels before benchmark execution."""
    labels = np.zeros((16, 16), dtype=np.int32)
    labels[4:8, 4:8] = 1
    labels[4:8, 10:14] = 2
    measure_object_neighbors.__wrapped__(
        np.zeros_like(labels, dtype=np.float32),
        ObjectLabelPayload(variant_data=ObjectLabelVariantData(labels=labels)),
        distance_method=DistanceMethod.WITHIN,
        neighbor_distance=3,
    )


measure_object_neighbors.__arraypipe_prepare__ = _prepare_measure_object_neighbors


class MeasureObjectNeighborsMeasurementRecordRowsMixin(
    FieldDerivedMeasurementFeatureModule
):
    """Project nominal neighbor records to CellProfiler feature identities."""

    measurement_feature_family = "Neighbors"

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        measurement_scale: int | str

        @classmethod
        def for_request(cls, module_type, request):
            planner = NeighborDistancePlanner.for_method(
                request.kwargs["distance_method"]
            )
            return cls(
                request.output_value,
                module_type=module_type,
                measurement_scale=planner.measurement_scale(
                    int(request.kwargs["neighbor_distance"])
                ),
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            source_rows = self.results
            source_fields = {
                field_spec.name: field_spec for field_spec in source_rows.fields
            }
            axis_names = MeasurementRowAxisField.field_names()
            feature_fields = tuple(
                field_spec
                for field_spec in source_rows.fields
                if field_spec.name not in axis_names
            )
            projected_feature_names = {
                field_spec.name: self.module_type.measurement_feature_name(
                    field_spec.name,
                    self.measurement_scale,
                )
                for field_spec in feature_fields
            }
            projected_rows: list[dict[str, object]] = []
            projected_fields = (
                source_fields[MeasurementRowAxisField.SLICE_INDEX.value],
                source_fields[MeasurementRowAxisField.OBJECT_ID.value],
                *(
                    FieldSpec(
                        projected_feature_names[field_spec.name],
                        field_spec.dtype,
                        required=False,
                    )
                    for field_spec in feature_fields
                ),
            )
            for source_row in source_rows.iter_row_mappings():
                scale = source_row[MeasurementRowAxisField.SCALE.value]
                if scale != self.measurement_scale:
                    raise ValueError(
                        "MeasureObjectNeighbors row scale does not match its "
                        f"invocation contract: {scale!r} != "
                        f"{self.measurement_scale!r}."
                    )
                projected_row = {
                    MeasurementRowAxisField.SLICE_INDEX.value: source_row[
                        MeasurementRowAxisField.SLICE_INDEX.value
                    ],
                    MeasurementRowAxisField.OBJECT_ID.value: source_row[
                        MeasurementRowAxisField.OBJECT_ID.value
                    ],
                }
                for field_spec in feature_fields:
                    feature_name = projected_feature_names[field_spec.name]
                    projected_row[feature_name] = source_row[field_spec.name]
                projected_rows.append(projected_row)
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows,
                fields=projected_fields,
                declared_object_measurement_domain_covered=True,
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )


class MeasureObjectNeighborsModule(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    MeasureObjectNeighborsInputPolicy,
    MeasureObjectNeighborsMeasurementRecordRowsMixin,
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "MeasureObjectNeighbors"
    function_name = "measure_object_neighbors"
    measurement_category_prefixes = (("neighbors",),)
    relationship_type = "Neighbors"
    measured_objects_setting = SettingNameFamily("Select objects to measure")
    neighbor_objects_setting = SettingNameFamily(
        "Select neighboring objects to measure"
    )
    retain_count_image_setting = (
        "Retain the image of objects colored by numbers of neighbors?"
    )
    retain_percent_image_setting = (
        "Retain the image of objects colored by percent of touching pixels?"
    )
    distance_method_setting = "Method to determine neighbors"
    neighbor_distance_setting = "Neighbor distance"
    consider_discarded_objects_setting = (
        "Consider objects discarded for touching image border?"
    )
    output_image_setting = SettingNameFamily("Name the output image")
    colormap_setting = "Select colormap"
    measured_objects_binding = SettingToKeywordBinding.input(
        measured_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )
    neighbor_objects_binding = SettingToKeywordBinding.input(
        neighbor_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="neighbor_labels",
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    retain_count_image_binding = SettingToKeywordBinding(
        retain_count_image_setting,
        "retain_neighbor_count_image",
        parse_cellprofiler_bool,
    )
    retain_percent_image_binding = SettingToKeywordBinding(
        retain_percent_image_setting,
        "retain_percent_touching_image",
        parse_cellprofiler_bool,
    )
    retained_image_bindings = (
        retain_count_image_binding,
        retain_percent_image_binding,
    )
    setting_bindings = (
        measured_objects_binding,
        neighbor_objects_binding,
        output_image_binding,
        SettingToKeywordBinding(
            distance_method_setting,
            "distance_method",
            cellprofiler_enum_setting_parser(DistanceMethod),
        ),
        SettingToKeywordBinding(
            neighbor_distance_setting,
            "neighbor_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            consider_discarded_objects_setting,
            "consider_discarded_objects",
            parse_cellprofiler_bool,
        ),
        *retained_image_bindings,
    )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        retains_image = any(
            cls._module_flag(module, binding.setting_name)
            for binding in cls.retained_image_bindings
        )
        return tuple(
            binding
            for binding in bindings
            if retains_image or binding is not cls.output_image_binding
        )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        colormaps = module.get_setting_values(cls.colormap_setting)
        colormap_values = RepeatedSettingSequence(colormaps, default="Default")
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for concrete_name in setting_names(cls.colormap_setting):
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(concrete_name), None
            )
        output_names = setting_values(module, cls.output_image_setting)
        kwargs = {
            **dict(bound.kwargs),
            "neighbor_count_colormap": colormap_values.at(0),
            "percent_touching_colormap": colormap_values.at(1),
        }
        if output_names:
            kwargs[cls.output_image_binding.require_parameter_name()] = (
                output_names[0] if len(output_names) == 1 else output_names
            )
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )

    @classmethod
    def _artifact_input_record_groups(
        cls,
        *,
        module,
        invocation_key,
        step_context,
    ):
        """Default an omitted neighbor role to the measured-object identity."""

        if cls.artifact_names_for_binding(module, cls.neighbor_objects_binding):
            return super()._artifact_input_record_groups(
                module=module,
                invocation_key=invocation_key,
                step_context=step_context,
            )


        measured_names = cls.artifact_names_for_binding(
            module,
            cls.measured_objects_binding,
        )
        if measured_names:
            measured_groups = ((),)
        else:
            measured_groups = cls._artifact_input_record_groups_for_bindings(
                module=module,
                invocation_key=invocation_key,
                bindings=(cls.measured_objects_binding,),
                step_context=step_context,
            )
        result = []
        for records in measured_groups:
            names = measured_names or tuple(
                record.value
                for record in records
                if setting_name_matches(
                    record.name,
                    cls.measured_objects_binding.setting_name,
                )
            )
            if len(names) != 1:
                raise ValueError(
                    "MeasureObjectNeighbors requires one measured-object identity "
                    f"before deriving its neighboring-object role, got {names!r}."
                )
            result.append(
                (
                    *records,
                    ModuleSetting(
                        setting_names(cls.neighbor_objects_binding.setting_name)[0],
                        names[0],
                    ),
                )
            )
        return tuple(result)

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Derive both fixed retained-image slots when either is active."""


        del invocation
        records: list[ModuleSetting] = []
        if not cls._record_values(existing_records, cls.neighbor_objects_setting):
            measured_name = cls._record_value(
                existing_records,
                cls.measured_objects_setting,
            )
            if measured_name is None:
                raise ValueError(
                    "MeasureObjectNeighbors cannot derive its neighboring-object "
                    "identity without a measured-object input."
                )
            records.append(
                ModuleSetting(
                    cls.neighbor_objects_setting.canonical,
                    measured_name,
                )
            )
        if cls._record_values(existing_records, cls.output_image_setting):
            return tuple(records)
        retained = tuple(
            cls._record_flag(existing_records, binding.setting_name)
            for binding in cls.retained_image_bindings
        )
        if not any(retained):
            return tuple(records)
        records.extend(
            ModuleSetting(
                cls.output_image_setting.canonical,
                cls.canonical_output_artifact_name(
                    artifact_type=ImageArtifactType,
                    output_position=output_position,
                    block_position=block_position,
                    step_context=step_context,
                ),
            )
            for output_position in range(len(cls.retained_image_bindings))
        )
        return tuple(records)

    @classmethod
    def _record_values(cls, records, setting_name) -> tuple[str, ...]:

        return tuple(
            record.value
            for record in records
            if setting_name_matches(record.name, setting_name)
        )

    @classmethod
    def _record_flag(cls, records, setting_name) -> bool:
        value = cls._record_value(records, setting_name)
        return False if value is None else parse_cellprofiler_bool(value)

    @classmethod
    def _record_value(cls, records, setting_name) -> str | None:
        values = cls._record_values(records, setting_name)
        if len(values) > 1:
            raise ValueError(
                f"Expected one {cls.module_name} setting row for "
                f"{setting_name!r}, got {values!r}."
            )
        return values[0] if values else None

    @classmethod
    def _module_flag(cls, module: ModuleBlock, setting_name) -> bool:
        value = optional_setting_value(module, setting_name)
        return False if value is None else parse_cellprofiler_bool(value)

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        output_names = setting_values(module, cls.output_image_setting)
        retained = tuple(
            cls._module_flag(module, binding.setting_name)
            for binding in cls.retained_image_bindings
        )
        if any(retained) and len(output_names) != len(cls.retained_image_bindings):
            raise ValueError(
                f"MeasureObjectNeighbors({module.module_num}) requires "
                f"{len(cls.retained_image_bindings)} fixed "
                "retained-image names whenever a retained image is enabled, got "
                f"{output_names!r}."
            )
        measured_names = setting_values(module, cls.measured_objects_setting)
        if len(measured_names) != 1:
            raise ValueError(
                f"MeasureObjectNeighbors({module.module_num}) requires exactly one "
                f"measured object set, got {measured_names!r}."
            )
        measured_objects = artifact_inputs.require_by_name_and_artifact_type(
            measured_names[0],
            ObjectLabelsArtifactType,
        )
        neighboring_names = setting_values(module, cls.neighbor_objects_setting)
        neighboring_name = (
            measured_names[0] if not neighboring_names else neighboring_names[0]
        )
        neighboring_objects = artifact_inputs.require_by_name_and_artifact_type(
            neighboring_name,
            ObjectLabelsArtifactType,
        )
        retained_images = tuple(
            ArtifactSpec.output_preserving_source_stack_scope(
                output_names[output_position],
                ImageArtifactType,
                measured_objects,
            )
            for output_position, is_retained in enumerate(retained)
            if is_retained
        )
        outputs = [*retained_images]
        relationship_declaration = ObjectRelationshipDeclaration(
            source=measured_objects.ref(),
            target=neighboring_objects.ref(),
            relationship_type=cls.relationship_type,
            source_role="neighbor_source",
            target_role="neighbor_target",
            source_id_field="object_number1",
            target_id_field="object_number2",
            producer_module_number=module.module_num,
        )
        outputs.append(
            ArtifactSpec.output(
                relationship_declaration.artifact_name(),
                RelationshipsArtifactType,
                relations=(
                    SourceStackLineageSourceRelation(source=measured_objects.ref()),
                    relationship_declaration,
                ),
            )
        )
        outputs.extend(
            cls.outputs_not_redeclared(
                super().artifact_contract_outputs(
                    module,
                    invocation_key=invocation_key,
                    step_context=step_context,
                    artifact_inputs=artifact_inputs,
                ),
                # Every image the output binding names is this module's to
                # declare: only the retained ones are outputs.
                (
                    ArtifactSpecRef(ArtifactOutputPlan, ImageArtifactType, name)
                    for name in output_names
                ),
            )
        )
        return tuple(outputs)



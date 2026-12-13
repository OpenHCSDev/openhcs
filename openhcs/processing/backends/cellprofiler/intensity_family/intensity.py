"""Intensity-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.axes.alias_property import AliasProperty
from arraypipe.callable.object_label_execution_modes import SliceAlignedLabels
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.callable.runtime_batch_contracts import (
    RuntimeBatchInvocationRequest,
    SliceIndexRuntimeParameter,
)
from arraypipe.callable.runtime_batch_executors import (
    RuntimePure2DSliceBatchRequest,
    measurement_image_batch_executor,
    pure_2d_batch_executor,
)
from arraypipe.equivalence.measurement_features import TieSensitiveLocationValueFeatureRelation
from arraypipe.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
    RuntimeMeasurementFeatureRelationDeclaration,
    RuntimeMeasurementFeatureSemanticMarker,
)
from arraypipe.memory import numpy as numpy_decorator
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import dense_object_label_measurement_row_domain
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_profile import RuntimeProfileLogger
from arraypipe.payload.runtime_tabular_values import MeasurementObjectRowIdentity

from collections.abc import Mapping
from dataclasses import dataclass
from typing import ClassVar

from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedWideMeasurementRowsModule
from openhcs.interop.cellprofiler.module_measurement_features import (
    IntensityFeature,
    ObjectLocationFeature,
)
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_completion import (
    MissingObjectMeasurementValuePolicy,
)

from openhcs.processing.backends.cellprofiler.intensity_family.object_intensity_backend import (
    ImageIntensityOutput,
    ObjectIntensityBackendStrategy,
    ObjectIntensityLabelInput,
    ObjectIntensityPreparedLabels,
    object_intensity_backend,
)


from collections.abc import Callable, Hashable
from dataclasses import field
import logging
import time
from typing import TypeAlias
import numpy as np
from openhcs.interop.cellprofiler.runtime.measurement_execution_support import (
    PreparedObjectMeasurementInvocation,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    CellProfilerBackendSelection,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import (
    ObjectIntensityArrays,
    ObjectIntensityFeatureValues,
)

logger = logging.getLogger(__name__)
ObjectIntensityRuntimeRequest: TypeAlias = (
    RuntimePure2DSliceBatchRequest | RuntimeBatchInvocationRequest
)


class MaxIntensityLocationFeature(ObjectLocationFeature):
    """Location feature tied to the corresponding maximum-intensity value."""


@dataclass(frozen=True)
class ObjectIntensityMeasurement(ObjectIntensityFeatureValues[float]):
    """Per-object CellProfiler-compatible intensity measurements."""

    slice_index: int
    object_label: int

    @classmethod
    def from_backend_arrays(
        cls, arrays: ObjectIntensityArrays, *, index: int, label: int, slice_index: int
    ) -> ObjectIntensityMeasurement:
        """Materialize one CellProfiler object-intensity row from backend arrays."""
        return cls(
            slice_index=slice_index,
            object_label=int(label),
            **arrays.scalar_kwargs(index),
        )


@dataclass(frozen=True, kw_only=True)
class ObjectIntensityMeasurementAxisContext:
    """Runtime row-axis context for one object-intensity measurement plane."""

    slice_index: int
    object_domain: tuple[int, ...] | None = None
    object_row_identity: MeasurementObjectRowIdentity | None = None

    def object_labels_for(self, measured_labels: np.ndarray) -> np.ndarray:
        return np.asarray(
            (
                self.object_domain
                if self.object_domain is not None
                else tuple((int(label) for label in measured_labels))
            ),
            dtype=np.int32,
        )

    def axis_columns_for(self, row_count: int) -> dict[str, np.ndarray]:
        columns: dict[str, np.ndarray] = {
            MeasurementRowAxisField.SLICE_INDEX.value: np.full(
                row_count, self.slice_index, dtype=np.int64
            ),
        }
        return columns


@dataclass(frozen=True)
class ObjectIntensityMeasurementRows(
    ObjectIntensityMeasurementAxisContext, ObjectMeasurementColumnarRows
):
    """Columnar object-intensity measurements for runtime lookup paths."""

    fields: ClassVar[tuple[FieldSpec, ...]] = (
        FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
        FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
        *(
            FieldSpec(
                feature_field.name,
                float,
                required=feature_field.required,
            )
            for feature_field in FieldSpec.from_dataclass_type(
                ObjectIntensityFeatureValues
            )
        ),
    )
    arrays: ObjectIntensityArrays
    _columns: dict[str, np.ndarray] = field(repr=False, compare=False)

    @classmethod
    def from_arrays(
        cls,
        arrays: ObjectIntensityArrays,
        *,
        slice_index: int,
        object_domain: tuple[int, ...] | None = None,
        object_row_identity: MeasurementObjectRowIdentity | None = None,
    ) -> ObjectIntensityMeasurementRows:
        axis_context = ObjectIntensityMeasurementAxisContext(
            slice_index=slice_index,
            object_domain=object_domain,
            object_row_identity=object_row_identity,
        )
        object_labels = axis_context.object_labels_for(arrays.object_labels)
        row_count = int(object_labels.size)
        measured_index_by_label = {
            int(label): index for index, label in enumerate(arrays.object_labels)
        }
        measured_indexes = np.asarray(
            [
                (
                    measured_index_by_label[label]
                    if label in measured_index_by_label
                    else -1
                )
                for label in object_labels
            ],
            dtype=np.int64,
        )
        measured_mask = measured_indexes >= 0

        def align_column(values: np.ndarray) -> np.ndarray:
            return _align_intensity_column(
                values, object_labels, measured_indexes, measured_mask
            )

        columns: dict[str, np.ndarray] = {
            **axis_context.axis_columns_for(row_count),
            MeasurementRowAxisField.OBJECT_LABEL.value: object_labels,
            **arrays.aligned_feature_columns(align_column),
        }
        return cls(
            arrays=arrays,
            slice_index=slice_index,
            object_domain=object_domain,
            object_row_identity=object_row_identity,
            _columns=columns,
        )

    columns: ClassVar[AliasProperty[dict[str, np.ndarray]]] = AliasProperty("_columns")

    def __post_init__(self) -> None:
        self.validate_fields()

    def __len__(self) -> int:
        return int(self._columns[MeasurementRowAxisField.OBJECT_LABEL.value].size)

    def __iter__(self):
        for row_index in range(len(self)):
            yield self[row_index]

    def __getitem__(self, index: int) -> ObjectIntensityMeasurement:
        columns = self._columns
        return ObjectIntensityMeasurement(
            slice_index=int(columns[MeasurementRowAxisField.SLICE_INDEX.value][index]),
            object_label=int(
                columns[MeasurementRowAxisField.OBJECT_LABEL.value][index]
            ),
            **ObjectIntensityMeasurement.scalar_kwargs_from_columns(columns, index),
        )
OBJECT_INTENSITY_DEFAULT_SLICE_INDEX = 0
OBJECT_INTENSITY_PREPARED_LABELS_KWARG = "object_intensity_prepared_labels"


def _align_intensity_column(
    measured_values: np.ndarray,
    object_labels: np.ndarray,
    measured_indexes: np.ndarray,
    measured_mask: np.ndarray,
) -> np.ndarray:
    """Align measured object rows to a declared object-label domain."""
    values = np.asarray(measured_values)
    aligned = np.zeros(
        measured_indexes.size, dtype=np.result_type(values.dtype, np.float64)
    )
    if measured_mask.any():
        aligned[measured_mask] = values[measured_indexes[measured_mask]]
        measured_extent = int(np.max(np.asarray(object_labels)[measured_mask]))
    else:
        measured_extent = 0
    aligned[np.asarray(object_labels) > measured_extent] = np.nan
    return aligned


@dataclass(frozen=True)
class _ObjectIntensityRuntimeKwargs:
    labels: ObjectLabelValue
    object_intensity_backend_provider: BackendProviderInput = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )
    slice_index: int | None = None

    @classmethod
    def from_mapping(cls, kwargs: Mapping[str, object]) -> _ObjectIntensityRuntimeKwargs:
        if "labels" not in kwargs:
            raise ValueError("Object-intensity runtime kwargs are missing 'labels'.")
        labels = kwargs["labels"]
        if not isinstance(labels, ObjectLabelValue):
            raise TypeError(
                "Object-intensity runtime labels must be an already-projected "
                f"ObjectLabelValue, got {type(labels).__name__}."
            )
        backend_provider = (
            kwargs["object_intensity_backend_provider"]
            if "object_intensity_backend_provider" in kwargs
            else DEFAULT_CELLPROFILER_BACKEND_SELECTION
        )
        return cls(
            labels=labels,
            object_intensity_backend_provider=backend_provider,
            slice_index=kwargs.get("slice_index"),
        )


@dataclass(frozen=True, kw_only=True)
class ObjectIntensityMeasurementContext(ObjectIntensityMeasurementAxisContext):
    """Nominal measurement context for object-intensity execution."""

    labels: ObjectIntensityLabelInput
    backend_provider: type[CellProfilerBackendSelection]
    prepared_labels: ObjectIntensityPreparedLabels | None = None

    @classmethod
    def from_function_arguments(
        cls,
        *,
        labels: ObjectIntensityLabelInput,
        backend_provider: BackendProviderInput,
        slice_index: int,
        object_domain: tuple[int, ...] | None = None,
        object_row_identity: MeasurementObjectRowIdentity | None = None,
        prepared_labels: ObjectIntensityPreparedLabels | None = None,
    ) -> ObjectIntensityMeasurementContext:
        return cls(
            labels=labels,
            backend_provider=CellProfilerBackendSelection.from_input(
                backend_provider
            ),
            slice_index=int(slice_index),
            object_domain=object_domain,
            object_row_identity=object_row_identity,
            prepared_labels=prepared_labels,
        )

    @classmethod
    def from_runtime_request(
        cls, request: ObjectIntensityRuntimeRequest
    ) -> ObjectIntensityMeasurementContext:
        kwargs = request.kwargs
        _decoded_kwargs = _ObjectIntensityRuntimeKwargs.from_mapping(kwargs)
        labels = _decoded_kwargs.labels
        backend_provider = _decoded_kwargs.object_intensity_backend_provider
        prepared_labels = ObjectIntensityPreparedLabels.coerce_optional(
            kwargs[OBJECT_INTENSITY_PREPARED_LABELS_KWARG]
            if OBJECT_INTENSITY_PREPARED_LABELS_KWARG in kwargs
            else None
        )
        return cls(
            labels=labels,
            backend_provider=CellProfilerBackendSelection.from_input(
                backend_provider
            ),
            slice_index=(
                int(_decoded_kwargs.slice_index)
                if "slice_index" in kwargs
                else OBJECT_INTENSITY_DEFAULT_SLICE_INDEX
            ),
            prepared_labels=prepared_labels,
        )

    def batch_key_items(self) -> tuple[tuple[str, Hashable], ...]:
        return (
            (
                "object_intensity_backend_provider",
                self.backend_provider.semantic_identity(),
            ),
            ("slice_index", self.slice_index),
        )

    def for_context_measure_object_intensity(self, image: ImagePayload) -> tuple[np.ndarray, ObjectIntensityMeasurementRows]:
        """Handle context presence for measure_object_intensity."""
        if self.prepared_labels is not None:
            object_domain = self.object_domain
            object_row_identity = self.object_row_identity
        else:
            measurement_label_array = object_label_dense_array(self.labels, dtype=np.int32)
            object_domain = dense_object_label_measurement_row_domain(
                self.labels, measurement_label_array
            )
            object_row_identity = None
        return (
            image,
            ObjectIntensityMeasurementRequest.for_context(
                self,
                image=image,
                object_domain=object_domain,
                object_row_identity=object_row_identity,
            ).measurements(),
        )


@dataclass(frozen=True, kw_only=True)
class ObjectIntensityMeasurementRequest(ObjectIntensityMeasurementContext):
    """Executable request for one object-intensity image/label plane."""

    image: ImageIntensityOutput

    @classmethod
    def for_context(
        cls,
        context: ObjectIntensityMeasurementContext,
        *,
        image: ImageIntensityOutput,
        object_domain: tuple[int, ...] | None,
        object_row_identity: MeasurementObjectRowIdentity | None,
    ) -> ObjectIntensityMeasurementRequest:
        return cls(
            image=image,
            labels=context.labels,
            backend_provider=context.backend_provider,
            slice_index=context.slice_index,
            object_domain=object_domain,
            object_row_identity=object_row_identity,
            prepared_labels=context.prepared_labels,
        )

    @property
    def measurement_image(self) -> np.ndarray:
        image = np.asarray(self.image.data)
        mask = self.image.mask
        if mask is None:
            return image
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.shape != image.shape:
            raise ValueError(
                "Object-intensity image mask must match the measurement domain; "
                f"got {mask_array.shape!r} and {image.shape!r}."
            )
        return np.where(mask_array, image, np.nan)

    @property
    def dense_labels(self) -> np.ndarray:
        if self.prepared_labels is not None:
            return self.prepared_labels.dense_labels
        return object_label_dense_array(self.labels, dtype=np.int32)

    @property
    def measurement_object_domain(self) -> tuple[int, ...]:
        """Return the object-intensity row domain without fabricating sparse IDs."""
        if self.object_domain is not None:
            return self.object_domain
        if self.prepared_labels is not None:
            return self.prepared_labels.object_domain
        return dense_object_label_measurement_row_domain(self.labels, self.dense_labels)

    def measurements(self) -> ObjectIntensityMeasurementRows:
        """Measure this image/label plane through the selected backend."""
        prepared_labels = (
            self.prepared_labels
            if self.prepared_labels is not None
            else ObjectIntensityPreparedLabels.from_source(
                self.labels, self.dense_labels
            )
        )
        intensity_arrays = object_intensity_backend(
            backend_provider=self.backend_provider
        ).measure_prepared(self.measurement_image, prepared_labels)
        return ObjectIntensityMeasurementRows.from_arrays(
            intensity_arrays,
            slice_index=self.slice_index,
            object_domain=self.measurement_object_domain,
            object_row_identity=self.object_row_identity,
        )


def measure_object_intensity_batch(
    request: RuntimePure2DSliceBatchRequest,
) -> list[object]:
    return request.execute_each()


def measure_object_intensity_measurement_image_batch(
    func: Callable[..., object],
    requests: tuple[RuntimeBatchInvocationRequest, ...],
    execute_request: Callable[
        [Callable[..., object], RuntimeBatchInvocationRequest], object
    ],
) -> list[object]:
    """Batch intensity measurement images that share one object-label domain."""
    outputs: list[object | None] = [None] * len(requests)
    for group in _object_intensity_batch_groups(requests):
        if len(group) <= 1:
            index, request = group[0]
            outputs[index] = execute_request(func, request)
            continue
        first_request = group[0][1]
        prepared_labels = _object_intensity_prepared_labels_for_batch_group(group)
        if prepared_labels is None:
            for index, request in group:
                outputs[index] = execute_request(func, request)
            continue
        backend = object_intensity_backend(
            backend_provider=ObjectIntensityMeasurementContext.from_runtime_request(
                first_request
            ).backend_provider
        )
        images = tuple(
            (np.asarray(request.image.data) for _index, request in group)
        )
        batch_started_at = time.perf_counter()
        measurement_batches = backend.measure_prepared_batch(images, prepared_labels)
        RuntimeProfileLogger.log(
            logger,
            "object_intensity_prepared_batch",
            time.perf_counter() - batch_started_at,
            images=len(images),
            objects=prepared_labels.object_count,
        )
        for measurement_arrays, (index, request) in zip(
            measurement_batches, group, strict=True
        ):
            rows_started_at = time.perf_counter()
            rows = ObjectIntensityMeasurementRows.from_arrays(
                measurement_arrays,
                slice_index=ObjectIntensityMeasurementContext.from_runtime_request(
                    request
                ).slice_index,
                object_domain=prepared_labels.object_domain,
                object_row_identity=prepared_labels.measurement_row_identity,
            )
            RuntimeProfileLogger.log(
                logger,
                "object_intensity_rows_from_arrays",
                time.perf_counter() - rows_started_at,
                rows=len(rows),
            )
            outputs[index] = (request.image, rows)
    return [output for output in outputs if output is not None]


def _object_intensity_prepared_labels_for_batch_group(
    group: tuple[tuple[int, RuntimeBatchInvocationRequest], ...],
) -> ObjectIntensityPreparedLabels | None:
    first_request = group[0][1]
    return first_request.handle_object_intensity_prepared_labels_for_batch_group(ObjectIntensityMeasurementContext, ObjectIntensityPreparedLabels)


def _object_intensity_batch_groups(
    requests: tuple[RuntimeBatchInvocationRequest, ...],
) -> tuple[tuple[tuple[int, RuntimeBatchInvocationRequest], ...], ...]:
    grouped_requests: dict[
        tuple[tuple[str, Hashable], ...],
        list[tuple[int, RuntimeBatchInvocationRequest]],
    ] = {}
    singleton_groups: list[tuple[tuple[int, RuntimeBatchInvocationRequest], ...]] = []
    for index, request in enumerate(requests):
        key = _object_intensity_batch_key(request)
        if key is None:
            singleton_groups.append(((index, request),))
            continue
        if key not in grouped_requests:
            grouped_requests[key] = []
        grouped_requests[key].append((index, request))
    return (*(tuple(group) for group in grouped_requests.values()), *singleton_groups)


def _object_intensity_batch_key(
    request: RuntimeBatchInvocationRequest,
) -> tuple[tuple[str, Hashable], ...] | None:
    return request.execution_mode._object_intensity_batch_key(request, ObjectIntensityMeasurementContext, PreparedObjectMeasurementInvocation)


@numpy_decorator(contract=FlexibleContract)
@special_inputs("labels")
@object_label_input_execution_mode(SliceAlignedLabels)
@runtime_bound_parameters(SliceIndexRuntimeParameter)
def measure_object_intensity(
    image: ImagePayload,
    labels: ObjectLabelValue,
    object_intensity_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int = OBJECT_INTENSITY_DEFAULT_SLICE_INDEX,
    object_intensity_prepared_labels: ObjectIntensityPreparedLabels | None = None,
) -> tuple[np.ndarray, ObjectIntensityMeasurementRows]:
    """Measure CellProfiler intensity features for identified objects.

    Args:
        labels: Object-label plane defining the regions that receive separate
            intensity measurements.
        object_intensity_prepared_labels: Prepared label-index projection reused
            by batched object measurements; leave unset for ordinary calls.
    """
    context = ObjectIntensityMeasurementContext.from_function_arguments(
        labels=labels,
        backend_provider=object_intensity_backend_provider,
        slice_index=slice_index,
        prepared_labels=object_intensity_prepared_labels,
    )
    return context.for_context_measure_object_intensity(image)


def prepare_measure_object_intensity() -> None:
    """Prepare object-intensity backend kernels before measured execution."""
    ObjectIntensityBackendStrategy.prepare_registered_family()


measure_object_intensity.__arraypipe_prepare__ = prepare_measure_object_intensity
measurement_image_batch_executor(measure_object_intensity_measurement_image_batch)(
    measure_object_intensity
)
pure_2d_batch_executor(measure_object_intensity_batch)(measure_object_intensity)


class MeasureObjectIntensityObjectMeasurementRowPolicy(
    DeclaredObjectMeasurementRowPolicy
):
    """Object-intensity rows are dense columnar rows over the declared domain."""

    missing_value_policy = (
        MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT
    )


class MeasureObjectIntensityModule(
    MeasureObjectIntensityObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
    SourceQualifiedWideMeasurementRowsModule,
    IntensityFeature,
):
    module_name = "MeasureObjectIntensity"
    function_name = "measure_object_intensity"
    measurement_category_prefixes = (("intensity",), ("location",))

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Feature families emitted by MeasureObjectIntensity."""

        INTEGRATED_INTENSITY = ("IntegratedIntensity", (), (IntensityFeature,))
        MEAN_INTENSITY = ("MeanIntensity", (), (IntensityFeature,))
        STD_INTENSITY = ("StdIntensity", (), (IntensityFeature,))
        MIN_INTENSITY = ("MinIntensity", (), (IntensityFeature,))
        MAX_INTENSITY = ("MaxIntensity", (), (IntensityFeature,))
        INTEGRATED_INTENSITY_EDGE = (
            "IntegratedIntensityEdge",
            (),
            (IntensityFeature,),
        )
        MEAN_INTENSITY_EDGE = ("MeanIntensityEdge", (), (IntensityFeature,))
        STD_INTENSITY_EDGE = ("StdIntensityEdge", (), (IntensityFeature,))
        MIN_INTENSITY_EDGE = ("MinIntensityEdge", (), (IntensityFeature,))
        MAX_INTENSITY_EDGE = ("MaxIntensityEdge", (), (IntensityFeature,))
        MASS_DISPLACEMENT = ("MassDisplacement", (), (IntensityFeature,))
        LOWER_QUARTILE_INTENSITY = (
            "LowerQuartileIntensity",
            (),
            (IntensityFeature,),
        )
        MEDIAN_INTENSITY = ("MedianIntensity", (), (IntensityFeature,))
        MAD_INTENSITY = ("MADIntensity", (), (IntensityFeature,))
        UPPER_QUARTILE_INTENSITY = (
            "UpperQuartileIntensity",
            (),
            (IntensityFeature,),
        )
        CENTER_MASS_INTENSITY_X = (
            "CenterMassIntensity_X",
            (),
            (ObjectLocationFeature,),
        )
        CENTER_MASS_INTENSITY_Y = (
            "CenterMassIntensity_Y",
            (),
            (ObjectLocationFeature,),
        )
        CENTER_MASS_INTENSITY_Z = (
            "CenterMassIntensity_Z",
            (),
            (ObjectLocationFeature,),
        )
        MAX_INTENSITY_X = (
            "MaxIntensity_X",
            (),
            (MaxIntensityLocationFeature,),
        )
        MAX_INTENSITY_Y = (
            "MaxIntensity_Y",
            (),
            (MaxIntensityLocationFeature,),
        )
        MAX_INTENSITY_Z = (
            "MaxIntensity_Z",
            (),
            (MaxIntensityLocationFeature,),
        )

        def source_qualified_name(self, source_image_name: str) -> str:
            """Return this member's exact CellProfiler source-qualified name."""
            category_qualifiers = tuple(
                dict.fromkeys(
                    marker_type.family_qualifier
                    for marker_type in self.semantic_markers
                    if marker_type.family_qualifier is not None
                )
            )
            if len(category_qualifiers) != 1:
                raise ValueError(
                    f"{type(self).__name__}.{self.name} requires exactly one "
                    f"measurement category, got {category_qualifiers!r}."
                )
            category = "".join(
                part[:1].upper() + part[1:]
                for part in category_qualifiers[0].split("_")
            )
            return "_".join((category, self.value, source_image_name))

    ignored_settings = (
        "Select images to measure",
        "Select objects to measure",
        "Hidden",
    )

    @classmethod
    def source_qualified_feature_name(
        cls,
        field_name: str,
        source_image_name: str,
    ) -> str:
        """Resolve a raw row field through its nominal feature declaration."""
        matches = tuple(
            feature
            for feature in cls.MeasurementFeature
            if feature.measurement_row_field_name == field_name
        )
        if len(matches) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one measurement feature for raw "
                f"field {field_name!r}, got {[feature.value for feature in matches]!r}."
            )
        return matches[0].source_qualified_name(source_image_name)

    @classmethod
    def derived_measurement_feature_relation_declarations(
        cls,
    ) -> tuple[RuntimeMeasurementFeatureRelationDeclaration, ...]:
        """Return marker-derived max-location to max-intensity relations."""
        features = tuple(cls.MeasurementFeature)
        return tuple(
            RuntimeMeasurementFeatureRelationDeclaration(
                source_feature,
                TieSensitiveLocationValueFeatureRelation(
                    target_feature=cls._single_target_feature_for_source(
                        source_feature,
                        features,
                        source_marker=MaxIntensityLocationFeature,
                        target_marker=IntensityFeature,
                    ),
                    source_marker=MaxIntensityLocationFeature,
                    target_marker=IntensityFeature,
                ),
            )
            for source_feature in features
            if MaxIntensityLocationFeature.matches_feature(source_feature)
        )

    @classmethod
    def _single_target_feature_for_source(
        cls,
        source_feature: RuntimeMeasurementFeature,
        features: tuple[RuntimeMeasurementFeature, ...],
        *,
        source_marker: type[RuntimeMeasurementFeatureSemanticMarker],
        target_marker: type[RuntimeMeasurementFeatureSemanticMarker],
    ) -> RuntimeMeasurementFeature:
        """Return the single marker-owned value target for an axis-suffixed source."""
        if not source_marker.matches_feature(source_feature):
            raise ValueError(
                f"{cls.__name__}.{source_feature.name} must carry "
                f"{source_marker.__name__}."
            )
        source_stem, separator, _axis_token = (
            source_feature.feature_family().rpartition("_")
        )
        if not separator:
            raise ValueError(
                f"{cls.__name__}.{source_feature.name} must have an axis suffix."
            )
        matches = tuple(
            target_feature
            for target_feature in features
            if target_marker.matches_feature(target_feature)
            and target_feature.feature_family() == source_stem
        )
        if len(matches) != 1:
            raise ValueError(
                f"{cls.__name__}.{source_feature.name} relation requires exactly "
                f"one {target_marker.__name__} target with family {source_stem!r}, "
                f"got {[feature.name for feature in matches]!r}."
            )
        return matches[0]


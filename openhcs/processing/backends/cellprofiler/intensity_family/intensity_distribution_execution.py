from __future__ import annotations

import time
from collections.abc import Mapping
from dataclasses import dataclass, field
from types import MappingProxyType

import numpy as np
from arraypipe.callable.object_label_execution_modes import SliceAlignedLabels
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
    ObjectMeasurementColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementIndexedDescriptorDeclaration,
)
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_label_domains import ObjectLabelDomain
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
)
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.runtime.object_measurement_missing_value_policies import MissingObjectMeasurementValueStrategy
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution import MeasureObjectIntensityDistributionModule
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_backend import (
    RadialDistributionBackendStrategy,
    radial_distribution_backend,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_heatmap import (
    IntensityDistributionSliceInput,
    _intensity_distribution_heatmap,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import (
    BinCountWantsScaledMixin,
    CenterChoice,
    IndexedRadialDistributionFeature,
    IntensityDistributionHeatmapGroup,
    IntensityDistributionHeatmapRuntimeOutput,
    RadialDistributionArrays,
    ZernikeMode,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.measurements.zernike import IntensityZernikeMeasurementRowsRequest
from openhcs.processing.backends.cellprofiler.measurements.zernike_descriptors import SourceImageNameSliceIndexMixin
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)


class RadialDistributionFeatureDeclaration(
    RuntimeMeasurementIndexedDescriptorDeclaration
):
    """Radial bin suffix ownership shared by production columns and lookup."""

    declaration_key = "cellprofiler_radial_distribution_bin"

    @classmethod
    def from_feature_name(
        cls, feature_name: str
    ) -> IndexedRadialDistributionFeature | None:
        tokens = tuple(normalize_runtime_identifier(feature_name).split("_"))
        suffix_width = cls.bin_suffix_width(tokens)
        if suffix_width is None:
            return None
        source_end = len(tokens) - suffix_width
        for feature in MeasureObjectIntensityDistributionModule.MeasurementFeature:
            prefix = tuple(
                normalize_runtime_identifier(
                    feature.source_qualified_name(source_image_name="")
                ).split("_")
            )
            if source_end <= len(prefix) or tokens[: len(prefix)] != prefix:
                continue
            return IndexedRadialDistributionFeature(
                feature=feature,
                source_image_name="_".join(tokens[len(prefix) : source_end]),
                bin_index=int(tokens[-suffix_width]),
                bin_count=int(tokens[-1]),
            )
        return None

    @classmethod
    def feature_name(cls, identity: object) -> str:
        if not isinstance(identity, IndexedRadialDistributionFeature):
            raise TypeError(
                "Radial feature rendering requires IndexedRadialDistributionFeature."
            )
        return CELLPROFILER_MEASUREMENT_DIALECT.projected_feature_name(
            identity.feature.source_qualified_name(
                source_image_name=identity.source_image_name
            ),
            (
                (MeasurementRowAxisField.BIN_INDEX.value, identity.bin_index),
                (MeasurementRowAxisField.BIN_COUNT.value, identity.bin_count),
            ),
        )

    @classmethod
    def indexed_suffix_token_width(cls, feature_tokens: tuple[str, ...]) -> int | None:
        if cls.from_feature_name("_".join(feature_tokens)) is None:
            return None
        return cls.bin_suffix_width(feature_tokens)

    @staticmethod
    def bin_suffix_width(feature_tokens: tuple[str, ...]) -> int | None:
        qualifier = next(
            qualifier
            for qualifier in CELLPROFILER_MEASUREMENT_DIALECT.row_qualifiers
            if qualifier.field_names
            == (
                MeasurementRowAxisField.BIN_INDEX.value,
                MeasurementRowAxisField.BIN_COUNT.value,
            )
        )
        return qualifier.suffix_token_width(feature_tokens, len(feature_tokens))


@dataclass(slots=True, kw_only=True)
class ObjectIntensityDistributionMeasurementColumnarRows(
    SourceImageNameSliceIndexMixin,
    ObjectMeasurementColumnarRows,
):
    """Columnar radial intensity-distribution rows."""

    object_row_identity = MeasurementObjectRowIdentity.LABEL_ID

    radial_arrays: RadialDistributionArrays
    object_ids: tuple[int, ...]
    bin_count: int
    _columns: Mapping[str, np.ndarray] = field(init=False, repr=False, compare=False)

    @classmethod
    def empty(
        cls,
        *,
        source_image_name: str,
        slice_index: int | None = None,
    ) -> ObjectIntensityDistributionMeasurementColumnarRows:
        return cls(
            radial_arrays=RadialDistributionArrays.empty(
                bin_count=0, wants_scaled=True
            ),
            object_ids=(),
            source_image_name=source_image_name,
            bin_count=0,
            slice_index=slice_index,
        )

    def __post_init__(self) -> None:
        object_ids = np.asarray(
            tuple((int(object_id) for object_id in self.object_ids)), dtype=np.int64
        )
        field_columns: list[tuple[FieldSpec, np.ndarray]] = [
            (FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int), object_ids),
            (
                FieldSpec(MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, str),
                np.full(object_ids.size, self.source_image_name, dtype=object),
            ),
        ]
        object_has_pixels_by_index = self.radial_arrays.object_has_pixels
        fraction_at_distance = self.radial_arrays.fraction_at_distance
        mean_pixel_fraction = self.radial_arrays.mean_pixel_fraction
        radial_cv_by_bin = self.radial_arrays.radial_cv_by_bin
        radial_cv_missing_values = RadialCVMissingValueAuthority.values(
            object_ids,
            object_has_pixels_by_index,
        )
        source_indices = object_ids - 1
        valid_objects = (source_indices >= 0) & (
            source_indices < object_has_pixels_by_index.size
        )
        valid_positions = np.flatnonzero(valid_objects)
        valid_objects[valid_positions] = object_has_pixels_by_index[
            source_indices[valid_positions]
        ]
        measured_positions = np.flatnonzero(valid_objects)
        measured_indices = source_indices[measured_positions]
        for bin_idx in range(self.radial_arrays.n_bins):
            bin_index = bin_idx + 1
            radial_cv = radial_cv_by_bin[bin_idx]
            fraction_values = np.full(object_ids.size, np.nan, dtype=np.float64)
            mean_values = np.full(object_ids.size, np.nan, dtype=np.float64)
            cv_values = np.asarray(
                [radial_cv_missing_values[int(label)] for label in object_ids],
                dtype=np.float64,
            )
            fraction_values[measured_positions] = fraction_at_distance[
                measured_indices, bin_idx
            ]
            mean_values[measured_positions] = mean_pixel_fraction[
                measured_indices, bin_idx
            ]
            measured_cv = np.asarray(radial_cv[measured_indices], dtype=np.float64)
            cv_values[measured_positions] = np.where(
                np.isfinite(measured_cv), measured_cv, 0.0
            )
            for feature, feature_values in (
                (
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.FRACTION_AT_DISTANCE,
                    fraction_values,
                ),
                (
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.MEAN_FRACTION,
                    mean_values,
                ),
                (
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.RADIAL_CV,
                    cv_values,
                ),
            ):
                field_columns.append(
                    (
                        FieldSpec(
                            RadialDistributionFeatureDeclaration.feature_name(
                                IndexedRadialDistributionFeature(
                                    feature=feature,
                                    source_image_name=self.source_image_name,
                                    bin_index=bin_index,
                                    bin_count=self.bin_count,
                                )
                            ),
                            float,
                        ),
                        feature_values,
                    )
                )
        if self.slice_index is not None:
            field_columns.append(
                (
                    FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                    np.full(object_ids.size, int(self.slice_index), dtype=np.int32),
                )
            )
        self._fields = tuple(field_spec for field_spec, _values in field_columns)
        self._columns = MappingProxyType(
            {field_spec.name: values for field_spec, values in field_columns}
        )
        self.validate_fields()


@dataclass(frozen=True)
class DeclaredRadialDistributionObjectRow:
    """Array row for a declared object ID, including absent measured objects."""

    object_label: int
    measured_object_count: int

    @property
    def array_index(self) -> int | None:
        index = int(self.object_label) - 1
        if index < 0 or index >= int(self.measured_object_count):
            return None
        return index


class RadialCVMissingValueAuthority:
    """CellProfiler missing-row values for RadialCV over a dense object domain."""

    @classmethod
    def values(
        cls,
        object_ids: np.ndarray,
        object_has_pixels_by_index: np.ndarray,
    ) -> Mapping[int, float]:
        measured_positive_extent = cls.measured_positive_extent(
            object_ids,
            object_has_pixels_by_index,
        )
        strategy = MissingObjectMeasurementValueStrategy.for_enum_member(
            MeasureObjectIntensityDistributionModule.missing_value_policy
        )
        return {
            int(object_id): strategy.missing_value_for(
                object_id=int(object_id),
                label_payload=(),
                field_name=(
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.RADIAL_CV.value
                ),
                positive_label_extent=measured_positive_extent,
            )
            for object_id in object_ids
        }

    @staticmethod
    def measured_positive_extent(
        object_ids: np.ndarray,
        object_has_pixels_by_index: np.ndarray,
    ) -> int:
        measured_ids: list[int] = []
        for object_id in object_ids:
            object_row = DeclaredRadialDistributionObjectRow(
                int(object_id),
                object_has_pixels_by_index.size,
            )
            obj_idx = object_row.array_index
            if obj_idx is not None and bool(object_has_pixels_by_index[obj_idx]):
                measured_ids.append(int(object_id))
        if not measured_ids:
            return 0
        return max(measured_ids)


@dataclass(frozen=True)
class IntensityDistributionProfiler:
    """Bound profiler for object intensity-distribution measurement phases."""

    function_name: str

    def record(self, label: str, started_at: float, **fields: object) -> None:
        runtime_profiler.log(
            label,
            time.perf_counter() - started_at,
            function=self.function_name,
            **fields,
        )

    def record_rows(self, label: str, started_at: float, row_count: int) -> None:
        self.record(label, started_at, rows=row_count)


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionMeasurementRequest(BinCountWantsScaledMixin):
    """Executable intensity-distribution request for one aligned slice."""

    slice_input: IntensityDistributionSliceInput
    source_image_name: str
    wants_zernikes: ZernikeMode
    zernike_degree: int
    radial_backend: RadialDistributionBackendStrategy
    zernike_backend_provider: BackendProviderInput
    profiler: IntensityDistributionProfiler

    def rows(self) -> ColumnarRows:
        labels_2d = self.slice_input.radial_labels
        object_ids = self.slice_input.object_domain
        if not object_ids:
            return ObjectIntensityDistributionMeasurementColumnarRows.empty(
                source_image_name=self.source_image_name,
                slice_index=self.slice_input.slice_index,
            )
        phase_started_at = time.perf_counter()
        radial_arrays = self.radial_backend.for_image(
            self.slice_input.image
        ).measure_self_centered(
            labels_2d,
            bin_count=self.bin_count,
            wants_scaled=self.wants_scaled,
            maximum_radius=self.maximum_radius,
        )
        self.profiler.record(
            "idist_radial_backend",
            phase_started_at,
            nobjects=len(object_ids),
            bins=radial_arrays.n_bins,
        )
        phase_started_at = time.perf_counter()
        measurements = ObjectIntensityDistributionMeasurementColumnarRows(
            radial_arrays=radial_arrays,
            object_ids=object_ids,
            source_image_name=self.source_image_name,
            bin_count=self.bin_count,
            slice_index=self.slice_input.slice_index,
        )
        self.profiler.record_rows(
            "idist_radial_rows", phase_started_at, len(measurements)
        )
        if self.wants_zernikes != ZernikeMode.NONE:
            phase_started_at = time.perf_counter()
            zernike_measurements = IntensityZernikeMeasurementRowsRequest(
                image=self.slice_input.image,
                labels=self.slice_input.labels,
                image_mask=self.slice_input.image_mask,
                max_order=self.zernike_degree,
                object_ids=object_ids,
                source_image_name=self.source_image_name,
                include_phase=self.wants_zernikes == ZernikeMode.MAGNITUDES_AND_PHASE,
                slice_index=self.slice_input.slice_index,
                row_identity=MeasurementObjectRowIdentity.LABEL_ID,
                backend_provider=self.zernike_backend_provider,
            ).rows()
            measurements = MeasurementProjectedColumnarRows(
                MappingProxyType(
                    {**measurements.columns, **zernike_measurements.columns}
                ),
                fields=FieldSpec.merge_exact(
                    (measurements.fields, zernike_measurements.fields)
                ),
                declared_object_measurement_domain_covered=True,
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )
            self.profiler.record_rows(
                "idist_zernike_rows", phase_started_at, len(measurements)
            )
        return measurements


@numpy(contract=Pure2DContract)
@special_inputs("labels")
@object_label_input_execution_mode(SliceAlignedLabels)
@runtime_bound_parameters(
    SliceIndexRuntimeParameter,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
)
def measure_object_intensity_distribution(
    image: ImagePayload,
    labels: ObjectLabelValue,
    bin_count: int = 4,
    wants_scaled: bool = True,
    maximum_radius: int = 100,
    wants_zernikes: ZernikeMode = ZernikeMode.NONE,
    zernike_degree: int = 9,
    center_choice: CenterChoice = CenterChoice.SELF,
    radial_distribution_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    zernike_backend_provider: BackendProviderInput = (
        MeasureObjectIntensityDistributionModule.zernike_backend_provider
    ),
    slice_index: int | None = None,
    heatmap_groups: tuple[IntensityDistributionHeatmapGroup, ...] = (),
    heatmap_outputs: tuple[IntensityDistributionHeatmapRuntimeOutput, ...] = (),
) -> tuple[np.ndarray | AlignedImageStack, ColumnarRows]:
    """Measure CellProfiler-compatible object intensity distribution rows.

    Args:
        labels: Object-label plane defining the regions for radial-distribution
            and Zernike measurements.
        heatmap_groups: Ordered heatmap declarations selecting the source image,
            object set, radial bin or measurement, colormap, and output name for
            each retained heatmap.
    """
    total_started_at = time.perf_counter()
    profiler = IntensityDistributionProfiler(
        function_name="measure_object_intensity_distribution"
    )
    del center_choice
    source_image_names = image.metadata.source_image_names
    if len(source_image_names) != 1:
        raise ValueError(
            "MeasureObjectIntensityDistribution requires exactly one declared "
            f"source image name, got {source_image_names!r}."
        )
    source_image_name = source_image_names[0]
    radial_backend = radial_distribution_backend(
        backend_provider=radial_distribution_backend_provider
    )
    image_array = np.asarray(image.data)
    image_mask = image.mask
    projected_mask = image.mask_for_data(image_array)
    if image_mask is not None and projected_mask is None:
        raise ValueError(
            "MeasureObjectIntensityDistribution image mask must already match "
            f"the projected image domain; got mask {np.shape(image_mask)!r} for "
            f"image {image_array.shape!r}."
        )
    slice_input = IntensityDistributionSliceInput.from_aligned_arrays(
        image=image_array,
        image_mask=(
            None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
        ),
        labels=labels,
        slice_index=0 if slice_index is None else int(slice_index),
    )
    measurements = IntensityDistributionMeasurementRequest(
        slice_input=slice_input,
        source_image_name=source_image_name,
        bin_count=bin_count,
        wants_scaled=wants_scaled,
        maximum_radius=maximum_radius,
        wants_zernikes=wants_zernikes,
        zernike_degree=zernike_degree,
        radial_backend=radial_backend,
        zernike_backend_provider=zernike_backend_provider,
        profiler=profiler,
    ).rows()
    profiler.record_rows("idist_total", total_started_at, len(measurements))
    active_heatmap_groups = tuple(
        group for group in heatmap_groups if group.save_display
    )
    runtime_heatmap_groups = tuple(output.group for output in heatmap_outputs)
    if active_heatmap_groups != runtime_heatmap_groups:
        raise ValueError(
            "MeasureObjectIntensityDistribution runtime heatmaps do not match "
            "the public saved-heatmap groups: "
            f"{runtime_heatmap_groups!r} != {active_heatmap_groups!r}."
        )
    output = (
        pack_aligned_image_outputs(
            tuple(
                _intensity_distribution_heatmap(
                    image,
                    request,
                    radial_backend=radial_backend,
                )
                for request in heatmap_outputs
            )
        )
        if heatmap_outputs
        else image
    )
    return (output, measurements)


def _prepare_measure_object_intensity_distribution() -> None:
    """Compile radial-distribution and intensity-Zernike kernels before execution."""
    image = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32).reshape((64, 64))
    labels = np.zeros((64, 64), dtype=np.int32)
    labels[8:24, 8:24] = 1
    labels[32:56, 32:56] = 2
    measure_object_intensity_distribution.__wrapped__(
        ImagePayloadMetadata(source_image_names=("prepare_image",)).attach_to(image),
        ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels),
            domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
        ),
        bin_count=4,
        wants_scaled=True,
        maximum_radius=100,
        wants_zernikes=ZernikeMode.MAGNITUDES_AND_PHASE,
        zernike_degree=9,
    )


measure_object_intensity_distribution.__arraypipe_prepare__ = (
    _prepare_measure_object_intensity_distribution
)

"""Texture-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
    RuntimeMeasurementFeature,
)
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import ObjectLabelDomain
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)


from collections.abc import Sequence
from dataclasses import dataclass, fields
from types import MappingProxyType
from typing import Annotated, ClassVar

from arraypipe.pipeline.function_contracts import special_inputs
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedWideMeasurementRowsModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.processing.backends.cellprofiler.measurements.texture_numba import (
    HaralickTextureBackendStrategy,
    ObjectTextureCropBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
import numpy as np

from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    cellprofiler_enum_from_literal,
)
from openhcs.interop.cellprofiler.measurement_scope import (
    CellProfilerMeasurementTargetScope,
    coerce_cellprofiler_measurement_target_scope,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import ScopedMeasurementModule
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily, setting_values
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_int,
)


class MeasureTextureObjectMeasurementRowPolicy(
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy
):
    """Complete texture rows against the exact projected nominal label domain."""

    row_identity = MeasurementObjectRowIdentity.ROW_SEQUENCE

    def row_identity_axis_fields(
        self,
        axis_fields: Sequence[str],
        *,
        label_payload: RuntimeCallableArgument | None = None,
    ) -> tuple[str, ...]:
        """Use every field of the nominal texture axis as row identity."""
        del label_payload
        return tuple(
            dict.fromkeys(
                (
                    *axis_fields,
                    *(field.name for field in fields(TextureMeasurementAxis)),
                )
            )
        )


def _measure_texture_scope(value: str) -> CellProfilerMeasurementTargetScope:
    """Parse CellProfiler's texture target-scope literals."""

    return cellprofiler_enum_from_literal(
        CellProfilerMeasurementTargetScope,
        value,
        aliases={
            "images": CellProfilerMeasurementTargetScope.IMAGE,
            "objects": CellProfilerMeasurementTargetScope.OBJECT,
        },
    )


class MeasureTextureModule(
    MeasureTextureObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ScopedMeasurementModule,
    SourceQualifiedWideMeasurementRowsModule,
):
    module_name = "MeasureTexture"
    function_name = "measure_texture"
    function_variants = ("measure_texture_objects",)
    measurement_category_prefixes = (("texture",),)
    measurement_scope_binding = SettingToKeywordBinding(
        SettingNameFamily(
            "Measure images or objects?",
            aliases=("Measure whole images or objects?",),
        ),
        "measurement_scope",
        _measure_texture_scope,
    )
    ignored_settings = (
        "Hidden",
        "Angles to measure",
        "Measure Gabor features?",
        "Number of angles to compute for Gabor",
    )

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Haralick feature families emitted by MeasureTexture."""

        ANGULAR_SECOND_MOMENT = "AngularSecondMoment"
        CONTRAST = "Contrast"
        CORRELATION = "Correlation"
        VARIANCE = "Variance"
        INVERSE_DIFFERENCE_MOMENT = "InverseDifferenceMoment"
        SUM_AVERAGE = "SumAverage"
        SUM_VARIANCE = "SumVariance"
        SUM_ENTROPY = "SumEntropy"
        ENTROPY = "Entropy"
        DIFFERENCE_VARIANCE = "DifferenceVariance"
        DIFFERENCE_ENTROPY = "DifferenceEntropy"
        INFO_MEAS1 = ("InfoMeas1", (), (), (), "info_meas1")
        INFO_MEAS2 = ("InfoMeas2", (), (), (), "info_meas2")

    texture_scale_setting = "Texture scale to measure"
    gray_levels_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Enter how many gray levels to measure the texture at"
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding(
            gray_levels_setting,
            "gray_levels",
            parse_cellprofiler_int,
        ),
    )

    @classmethod
    def haralick_feature_prefixes(cls) -> tuple[str, ...]:
        del cls
        return tuple(
            f"{normalize_runtime_identifier(feature_name)}_"
            for feature_name in F_HARALICK
        )

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        bound = cls._bind_declared_settings(module, binder=binder)
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        texture_scales = setting_values(module, cls.texture_scale_setting)
        if texture_scales:
            parsed_scales = tuple(
                (parse_cellprofiler_int(value) for value in texture_scales)
            )
            kwargs["scale"] = (
                parsed_scales[0] if len(parsed_scales) == 1 else parsed_scales
            )
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(cls.texture_scale_setting), None
            )
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=cls.postprocess_bound_settings(
                module, BoundModuleSettings(kwargs, unmapped_kwargs)
            ),
        )


F_HARALICK = [feature.value for feature in MeasureTextureModule.MeasurementFeature]
N_DIRECTIONS_2D = 4
TextureScale = Annotated[
    int | tuple[int, ...] | list[int],
    "Pixel offsets at which gray-level co-occurrences are measured.",
]


def _normalize_gray_levels(gray_levels: int) -> int:
    return max(2, min(256, int(gray_levels)))


def _texture_scales(scale: TextureScale) -> tuple[int, ...]:
    if isinstance(scale, (tuple, list)):
        return tuple((int(value) for value in scale))
    return (int(scale),)


@dataclass(frozen=True)
class CellProfilerTexturePixelDataRequest:
    """Quantize image data the same way CellProfiler MeasureTexture does."""

    image: np.ndarray
    gray_levels: int

    def pixel_data(self) -> np.ndarray:
        from skimage.exposure import rescale_intensity
        from skimage.util import img_as_ubyte

        pixel_data = (
            self.image.copy()
            if self.image.dtype == np.uint8
            else img_as_ubyte(self.image)
        )
        if self.gray_levels != 256:
            pixel_data = rescale_intensity(
                pixel_data, in_range=(0, 255), out_range=(0, self.gray_levels - 1)
            ).astype(np.uint8)
        return pixel_data

    @classmethod
    def quantize(cls, image: np.ndarray, *, gray_levels: int) -> np.ndarray:
        """Quantize an image plane to the configured Haralick gray-level count."""
        return cls(image=image, gray_levels=gray_levels).pixel_data()


def _zero_feature_matrix() -> np.ndarray:
    return np.zeros((N_DIRECTIONS_2D, len(F_HARALICK)), dtype=float)


def _clean_feature_vector(features: np.ndarray) -> np.ndarray:
    clean = np.asarray(features, dtype=float).copy()
    clean[~np.isfinite(clean)] = 0
    return clean


@dataclass(frozen=True)
class HaralickFeatureMatrixRequest:
    """Request for CP-compatible Haralick rows using an explicit backend."""

    pixel_data: np.ndarray
    scale: int
    ignore_zeros: bool
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION

    @classmethod
    def compute(
        cls,
        pixel_data: np.ndarray,
        *,
        scale: int,
        ignore_zeros: bool,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    ) -> np.ndarray:
        """Compute one Haralick feature matrix from quantized pixel data."""
        return cls(
            pixel_data=pixel_data,
            scale=scale,
            ignore_zeros=ignore_zeros,
            backend_provider=backend_provider,
        ).feature_matrix()

    def feature_matrix(self) -> np.ndarray:
        pixel_data = np.asarray(self.pixel_data)
        if not _haralick_has_valid_domain(
            pixel_data, scale=self.scale, ignore_zeros=self.ignore_zeros
        ):
            return _zero_feature_matrix()
        backend = HaralickTextureBackendStrategy.for_memory_type(
            backend_provider=self.backend_provider
        )
        return np.asarray(
            backend.haralick_features(
                pixel_data, scale=self.scale, ignore_zeros=self.ignore_zeros
            ),
            dtype=float,
        )


def _haralick_has_valid_domain(
    pixel_data: np.ndarray, *, scale: int, ignore_zeros: bool
) -> bool:
    if pixel_data.ndim != 2:
        raise ValueError(
            "MeasureTexture expects a 2D image plane. Stack dispatch must be handled by the OpenHCS processing contract."
        )
    if scale < 1:
        raise ValueError(f"MeasureTexture scale must be positive, got {scale}.")
    if pixel_data.shape[0] <= scale or pixel_data.shape[1] <= scale:
        return False
    if not ignore_zeros:
        return True
    nonzero = pixel_data != 0
    return _has_nonzero_haralick_pairs(nonzero, scale)


def _has_nonzero_haralick_pairs(nonzero: np.ndarray, scale: int) -> bool:
    return (
        np.any(nonzero[:, :-scale] & nonzero[:, scale:])
        and np.any(nonzero[:-scale, :-scale] & nonzero[scale:, scale:])
        and np.any(nonzero[:-scale, :] & nonzero[scale:, :])
        and np.any(nonzero[:-scale, scale:] & nonzero[scale:, :-scale])
    )


@dataclass(frozen=True)
class TextureMeasurementAxis:
    """Scale, direction, and gray-level coordinates for one Haralick row."""

    slice_index: int
    scale: int
    direction: int
    gray_levels: int

    @classmethod
    def for_slice(
        cls,
        *,
        slice_index: int = 0,
        scale: int,
        direction: int,
        gray_levels: int,
    ) -> TextureMeasurementAxis:
        """Build one Haralick row axis coordinate."""
        return cls(
            slice_index=slice_index,
            scale=scale,
            direction=direction,
            gray_levels=gray_levels,
        )

    def object_key(self, object_label: int) -> tuple[int, int, int, int, int]:
        return (
            object_label,
            self.slice_index,
            self.scale,
            self.direction,
            self.gray_levels,
        )


@dataclass(frozen=True)
class HaralickFeatureVector:
    """Cleaned Haralick feature row in declared feature-member order."""

    values: np.ndarray

    @classmethod
    def from_matrix(
        cls, feature_matrix: np.ndarray, direction: int
    ) -> HaralickFeatureVector:
        if direction >= feature_matrix.shape[0]:
            return cls.zeros()
        return cls(_clean_feature_vector(feature_matrix[direction, :]))

    @classmethod
    def zeros(cls) -> HaralickFeatureVector:
        return cls(np.zeros((len(F_HARALICK),), dtype=float))


def _texture_measurement_fields(*, object_scope: bool) -> tuple[FieldSpec, ...]:
    """Return the exact producer schema from nominal axis and feature declarations."""
    axis_fields = FieldSpec.from_dataclass_type(TextureMeasurementAxis)
    return (
        axis_fields[0],
        *(
            (FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),)
            if object_scope
            else ()
        ),
        *axis_fields[1:],
        *(
            FieldSpec(feature.measurement_row_field_name, float)
            for feature in MeasureTextureModule.MeasurementFeature
        ),
    )


def _texture_measurement_rows(
    axes: Sequence[TextureMeasurementAxis],
    feature_vectors: Sequence[HaralickFeatureVector],
    *,
    object_labels: Sequence[int] | None = None,
) -> MeasurementProjectedColumnarRows:
    """Build exact columnar texture rows without an inferred row schema."""
    if len(axes) != len(feature_vectors):
        raise ValueError("Texture measurement axes and feature vectors must align.")
    if object_labels is not None and len(object_labels) != len(axes):
        raise ValueError("Texture object labels and measurement axes must align.")

    object_scope = object_labels is not None
    axis_fields = FieldSpec.from_dataclass_type(TextureMeasurementAxis)
    feature_fields = tuple(
        FieldSpec(feature.measurement_row_field_name, float)
        for feature in MeasureTextureModule.MeasurementFeature
    )
    columns: dict[str, Sequence[object]] = {
        axis_fields[0].name: tuple(getattr(axis, axis_fields[0].name) for axis in axes)
    }
    if object_labels is not None:
        columns[MeasurementRowAxisField.OBJECT_LABEL.value] = tuple(
            int(object_label) for object_label in object_labels
        )
    columns.update(
        {
            field_spec.name: tuple(getattr(axis, field_spec.name) for axis in axes)
            for field_spec in axis_fields[1:]
        }
    )
    columns.update(
        {
            field_spec.name: tuple(
                float(feature_vector.values[feature_index])
                for feature_vector in feature_vectors
            )
            for feature_index, field_spec in enumerate(feature_fields)
        }
    )
    return MeasurementProjectedColumnarRows(
        MappingProxyType(columns),
        fields=_texture_measurement_fields(object_scope=object_scope),
        object_row_identity=(
            MeasurementObjectRowIdentity.ROW_SEQUENCE if object_scope else None
        ),
    )


@numpy(contract=Pure2DContract)
def measure_texture(
    image: np.ndarray,
    scale: TextureScale = 3,
    gray_levels: int = 256,
    haralick_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, MeasurementProjectedColumnarRows]:
    """Measure Haralick texture features on a grayscale image."""
    gray_levels = _normalize_gray_levels(gray_levels)
    pixel_data = CellProfilerTexturePixelDataRequest.quantize(
        image, gray_levels=gray_levels
    )
    return (
        image,
        _image_texture_measurements(
            pixel_data,
            scale=scale,
            gray_levels=gray_levels,
            haralick_backend_provider=haralick_backend_provider,
        ),
    )


def _image_texture_measurements(
    pixel_data: np.ndarray,
    *,
    scale: TextureScale,
    gray_levels: int,
    haralick_backend_provider: BackendProviderInput,
) -> MeasurementProjectedColumnarRows:
    """Return image-scoped texture rows from already-quantized pixels."""
    axes: list[TextureMeasurementAxis] = []
    feature_vectors: list[HaralickFeatureVector] = []
    for texture_scale in _texture_scales(scale):
        feature_matrix = HaralickFeatureMatrixRequest.compute(
            pixel_data,
            scale=texture_scale,
            ignore_zeros=False,
            backend_provider=haralick_backend_provider,
        )
        for direction in range(N_DIRECTIONS_2D):
            axes.append(
                TextureMeasurementAxis.for_slice(
                    slice_index=0,
                    scale=texture_scale,
                    direction=direction,
                    gray_levels=gray_levels,
                )
            )
            feature_vectors.append(
                HaralickFeatureVector.from_matrix(feature_matrix, direction)
            )
    return _texture_measurement_rows(axes, feature_vectors)


@numpy(contract=Pure2DContract)
@special_inputs("labels")
def measure_texture_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    measurement_scope: CellProfilerMeasurementTargetScope = (
        CellProfilerMeasurementTargetScope.OBJECT
    ),
    scale: TextureScale = 3,
    gray_levels: int = 256,
    texture_crop_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    haralick_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int = 0,
) -> tuple[np.ndarray, ColumnarRows]:
    """Measure Haralick texture for the image, labeled objects, or both.

    Args:
        labels: Objects within which texture features are measured.
        slice_index: Zero-based image-plane index recorded with object measurements.
    """
    target_scope = coerce_cellprofiler_measurement_target_scope(
        measurement_scope,
        CellProfilerMeasurementTargetScope.OBJECT,
    ).measurement_scope_selection
    image_array = np.asarray(image)
    if not isinstance(labels, ObjectLabelValue):
        raise TypeError(
            "MeasureTexture objects requires a runtime-projected ObjectLabelValue."
        )
    label_array = object_label_dense_array(labels, dtype=np.int32)
    if image_array.ndim != 2 or label_array.ndim != 2:
        raise ValueError(
            "MeasureTexture objects requires runtime-projected 2-D image and label planes."
        )
    gray_levels = _normalize_gray_levels(gray_levels)
    pixel_data = CellProfilerTexturePixelDataRequest.quantize(
        image, gray_levels=gray_levels
    )
    image_measurements = (
        _image_texture_measurements(
            pixel_data,
            scale=scale,
            gray_levels=gray_levels,
            haralick_backend_provider=haralick_backend_provider,
        )
        if target_scope.includes(MeasurementScope.SAMPLE)
        else None
    )
    if not target_scope.includes(MeasurementScope.OBJECT):
        if image_measurements is None:
            raise ValueError("MeasureTexture requires at least one measurement scope.")
        return (image, image_measurements)
    crop_backend = ObjectTextureCropBackendStrategy.for_callable(
        measure_texture_objects, backend_provider=texture_crop_backend_provider
    )
    axes: list[TextureMeasurementAxis] = []
    feature_vectors: list[HaralickFeatureVector] = []
    measured_object_labels: list[int] = []
    object_labels, intensity_crops = crop_backend.object_intensity_crops(
        pixel_data, label_array
    )
    for object_label, intensity_crop in zip(
        object_labels,
        intensity_crops,
        strict=True,
    ):
        for texture_scale in _texture_scales(scale):
            feature_matrix = HaralickFeatureMatrixRequest.compute(
                intensity_crop,
                scale=texture_scale,
                ignore_zeros=True,
                backend_provider=haralick_backend_provider,
            )
            for direction in range(N_DIRECTIONS_2D):
                axes.append(
                    TextureMeasurementAxis.for_slice(
                        slice_index=slice_index,
                        scale=texture_scale,
                        direction=direction,
                        gray_levels=gray_levels,
                    )
                )
                feature_vectors.append(
                    HaralickFeatureVector.from_matrix(feature_matrix, direction)
                )
                measured_object_labels.append(int(object_label))
    object_measurements = _texture_measurement_rows(
        axes,
        feature_vectors,
        object_labels=measured_object_labels,
    )
    if image_measurements is None:
        return (image, object_measurements)
    return (
        image,
        ConcatenatedColumnarRows((image_measurements, object_measurements)),
    )


def _prepare_measure_texture() -> None:
    image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape((32, 32))
    measure_texture.__wrapped__(image)


def _prepare_measure_texture_objects() -> None:
    image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape((32, 32))
    labels = np.zeros((32, 32), dtype=np.int32)
    labels[8:24, 8:24] = 1
    measure_texture_objects.__wrapped__(
        image,
        ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels),
            domain=ObjectLabelDomain(declared_object_ids=(1,)),
        ),
    )


measure_texture.__arraypipe_prepare__ = _prepare_measure_texture
measure_texture_objects.__arraypipe_prepare__ = _prepare_measure_texture_objects


__all__ = public_names_from_objects(
    CellProfilerTexturePixelDataRequest,
    HaralickFeatureMatrixRequest,
    measure_texture,
    measure_texture_objects,
    extra_names=('F_HARALICK', 'N_DIRECTIONS_2D'),
)

"""Granularity numerics for CellProfiler-compatible texture measurement."""

from __future__ import annotations
from openhcs.core.callable.callable_request_decorators import processing_prepare
from openhcs.core.callable.runtime_batch_executors import measurement_image_batch_executor
from openhcs.core.object_labels.object_label_storage import object_label_dense_array


from collections.abc import Callable
import logging
from typing import ClassVar

from openhcs.core.util.numba_runtime import NUMBA_FLOAT_DTYPES
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedWideMeasurementRowsModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.processing.backends.cellprofiler.measurements.granularity_descriptors import (
    GranularityBatchInvocation,
    GranularityBatchSettings,
    GranularityImageSeriesRequest,
    GranularitySpectrumDescriptorDeclaration,
    ImageGranularityMeasurementRows,
    ObjectGranularityMeasurementRows,
    object_granularity_values,
)
from openhcs.processing.backends.cellprofiler.measurements.granularity_reconstruction import GranularityReconstructionBackendStrategy
import numpy as np

from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import special_inputs
from openhcs.core.callable.runtime_batch_contracts import RuntimeBatchInvocationRequest
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.measurements.runtime_measurements import RuntimeMeasurementFeature
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    CellProfilerObjectMeasurementRowPolicy,
    DenseColumnarObjectMeasurementRowsMixin,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    SettingsBinder,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)


class MeasureGranularityObjectMeasurementRowPolicy(
    DenseColumnarObjectMeasurementRowsMixin, CellProfilerObjectMeasurementRowPolicy
):
    """Granularity rows are emitted over the complete dense object domain."""


class MeasureGranularityModule(
    MeasureGranularityObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    SourceQualifiedWideMeasurementRowsModule,
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
):
    module_name = "MeasureGranularity"
    function_name = "measure_granularity"
    function_variants = ("measure_granularity_objects",)
    measurement_category_prefixes = (("granularity",),)

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Indexed granularity spectrum family emitted by MeasureGranularity."""

        SPECTRUM = (
            GranularitySpectrumDescriptorDeclaration.feature_category,
            (),
            (),
            (GranularitySpectrumDescriptorDeclaration,),
            "gs",
        )

    subsample_size_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Subsampling factor for granularity measurements"
    )
    background_subsample_size_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Subsampling factor for background reduction"
    )
    element_radius_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Radius of structuring element"
    )
    spectrum_length_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Range of the granular spectrum"
    )
    ignored_settings = ("Measure within objects?", "image_count", "object_count")
    scalar_setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding(
            subsample_size_setting,
            "subsample_size",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            background_subsample_size_setting,
            "background_subsample_size",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            element_radius_setting,
            "element_radius",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            spectrum_length_setting,
            "spectrum_length",
            parse_cellprofiler_int,
        ),
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        scalar_setting_bindings
    )

    @classmethod
    def source_qualified_feature_name(
        cls,
        field_name: str,
        source_image_name: str,
    ) -> str:
        """Project one raw spectrum field to its exact native producer identity."""
        descriptor = (
            GranularitySpectrumDescriptorDeclaration.from_measurement_row_field_name(
                field_name
            )
        )
        if descriptor is None:
            raise ValueError(
                f"{cls.__name__} has no declared granularity spectrum identity "
                f"for raw field {field_name!r}."
            )
        return GranularitySpectrumDescriptorDeclaration.source_qualified_feature_name(
            descriptor,
            source_image_name=source_image_name,
        )

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        bound = cls._bind_declared_settings(module, binder=binder)
        for binding in cls.scalar_setting_bindings:
            values = setting_values(module, binding.setting_name)
            if not values:
                continue
            parsed_values = tuple(
                (
                    (
                        binding.for_binding_bind_settings(value, binder)
                    )
                    for value in values
                )
            )
            first_value = parsed_values[0]
            if any((value != first_value for value in parsed_values[1:])):
                raise ValueError(
                    f"Module {module.name}({module.module_num}) has per-row "
                    f"{setting_names(binding.setting_name)[0]!r} values "
                    f"{parsed_values!r}; OpenHCS currently binds one granularity "
                    "setting set per module."
                )
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=BoundModuleSettings(dict(bound.kwargs), dict(bound.unmapped_kwargs)),
        )


logger = logging.getLogger(__name__)


@numpy(contract=Pure2DContract)
def measure_granularity(
    image: np.ndarray,
    subsample_size: float = 0.25,
    background_subsample_size: float = 0.25,
    element_radius: int = 10,
    spectrum_length: int = 16,
) -> tuple[np.ndarray, ImageGranularityMeasurementRows]:
    """Measure granularity spectrum of an image."""
    series = GranularityImageSeriesRequest(
        image=image,
        subsample_size=subsample_size,
        background_subsample_size=background_subsample_size,
        element_radius=element_radius,
        spectrum_length=spectrum_length,
        profile_function="measure_granularity",
    ).series()
    pixels = series.pixels
    startmean = max(np.mean(pixels), np.finfo(float).eps)
    currentmean = startmean
    gs_values = []
    for index, reconstruction in enumerate(series.reconstructions):
        prevmean = currentmean
        currentmean = np.mean(reconstruction)
        gs = (prevmean - currentmean) * 100 / startmean
        gs_values.append(gs)
    return (
        image,
        ImageGranularityMeasurementRows(gs_values=np.asarray(gs_values).reshape(1, -1)),
    )


@numpy(contract=Pure2DContract)
@special_inputs("labels")
def measure_granularity_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    subsample_size: float = 0.25,
    background_subsample_size: float = 0.25,
    element_radius: int = 10,
    spectrum_length: int = 16,
) -> tuple[np.ndarray, ObjectGranularityMeasurementRows]:
    """Measure granularity spectrum within labeled objects.

    Args:
        labels: Object-label plane defining the regions for which separate
            granularity spectra are measured.
    """
    labels = object_label_dense_array(labels, dtype=np.int32)
    object_range = np.unique(labels[labels > 0]).astype(np.int32, copy=False)
    if object_range.size == 0:
        return (
            image,
            ObjectGranularityMeasurementRows(
                object_ids=np.empty(0, dtype=np.int32),
                gs_values=np.empty((0, spectrum_length), dtype=np.float64),
            ),
        )
    series = GranularityImageSeriesRequest(
        image=image,
        subsample_size=subsample_size,
        background_subsample_size=background_subsample_size,
        element_radius=element_radius,
        spectrum_length=spectrum_length,
        profile_function="measure_granularity_objects",
    ).series()
    gs_per_object = object_granularity_values(
        image,
        labels,
        object_range,
        series,
        subsample_size=subsample_size,
        spectrum_length=spectrum_length,
    )
    return (
        image,
        ObjectGranularityMeasurementRows(
            object_ids=object_range, gs_values=gs_per_object
        ),
    )


def measure_granularity_objects_batch(
    func: Callable[..., object],
    requests: tuple[RuntimeBatchInvocationRequest, ...],
    execute_request: Callable[
        [Callable[..., object], RuntimeBatchInvocationRequest], object
    ],
) -> list[object]:
    """Share each image reconstruction series across object-label invocations."""
    if len(requests) <= 1:
        return [execute_request(func, request) for request in requests]

    invocations = tuple(
        GranularityBatchInvocation.from_request(index, request)
        for index, request in enumerate(requests)
    )
    if any(invocation is None for invocation in invocations):
        return [execute_request(func, request) for request in requests]
    concrete_invocations = tuple(
        invocation for invocation in invocations if invocation is not None
    )
    invocations_by_series: dict[
        tuple[str, tuple[int, ...], bytes, GranularityBatchSettings],
        list[GranularityBatchInvocation],
    ] = {}
    for invocation in concrete_invocations:
        key = invocation.series_key()
        if key not in invocations_by_series:
            invocations_by_series[key] = []
        invocations_by_series[key].append(invocation)

    def execute_group(
        group: list[GranularityBatchInvocation],
    ) -> list[tuple[int, object]]:
        first = group[0]
        series = GranularityImageSeriesRequest(
            image=first.image,
            subsample_size=first.settings.subsample_size,
            background_subsample_size=first.settings.background_subsample_size,
            element_radius=first.settings.element_radius,
            spectrum_length=first.settings.spectrum_length,
            profile_function="measure_granularity_objects",
        ).series()
        return [(invocation.index, invocation.output(series)) for invocation in group]

    grouped_outputs: list[tuple[int, object]] = []
    groups = tuple(invocations_by_series.values())
    for group in groups:
        grouped_outputs.extend(execute_group(group))
    ordered_outputs = {index: output for index, output in grouped_outputs}
    return [ordered_outputs[index] for index in range(len(requests))]


measurement_image_batch_executor(measure_granularity_objects_batch)(
    measure_granularity_objects
)


@processing_prepare(measure_granularity, measure_granularity_objects)
def _prepare_granularity_backend() -> None:
    """Compile Numba kernels used by the granularity backend before execution."""
    GranularityReconstructionBackendStrategy.prepare_registered_family()
    for dtype in NUMBA_FLOAT_DTYPES:
        image = np.linspace(0.0, 1.0, 64 * 64, dtype=dtype).reshape((64, 64))
        labels = np.zeros((64, 64), dtype=np.int32)
        labels[8:24, 8:24] = 1
        labels[32:56, 32:56] = 2
        measure_granularity.__wrapped__(
            image,
            subsample_size=1.0,
            background_subsample_size=0.25,
            element_radius=10,
            spectrum_length=5,
        )
        measure_granularity_objects.__wrapped__(
            image,
            labels,
            subsample_size=1.0,
            background_subsample_size=0.25,
            element_radius=10,
            spectrum_length=5,
        )
        # A subsampled spectrum takes object means from resampled values.
        measure_granularity_objects.__wrapped__(
            image,
            labels,
            subsample_size=0.25,
            background_subsample_size=0.25,
            element_radius=10,
            spectrum_length=5,
        )

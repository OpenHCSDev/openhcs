"""Watershed backend strategies for CellProfiler-compatible processing."""

from __future__ import annotations
from dataclasses import dataclass
from typing import Callable, ClassVar
from metaclass_registry import AutoRegisterMeta
from python_introspect import set_signature_analysis_target
from openhcs.core.callable.callable_decorators import (
    attach_processing_prepare,
    callable_request,
)
from openhcs.core.payload.aligned_image_payload import FullStackExecution
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.artifacts.relations import SourceStackLineageSourceRelation
from metaclass_registry.strategies import (
    EnumKeyedStrategyMixin,
)
from openhcs.core.config.pipeline_config import StepSourceBindingsConfig
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_structuring_element_settings import (
    StructuringElementSetting,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_names,
    setting_values,
    split_symbol_names,
)

from openhcs.core.callable.function_patterns import FunctionInvocationKey
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.watershed_distance_markers import CellProfiler4DistanceMarkerBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.watershed_legacy_backend import LegacyWatershedBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.watershed_strategies import (
    WatershedDeclumpStrategy,
    WatershedMethodStrategy,
    WatershedSeedStrategy,
    WatershedSegmentationSurface,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedComputationImages,
    WatershedDeclumpMethod,
    WatershedInputs,
    WatershedInputTopology,
    WatershedMethod,
    WatershedParameters,
    WatershedSeedMethod,
    WatershedStats,
    parse_watershed_border_exclusion,
    watershed_image_array,
    watershed_regionprops_stats,
    watershed_xy_downsample_factors,
)
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule


class WatershedModule(
    ValidatedHighConfidenceModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactOutputModule,
):
    module_name = "Watershed"
    function_name = "watershed_library"
    function_variants = ("watershed_cellprofiler4",)
    respects_masks = True
    watershed_method_setting = SettingNameFamily(
        "Generate from",
        aliases=("Select watershed method",),
    )
    advanced_setting = "Use advanced settings?"
    declump_method_setting = "Declump method"
    seed_method_setting = "Select seed generation method"
    connectivity_setting = "Connectivity"
    compactness_setting = "Compactness"
    footprint_setting = "Footprint"
    downsample_setting = "Downsample"
    watershed_line_setting = SettingNameFamily(
        "Separate watershed labels",
        aliases=("Watershed line",),
    )
    gaussian_sigma_setting = SettingNameFamily(
        "Segmentation distance transform smoothing factor",
        aliases=("Gaussian sigma",),
    )
    minimum_distance_setting = SettingNameFamily(
        "Minimum distance between seeds",
        aliases=("Minimum distance",),
    )
    minimum_intensity_setting = "Minimum absolute internal distance"
    exclude_border_setting = SettingNameFamily(
        "Pixels from border to exclude",
        aliases=("Exclude objects touching the border?",),
    )
    maximum_seeds_setting = "Maximum number of seeds"
    markers_setting = "Markers"
    mask_setting = "Mask"
    segmentation_image_setting = SettingNameFamily(
        "Select the input image",
        aliases=("InputImage",),
    )
    intensity_image_setting = SettingNameFamily(
        "Reference Image", aliases=("Intensity image",)
    )
    output_object_setting = SettingNameFamily(
        "Name the output object",
        aliases=("OutputObjects",),
    )
    segmentation_image_binding = SettingToKeywordBinding.input(
        segmentation_image_setting, ImageArtifactType
    )
    intensity_image_binding = SettingToKeywordBinding.input(
        intensity_image_setting,
        ImageArtifactType,
        runtime_parameter_name="topology_inputs",
    )
    output_object_binding = SettingToKeywordBinding.output(
        output_object_setting, ObjectLabelsArtifactType
    )
    cellprofiler4_max_revision = 3
    ignored_settings = ("Display watershed seeds?",)
    watershed_method_binding = SettingToKeywordBinding(
        watershed_method_setting,
        "watershed_method",
        normalize_cellprofiler_setting_name,
    )
    markers_binding = SettingToKeywordBinding.input(
        markers_setting, ImageArtifactType, runtime_parameter_name="topology_inputs"
    )
    mask_binding = SettingToKeywordBinding.input(
        mask_setting, ImageArtifactType, runtime_parameter_name="topology_inputs"
    )
    declump_method_binding = SettingToKeywordBinding(
        declump_method_setting,
        "declump_method",
        normalize_cellprofiler_setting_name,
    )
    setting_bindings = (
        output_object_binding,
        segmentation_image_binding,
        markers_binding,
        intensity_image_binding,
        mask_binding,
        watershed_method_binding,
        SettingToKeywordBinding(
            advanced_setting,
            "use_advanced_settings",
            parse_cellprofiler_bool,
        ),
        declump_method_binding,
        SettingToKeywordBinding(
            seed_method_setting,
            "seed_method",
            normalize_cellprofiler_setting_name,
        ),
        SettingToKeywordBinding(
            connectivity_setting,
            "connectivity",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            compactness_setting,
            "compactness",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            footprint_setting,
            "footprint",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            downsample_setting,
            "downsample",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            watershed_line_setting,
            "watershed_line",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            gaussian_sigma_setting,
            "gaussian_sigma",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            minimum_distance_setting,
            "min_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            minimum_intensity_setting,
            "min_intensity",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            exclude_border_setting,
            "exclude_border",
            parse_watershed_border_exclusion,
        ),
        SettingToKeywordBinding(
            maximum_seeds_setting,
            "max_seeds",
            parse_cellprofiler_int,
        ),
    )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return only image roles active for this Watershed configuration."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        topology = WatershedInputTopology.from_values(
            coerce_cellprofiler_enum(
                WatershedMethod,
                cls._setting_row_value(module, cls.watershed_method_setting)
                or WatershedMethod.DISTANCE.value,
            ),
            coerce_cellprofiler_enum(
                WatershedDeclumpMethod,
                cls._setting_row_value(module, cls.declump_method_setting)
                or WatershedDeclumpMethod.SHAPE.value,
            ),
        )
        return tuple(
            binding
            for binding in bindings
            if topology.includes_artifact_binding(
                binding,
                markers_binding=cls.markers_binding,
                intensity_image_binding=cls.intensity_image_binding,
            )
            if cls._setting_row_symbol_names(module, cls.mask_setting)
            or binding is not cls.mask_binding
        )

    @classmethod
    def _setting_row_value(
        cls,
        module: ModuleBlock,
        setting_name: str | SettingNameFamily,
    ) -> str | None:
        values = setting_values(module, setting_name)
        if len(values) > 1:
            raise ValueError(
                f"Watershed declares multiple rows for "
                f"{setting_names(setting_name)[0]!r}: {values!r}."
            )
        return values[0] if values else None

    @classmethod
    def _setting_row_symbol_names(
        cls,
        module: ModuleBlock,
        setting_name: str | SettingNameFamily,
    ) -> tuple[str, ...]:
        value = cls._setting_row_value(module, setting_name)
        if value is None:
            return ()
        return split_symbol_names(str(value))

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        relations = cls._output_object_relations(
            module,
            artifact_inputs=artifact_inputs,
        )
        if not relations:
            return outputs
        return tuple(
            (
                output.artifact_type.attach_output_relations(output, relations)
            )
            for output in outputs
        )

    @classmethod
    def _output_object_relations(
        cls,
        module: ModuleBlock,
        *,
        artifact_inputs: ArtifactSpecCollection,
    ):
        source_name = required_setting_value(module, cls.segmentation_image_setting)
        source = artifact_inputs.require_by_name_and_artifact_type(
            source_name,
            ImageArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del cls, contract, source_bindings
        module_revision = module.variable_revision_number
        if (
            module_revision is not None
            and module_revision <= WatershedModule.cellprofiler4_max_revision
        ):
            return watershed_cellprofiler4
        return watershed_library

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        structuring_element_setting = "Structuring element for seed dilation"
        structuring_element_value = (
            optional_setting_value(module, structuring_element_setting) or "Disk,1"
        )
        kwargs.update(
            StructuringElementSetting.from_cellprofiler_value(
                structuring_element_value
            ).bound_kwargs(
                shape_keyword="structuring_element",
                size_keyword="structuring_element_size",
            )
        )
        unmapped_kwargs.pop(
            normalize_cellprofiler_setting_name(structuring_element_setting), None
        )
        return BoundModuleSettings(kwargs, unmapped_kwargs, bound.setting_coverage)


import logging
import time
from abc import ABC, abstractmethod
import numpy as np
from arraybridge.types import MemoryType
from openhcs.core.callable.callable_decorators import runtime_image_execution_mode
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import special_inputs
from openhcs.core.payload.runtime_profile import RuntimeProfileLogger
from openhcs.core.object_labels.runtime_object_label_domains import (
    DenseObjectLabelConsecutiveRelabelingStrategy,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.object_labels.runtime_object_label_building import (
    SourceImageObjectLabelBuildRequest,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
)
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
WATERSHED_STRATEGY_REGISTRY_KEY = "strategy_label"
logger = logging.getLogger(__name__)


def watershed_resize_labels(
    labels: np.ndarray,
    output_shape: tuple[int, ...],
) -> np.ndarray:
    """Resize labels exactly while avoiding redundant integer conversions."""
    from skimage.transform import resize

    resized = resize(
        labels,
        output_shape,
        mode="edge",
        order=0,
        preserve_range=True,
    )
    if not np.issubdtype(resized.dtype, np.integer):
        np.rint(resized, out=resized)
    return resized.astype(np.uint16, copy=False)


def watershed_profile_enabled() -> bool:
    return RuntimeProfileLogger.enabled()


def log_watershed_profile(label: str, seconds: float, **fields: object) -> None:
    RuntimeProfileLogger.log(logger, label, seconds, **fields)


@dataclass(frozen=True)
class WatershedProfiler:
    """Bound profiler for CellProfiler watershed execution phases."""

    def record(self, label: str, started_at: float, **fields: object) -> None:
        log_watershed_profile(label, time.perf_counter() - started_at, **fields)

    def record_factor(
        self, label: str, started_at: float, factor: int, **fields: object
    ) -> None:
        self.record(label, started_at, factor=factor, **fields)

    def record_method(
        self, label: str, started_at: float, method: WatershedMethod, **fields: object
    ) -> None:
        self.record(label, started_at, method=method.value, **fields)


@dataclass(frozen=True, slots=True)
class WatershedFactorProfiler:
    """Profiler projection for a watershed phase family sharing one factor."""

    profiler: WatershedProfiler
    factor: int
    ndim: int

    def record(self, label: str, started_at: float, **fields: object) -> None:
        self.profiler.record(label, started_at, factor=self.factor, **fields)

    def record_downsample(self, label: str, started_at: float) -> None:
        self.record(label, started_at, ndim=self.ndim)


@dataclass(frozen=True, slots=True)
class WatershedInvocationRequest:
    """Single typed owner for the public Watershed behavior surface."""

    image: np.ndarray
    watershed_method: WatershedMethod = WatershedMethod.DISTANCE
    declump_method: WatershedDeclumpMethod = WatershedDeclumpMethod.SHAPE
    seed_method: WatershedSeedMethod = WatershedSeedMethod.LOCAL
    use_advanced_settings: bool = True
    max_seeds: int = -1
    downsample: int = 1
    min_distance: int = 1
    min_intensity: float = 0.0
    footprint: int = 8
    connectivity: int = 1
    compactness: float = 0.0
    exclude_border: bool = False
    watershed_line: bool = False
    gaussian_sigma: float = 0.0
    structuring_element: StructuringElementInput = StructuringElement.DISK
    structuring_element_size: StructuringElementSize = 1

    @property
    def topology(self) -> WatershedInputTopology:
        """Return the input topology selected by public behavior settings."""

        return WatershedInputTopology.from_values(
            self.watershed_method,
            self.declump_method,
        )

    def execute(
        self,
        runtime: type[WatershedRuntimeStrategy],
        special_inputs: tuple[object, ...] = (),
    ) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
        """Apply this request through its declaration-owned runtime family."""

        resolved_inputs = self.topology.special_inputs(special_inputs)
        image_array = watershed_image_array(self.image, parameter_name="image")
        if not np.array_equal(image_array, image_array.astype(bool)):
            raise ValueError("Watershed expects a thresholded image as input.")
        watershed_inputs = resolved_inputs.watershed_inputs(image_array)
        parameters = WatershedParameters.from_settings(
            image_ndim=image_array.ndim,
            watershed_method=self.watershed_method,
            declump_method=self.declump_method,
            seed_method=self.seed_method,
            use_advanced_settings=self.use_advanced_settings,
            max_seeds=self.max_seeds,
            downsample=self.downsample,
            min_distance=self.min_distance,
            min_intensity=self.min_intensity,
            footprint=self.footprint,
            connectivity=self.connectivity,
            compactness=self.compactness,
            exclude_border=self.exclude_border,
            watershed_line=self.watershed_line,
            gaussian_sigma=self.gaussian_sigma,
            structuring_element=self.structuring_element,
            structuring_element_size=self.structuring_element_size,
        )
        labels = runtime().labels(
            watershed_inputs,
            parameters,
        )
        object_count, mean_area = watershed_regionprops_stats(labels)
        stats = WatershedStats(
            slice_index=0,
            object_count=object_count,
            mean_area=mean_area,
        )
        return (
            self.image,
            DataclassMeasurementColumnarRows((stats,), row_type=WatershedStats),
            SourceImageObjectLabelBuildRequest(
                image=self.image,
                labels=labels.astype(np.int32, copy=False),
                declared_object_count=object_count,
                declared_object_ids=tuple(range(1, object_count + 1)),
            ).payload(),
        )


class WatershedRuntimeStrategy(ABC, metaclass=AutoRegisterMeta):
    """One CellProfiler Watershed implementation family, selected by module revision.

    Each family is a subclass; ``strategy_label`` is its registry key.
    """

    __registry_key__ = WATERSHED_STRATEGY_REGISTRY_KEY
    __skip_if_no_key__ = True
    strategy_label: ClassVar[str | None] = None

    @abstractmethod
    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        """Return object labels using one CellProfiler runtime family."""

    def segmentation_surface(
        self, inputs: WatershedInputs, parameters: WatershedParameters
    ) -> WatershedSegmentationSurface:
        """Build the CellProfiler watershed priority image and marker labels."""
        from scipy.ndimage import distance_transform_edt
        from skimage.filters import gaussian

        needs_distance = (
            parameters.declump_method.uses_shape
            or parameters.method is WatershedMethod.DISTANCE
        )
        distance = (
            distance_transform_edt(
                gaussian(inputs.image, sigma=parameters.gaussian_sigma)
            )
            if needs_distance
            else None
        )
        computation = WatershedComputationImages(
            input_image=inputs.image,
            mask=inputs.mask,
            markers=inputs.markers,
            distance=distance,
        )
        method_strategy = WatershedMethodStrategy.for_enum_member(parameters.method)
        seed_image = method_strategy.seed_image(inputs, computation)
        markers = method_strategy.markers(
            inputs,
            computation,
            WatershedSeedStrategy.for_enum_member(parameters.seed_method),
            parameters,
        )
        return WatershedSegmentationSurface(
            watershed_input_image=WatershedDeclumpStrategy.for_enum_member(
                parameters.declump_method
            ).priority_image(inputs, computation),
            seed_image=seed_image,
            distance_image=distance,
            markers=markers,
        )


class CellProfiler4InitialWatershedStrategy(
    EnumKeyedStrategyMixin[WatershedMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build the CP4 module's initial watershed labels before advanced refinement."""


    @abstractmethod
    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return the initial labels and the image-domain mask source."""


class CellProfiler4DistanceInitialWatershedStrategy(
    CellProfiler4InitialWatershedStrategy
):
    strategy_key = WatershedMethod.DISTANCE

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> tuple[np.ndarray, np.ndarray]:
        image = inputs.image
        import mahotas
        import scipy.ndimage
        import skimage.filters
        import skimage.transform

        profiler = WatershedProfiler()
        factor_profiler = WatershedFactorProfiler(
            profiler=profiler, factor=parameters.downsample, ndim=image.ndim
        )
        total_started_at = time.perf_counter()
        input_shape = image.shape
        factor = parameters.downsample
        x_data = image
        if factor > 1:
            phase_started_at = time.perf_counter()
            factors = watershed_xy_downsample_factors(image.ndim, factor)
            x_data = skimage.transform.downscale_local_mean(x_data, factors)
            factor_profiler.record_downsample(
                "watershed_cp4_distance_downsample", phase_started_at
            )
        phase_started_at = time.perf_counter()
        threshold = skimage.filters.threshold_otsu(x_data)
        x_data = x_data > threshold
        factor_profiler.record("watershed_cp4_distance_threshold", phase_started_at)
        phase_started_at = time.perf_counter()
        distance = scipy.ndimage.distance_transform_edt(x_data)
        factor_profiler.record("watershed_cp4_distance_edt", phase_started_at)
        phase_started_at = time.perf_counter()
        distance = mahotas.stretch(distance)
        surface = distance.max() - distance
        factor_profiler.record("watershed_cp4_distance_surface", phase_started_at)
        phase_started_at = time.perf_counter()
        peak_footprint = np.ones((parameters.footprint,) * image.ndim)
        seed_connectivity = np.ones((16,) * image.ndim)
        seed_markers, marker_count, _peaks = (
            CellProfiler4DistanceMarkerBackendStrategy.for_memory_type(
                MemoryType.NUMPY
            ).distance_markers(distance, peak_footprint, seed_connectivity)
        )
        factor_profiler.record(
            "watershed_cp4_distance_markers", phase_started_at, seeds=marker_count
        )
        phase_started_at = time.perf_counter()
        y_data = mahotas.cwatershed(surface, seed_markers)
        y_data *= x_data
        factor_profiler.record("watershed_cp4_distance_cwatershed", phase_started_at)
        if factor > 1:
            phase_started_at = time.perf_counter()
            y_data = watershed_resize_labels(y_data, input_shape)
            x_data = image > threshold
            factor_profiler.record("watershed_cp4_distance_upsample", phase_started_at)
        factor_profiler.record("watershed_cp4_distance_initial_total", total_started_at)
        return (y_data, x_data)


class CellProfiler4MarkerInitialWatershedStrategy(
    CellProfiler4InitialWatershedStrategy
):
    strategy_key = WatershedMethod.MARKERS

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> tuple[np.ndarray, np.ndarray]:
        markers_array = inputs.required_markers(
            "CellProfiler 4 marker watershed requires markers."
        )
        if parameters.compactness != 0.0:
            raise NotImplementedError(
                "CellProfiler 4 marker watershed compactness requires legacy compact watershed semantics."
            )
        if parameters.watershed_line:
            raise NotImplementedError(
                "CellProfiler 4 marker watershed lines require legacy watershed-line semantics."
            )
        image = inputs.image
        image_array = np.asarray(image)
        mask_array = inputs.mask
        if (
            np.issubdtype(markers_array.dtype, np.integer)
            and markers_array.shape == image_array.shape == mask_array.shape
            and not np.any(mask_array)
        ):
            return (
                np.zeros(markers_array.shape, dtype=markers_array.dtype),
                image,
            )
        y_data = WatershedSegmentationSurface(
            image_array, None, None, markers_array
        ).labels(
            mask_array,
            connectivity=parameters.connectivity,
            compactness=parameters.compactness,
            watershed_line=parameters.watershed_line,
        )
        return (y_data, image)


class CellProfiler4WatershedRuntimeStrategy(WatershedRuntimeStrategy):
    """CellProfiler 4.2 module-level Watershed semantics."""

    strategy_label = "cellprofiler4"

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        import scipy.ndimage
        import skimage.feature
        import skimage.filters
        import skimage.morphology
        import skimage.segmentation

        image = inputs.image
        morphology = MorphologyBackendStrategy.for_memory_type(MemoryType.NUMPY)
        profiler = WatershedProfiler()
        phase_started_at = time.perf_counter()
        y_data, x_data = CellProfiler4InitialWatershedStrategy.for_enum_member(
            parameters.method
        ).labels(inputs, parameters)
        profiler.record_method(
            "watershed_cp4_initial", phase_started_at, parameters.method
        )
        if parameters.use_advanced_settings:
            if parameters.structuring_element.ndim != image.ndim:
                raise ValueError(
                    f"Watershed structuring element dimensionality must match the image; got structuring element ndim={parameters.structuring_element.ndim} for image ndim={image.ndim}."
                )
            phase_started_at = time.perf_counter()
            peak_image = scipy.ndimage.distance_transform_edt(y_data > 0)
            profiler.record_method(
                "watershed_cp4_peak_distance", phase_started_at, parameters.method
            )
            if parameters.declump_method.uses_shape:
                watershed_image = -peak_image
                watershed_image -= watershed_image.min()
            else:
                intensity_image = inputs.required_intensity_image(
                    "CellProfiler 4 intensity declumping requires a declared reference image."
                )
                watershed_image = 1.0 - intensity_image.astype(float, copy=False)
            phase_started_at = time.perf_counter()
            watershed_image = skimage.filters.gaussian(
                watershed_image, sigma=parameters.gaussian_sigma
            )
            profiler.record_method(
                "watershed_cp4_gaussian", phase_started_at, parameters.method
            )
            phase_started_at = time.perf_counter()
            seed_coords = skimage.feature.peak_local_max(
                peak_image,
                min_distance=parameters.min_distance,
                threshold_rel=parameters.min_intensity,
                exclude_border=parameters.exclude_border,
                num_peaks=(
                    parameters.max_seeds if parameters.max_seeds != -1 else np.inf
                ),
            )
            profiler.record_method(
                "watershed_cp4_peak_local_max",
                phase_started_at,
                parameters.method,
                seeds=len(seed_coords),
            )
            phase_started_at = time.perf_counter()
            seeds = np.zeros_like(peak_image, dtype=bool)
            seeds[tuple(seed_coords.T)] = True
            seeds = skimage.morphology.binary_dilation(
                seeds, parameters.structuring_element
            )
            number_objects = int(np.max(morphology.label_equal_values(y_data)))
            seeds_dtype = (
                np.uint16 if number_objects < np.iinfo(np.uint16).max else np.uint32
            )
            seeds = scipy.ndimage.label(seeds)[0]
            advanced_markers = np.zeros_like(seeds, dtype=seeds_dtype)
            advanced_markers[seeds > 0] = -seeds[seeds > 0]
            profiler.record_method(
                "watershed_cp4_markers",
                phase_started_at,
                parameters.method,
                objects=number_objects,
            )
            phase_started_at = time.perf_counter()
            watershed_boundaries = WatershedSegmentationSurface(
                watershed_image, None, None, advanced_markers
            ).labels(
                x_data != 0,
                connectivity=parameters.connectivity,
            )
            profiler.record_method(
                "watershed_cp4_segmentation", phase_started_at, parameters.method
            )
            phase_started_at = time.perf_counter()
            y_data = watershed_boundaries.copy()
            zeros = np.where(y_data == 0)
            y_data += np.abs(np.min(y_data)) + 1
            y_data[zeros] = 0
            profiler.record_method(
                "watershed_cp4_relabel_prepare", phase_started_at, parameters.method
            )
        phase_started_at = time.perf_counter()
        labels = morphology.label_equal_values(y_data)
        profiler.record_method(
            "watershed_cp4_final_label", phase_started_at, parameters.method
        )
        return labels


class LibraryWatershedRuntimeStrategy(WatershedRuntimeStrategy):
    """CellProfiler library-style Watershed semantics."""

    strategy_label = "library"

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> np.ndarray:
        from skimage.segmentation import clear_border
        from scipy.ndimage import label as ndi_label

        input_shape = inputs.binary.shape
        working_inputs = inputs.for_library_runtime(parameters.downsample)
        working_image = working_inputs.image
        working_mask = working_inputs.mask
        if parameters.declump_method.skips_declumping:
            labels, _count = ndi_label(working_image)
            labels = np.where(working_mask, labels, 0)
        else:
            surface = self.segmentation_surface(working_inputs, parameters)
            labels = surface.labels(
                working_mask,
                connectivity=parameters.connectivity,
                compactness=parameters.compactness,
                watershed_line=parameters.watershed_line,
            )
        if parameters.downsample > 1:
            labels = watershed_resize_labels(labels, input_shape)
        if parameters.exclude_border:
            labels = clear_border(labels)
        return DenseObjectLabelConsecutiveRelabelingStrategy.for_labels(labels).relabel(
            labels, dtype=np.int32
        )


def cellprofiler_legacy_watershed(
    image: np.ndarray,
    *,
    markers: np.ndarray,
    mask: np.ndarray,
    connectivity: int | np.ndarray = 1,
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> np.ndarray:
    """Run CellProfiler 4.2/skimage 0.18 watershed semantics."""
    return (
        LegacyWatershedBackendStrategy.for_memory_type(
            MemoryType.NUMPY, backend_provider=backend_provider
        )
        .validated_request(image, markers=markers, mask=mask, connectivity=connectivity)
        .execute()
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=Pure2DContract)
@special_inputs("topology_inputs")
@callable_request(WatershedInvocationRequest)
def watershed_library(
    request: WatershedInvocationRequest,
    *,
    topology_inputs: tuple[np.ndarray | ObjectLabelValue, ...] = (),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Apply library-style Watershed with topology-resolved auxiliary inputs.

    Args:
        structuring_element: Footprint shape used to define neighboring pixels.
        structuring_element_size: Positive footprint radius or extent in pixels.
        topology_inputs: Ordered marker, intensity, or mask inputs selected by the
            watershed method and supplied by OpenHCS.
    """

    return request.execute(LibraryWatershedRuntimeStrategy, topology_inputs)


@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=Pure2DContract)
@special_inputs("topology_inputs")
@callable_request(WatershedInvocationRequest)
def watershed_cellprofiler4(
    request: WatershedInvocationRequest,
    *,
    topology_inputs: tuple[np.ndarray | ObjectLabelValue, ...] = (),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Apply CellProfiler 4 Watershed with topology-resolved auxiliary inputs."""

    return request.execute(CellProfiler4WatershedRuntimeStrategy, topology_inputs)


set_signature_analysis_target(watershed_cellprofiler4, watershed_library)


def prepare_watershed() -> None:
    """Warm the CellProfiler watershed module paths before timed execution."""
    image = np.zeros((8, 16, 16), dtype=np.float32)
    image[2:6, 4:12, 4:12] = 1.0
    markers = np.zeros(image.shape, dtype=np.int32)
    markers[3, 6, 6] = 1
    markers[4, 10, 10] = 2
    watershed_cellprofiler4(
        image,
        use_advanced_settings=False,
        watershed_method=WatershedMethod.DISTANCE,
        declump_method=WatershedDeclumpMethod.SHAPE,
        footprint=4,
        downsample=2,
    )
    watershed_cellprofiler4(
        image,
        topology_inputs=(markers, image),
        use_advanced_settings=False,
        watershed_method=WatershedMethod.MARKERS,
        declump_method=WatershedDeclumpMethod.SHAPE,
        footprint=4,
        downsample=1,
    )
    watershed_library(
        image,
        use_advanced_settings=False,
        watershed_method=WatershedMethod.DISTANCE,
        declump_method=WatershedDeclumpMethod.SHAPE,
        footprint=4,
        downsample=1,
    )


for _watershed_function_name in WatershedModule.declared_function_names():
    attach_processing_prepare(
        WatershedModule.require_callable(_watershed_function_name),
        prepare_watershed,
    )
del _watershed_function_name


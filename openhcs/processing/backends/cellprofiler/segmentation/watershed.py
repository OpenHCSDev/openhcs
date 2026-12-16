"""Watershed backend strategies for CellProfiler-compatible processing."""

from __future__ import annotations
from typing import Callable
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.callable_request_decorators import (
    attach_processing_prepare,
    callable_request,
)
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.config.pipeline_config import StepSourceBindingsConfig
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from python_introspect import set_signature_analysis_target
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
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

import logging
import time
from abc import ABC, abstractmethod
from typing import ClassVar
import numpy as np
from arraybridge.types import MemoryType
from arraypipe.object_labels.object_label_domain_strategies import DenseObjectLabelConsecutiveRelabelingStrategy
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedComputationImages,
    WatershedInvocationRequest,
    WatershedMethod,
    WatershedStats,
    watershed_regionprops_stats,
)
from scipy.ndimage import label as ndi_label
from scipy.ndimage import distance_transform_edt
from skimage.filters import gaussian
import scipy.ndimage
from skimage.segmentation import clear_border
import skimage.feature
import skimage.filters
import skimage.morphology
import skimage.segmentation
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedDeclumpMethod,
    parse_watershed_border_exclusion,
)


class WatershedModule(MeasurementArtifactOutputModule, ObjectArtifactOutputModule):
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
        watershed_method = coerce_cellprofiler_enum(
            WatershedMethod,
            cls._setting_row_value(module, cls.watershed_method_setting)
            or WatershedMethod.DISTANCE.value,
        )
        declump_method = coerce_cellprofiler_enum(
            WatershedDeclumpMethod,
            cls._setting_row_value(module, cls.declump_method_setting)
            or WatershedDeclumpMethod.SHAPE.value,
        )
        return tuple(
            binding
            for binding in bindings
            if watershed_includes_artifact_binding(
                watershed_method,
                declump_method,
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


from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.memory.decorators import numpy
from arraypipe.pipeline.function_contracts import special_inputs
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from arraypipe.callable.processing_contracts import Pure2DContract

from dataclasses import dataclass
from arraypipe.payload.runtime_profile import RuntimePhaseProfiler, RuntimeProfileLogger
from arraypipe.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from skimage.transform import resize
from skimage.segmentation import watershed
from skimage.morphology._util import _offsets_to_raveled_neighbors
from skimage.morphology._util import _validate_connectivity
import skimage.filters
import skimage.transform

from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.payload.array_shapes import trailing_spatial_factors
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageMaskFieldsMixin
from skimage.transform import downscale_local_mean
from skimage.morphology import dilation

from openhcs.processing.backends.cellprofiler.shared._backend import (
    CentrosomeNumpyBackend,
)
from skimage.util import crop

NDIMAGE_CONSTANT_MODE = "constant"

class LegacyWatershedBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Legacy watershed operations keyed by OpenHCS memory type."""

    prefer_fast: ClassVar[bool]

    def validated_request(
        self,
        image: np.ndarray,
        *,
        markers: np.ndarray,
        mask: np.ndarray,
        connectivity: int | np.ndarray = 1,
    ) -> LegacyWatershedRequest:
        """Build a validated legacy watershed request for this backend family."""
        return LegacyWatershedRequest.from_inputs(
            image,
            markers=markers,
            mask=mask,
            connectivity=connectivity,
            prefer_fast=self.prefer_fast,
        )

class NumpyLegacyWatershedBackendStrategy(NativeNumpyBackend, LegacyWatershedBackendStrategy):
    """NumPy-memory reference legacy watershed backend."""

    prefer_fast = False

class CentrosomeNumpyLegacyWatershedBackendStrategy(CentrosomeNumpyBackend, NumpyLegacyWatershedBackendStrategy):
    """Centrosome provider using the absorbed CellProfiler reference semantics."""

class NumbaNumpyLegacyWatershedBackendStrategy(NumbaNumpyDefaultBackend, LegacyWatershedBackendStrategy):
    """NumPy-memory legacy watershed backend with required Numba acceleration."""

    prefer_fast = True

    def prepare_backend(self) -> None:
        image = np.arange(9, dtype=np.float64).reshape((3, 3))
        markers = np.array([[1, 0, 0], [0, 0, 2], [0, 0, 0]], dtype=np.int32)
        mask = np.ones(markers.shape, dtype=np.bool_)
        self.validated_request(
            image, markers=markers, mask=mask, connectivity=1
        ).execute()

@dataclass(frozen=True, slots=True)
class LegacyWatershedRequest(ImageMaskFieldsMixin):
    """Validated legacy watershed inputs shared across whole-volume and plane paths."""

    markers: np.ndarray
    connectivity: int | np.ndarray
    prefer_fast: bool

    @classmethod
    def from_inputs(
        cls,
        image: np.ndarray,
        *,
        markers: np.ndarray,
        mask: np.ndarray,
        connectivity: int | np.ndarray,
        prefer_fast: bool,
    ) -> LegacyWatershedRequest:
        image_array = np.asarray(image, dtype=np.float64)
        mask_array = np.asarray(mask, dtype=bool)
        marker_array = np.asarray(markers) * mask_array
        if marker_array.shape != image_array.shape:
            raise ValueError("markers must have the same shape as image")
        if mask_array.shape != image_array.shape:
            raise ValueError("mask must have the same shape as image")
        return cls(
            image=image_array,
            markers=marker_array,
            mask=mask_array,
            connectivity=connectivity,
            prefer_fast=prefer_fast,
        )

    def plane(self, plane_index: int) -> LegacyWatershedRequest:
        image_planes = self.image.reshape((-1, *self.image.shape[-2:]))
        marker_planes = self.markers.reshape((-1, *self.markers.shape[-2:]))
        mask_planes = self.mask.reshape((-1, *self.mask.shape[-2:]))
        return type(self)(
            image=image_planes[plane_index],
            markers=marker_planes[plane_index],
            mask=mask_planes[plane_index],
            connectivity=self.connectivity,
            prefer_fast=self.prefer_fast,
        )

    def execute(self) -> np.ndarray:
        """Execute the validated legacy watershed request."""

        if self.is_planewise:
            return self.execute_planewise()
        connectivity_array, offset = _validate_connectivity(
            self.image.ndim, self.connectivity, None
        )
        pad_width = [(int(width), int(width)) for width in offset]
        padded_image = np.pad(self.image, pad_width, mode=NDIMAGE_CONSTANT_MODE)
        padded_mask = np.pad(
            self.mask.astype(np.bool_, copy=False),
            pad_width,
            mode=NDIMAGE_CONSTANT_MODE,
        ).ravel()
        output = np.pad(
            self.markers.astype(np.int32, copy=False),
            pad_width,
            mode=NDIMAGE_CONSTANT_MODE,
        )
        raveled_runner = (
            _legacy_watershed_raveled_numba
            if self.prefer_fast
            else _legacy_watershed_raveled_python
        )
        raveled_runner(
            padded_image.ravel(),
            padded_mask,
            output.ravel(),
            _offsets_to_raveled_neighbors(
                padded_image.shape, connectivity_array, center=offset
            ).astype(np.int64, copy=False),
            np.flatnonzero(output).astype(np.int64, copy=False),
        )
        return crop(output, pad_width, copy=True)

    @property
    def is_planewise(self) -> bool:
        if self.image.ndim <= 2:
            return False
        if np.isscalar(self.connectivity):
            return False
        return np.asarray(self.connectivity).ndim == 2

    def execute_planewise(self) -> np.ndarray:
        output = np.empty(self.markers.shape, dtype=np.int32)
        output_planes = output.reshape((-1, *output.shape[-2:]))
        for plane_index in range(output_planes.shape[0]):
            output_planes[plane_index] = self.plane(plane_index).execute()
        return output

def _legacy_watershed_raveled_python(
    image_flat: np.ndarray,
    mask_flat: np.ndarray,
    output_flat: np.ndarray,
    neighbor_offsets: np.ndarray,
    marker_locations: np.ndarray,
) -> None:
    """Pure-Python reference legacy watershed matching _legacy_watershed_raveled_numba."""
    values: list[float] = []
    ages: list[int] = []
    indexes: list[int] = []

    def _less(left: int, right: int) -> bool:
        if values[left] != values[right]:
            return values[left] < values[right]
        return ages[left] < ages[right]

    def _swap(left: int, right: int) -> None:
        values[left], values[right] = values[right], values[left]
        ages[left], ages[right] = ages[right], ages[left]
        indexes[left], indexes[right] = indexes[right], indexes[left]

    def _push(value: float, entry_age: int, index: int) -> None:
        values.append(value)
        ages.append(entry_age)
        indexes.append(index)
        position = len(values) - 1
        while position > 0:
            parent = (position - 1) // 2
            if not _less(position, parent):
                break
            _swap(position, parent)
            position = parent

    def _pop() -> int:
        index = indexes[0]
        if len(values) == 1:
            values.pop()
            ages.pop()
            indexes.pop()
            return index
        values[0] = values.pop()
        ages[0] = ages.pop()
        indexes[0] = indexes.pop()
        size = len(values)
        position = 0
        while True:
            left = position * 2 + 1
            if left >= size:
                break
            right = left + 1
            smallest = right if right < size and _less(right, left) else left
            if not _less(smallest, position):
                break
            _swap(position, smallest)
            position = smallest
        return index

    for marker_location in marker_locations:
        location = int(marker_location)
        _push(float(image_flat[location]), 0, location)
    age = 1
    while values:
        index = _pop()
        label = int(output_flat[index])
        if label == 0:
            raise RuntimeError("Legacy watershed heap entry lost its label.")
        for offset_value in neighbor_offsets:
            neighbor_index = int(index + offset_value)
            if not mask_flat[neighbor_index] or output_flat[neighbor_index] != 0:
                continue
            output_flat[neighbor_index] = label
            age += 1
            _push(float(image_flat[neighbor_index]), age, neighbor_index)

@njit(cache=True)
def _heap_item_less(
    left_value: float, left_age: int, right_value: float, right_age: int
) -> bool:
    if left_value != right_value:
        return left_value < right_value
    return left_age < right_age

@njit(cache=True)
def _heap_swap(
    heap_arrays: tuple[np.ndarray, np.ndarray, np.ndarray], left: int, right: int
) -> None:
    values, ages, indexes = heap_arrays
    value = values[left]
    age = ages[left]
    index = indexes[left]
    values[left] = values[right]
    ages[left] = ages[right]
    indexes[left] = indexes[right]
    values[right] = value
    ages[right] = age
    indexes[right] = index

@njit(cache=True)
def _heap_push(
    heap_arrays: tuple[np.ndarray, np.ndarray, np.ndarray],
    size: int,
    value: float,
    age: int,
    index: int,
) -> int:
    values, ages, indexes = heap_arrays
    values[size] = value
    ages[size] = age
    indexes[size] = index
    size += 1
    position = size - 1
    while position > 0:
        parent = (position - 1) // 2
        if not _heap_item_less(
            values[position], ages[position], values[parent], ages[parent]
        ):
            break
        _heap_swap(heap_arrays, position, parent)
        position = parent
    return size

@njit(cache=True)
def _heap_pop(
    heap_arrays: tuple[np.ndarray, np.ndarray, np.ndarray], size: int
) -> tuple[int, float, int, int]:
    values, ages, indexes = heap_arrays
    value = values[0]
    age = ages[0]
    index = indexes[0]
    size -= 1
    if size > 0:
        values[0] = values[size]
        ages[0] = ages[size]
        indexes[0] = indexes[size]
        position = 0
        while True:
            left = position * 2 + 1
            right = left + 1
            if left >= size:
                break
            smallest = left
            if right < size and _heap_item_less(
                values[right], ages[right], values[left], ages[left]
            ):
                smallest = right
            if not _heap_item_less(
                values[smallest], ages[smallest], values[position], ages[position]
            ):
                break
            _heap_swap(heap_arrays, position, smallest)
            position = smallest
    return (size, value, age, index)

@njit(cache=True)
def _legacy_watershed_raveled_numba(
    image_flat: np.ndarray,
    mask_flat: np.ndarray,
    output_flat: np.ndarray,
    neighbor_offsets: np.ndarray,
    marker_locations: np.ndarray,
) -> None:
    capacity = output_flat.size
    heap_values = np.empty(capacity, dtype=np.float64)
    heap_ages = np.empty(capacity, dtype=np.int64)
    heap_indexes = np.empty(capacity, dtype=np.int64)
    heap_arrays = (heap_values, heap_ages, heap_indexes)
    heap_size = 0
    for marker_location in marker_locations:
        location = int(marker_location)
        heap_size = _heap_push(
            heap_arrays, heap_size, float(image_flat[location]), 0, location
        )
    age = 1
    while heap_size > 0:
        heap_size, _value, _entry_age, index = _heap_pop(heap_arrays, heap_size)
        label = int(output_flat[index])
        if label == 0:
            raise RuntimeError("Legacy watershed heap entry lost its label.")
        for offset_value in neighbor_offsets:
            neighbor_index = int(index + offset_value)
            if not mask_flat[neighbor_index] or output_flat[neighbor_index] != 0:
                continue
            output_flat[neighbor_index] = label
            age += 1
            heap_size = _heap_push(
                heap_arrays,
                heap_size,
                float(image_flat[neighbor_index]),
                age,
                neighbor_index,
            )


def watershed_xy_downsample_factors(ndim: int, factor: int) -> tuple[int, ...]:
    """Return rank-matched factors that downsample only the XY image domain."""
    return tuple(
        (int(value) for value in trailing_spatial_factors(ndim, (factor, factor)))
    )

def watershed_includes_artifact_binding(
    watershed_method: WatershedMethod,
    declump_method: WatershedDeclumpMethod,
    binding: object,
    *,
    markers_binding: object,
    intensity_image_binding: object,
) -> bool:
    needs_markers = watershed_method.uses_markers
    needs_intensity = watershed_method.uses_intensity or declump_method.uses_intensity
    return (needs_markers or binding is not markers_binding) and (
        needs_intensity or binding is not intensity_image_binding
    )

def resolve_watershed_inputs(
    watershed_method: WatershedMethod,
    declump_method: WatershedDeclumpMethod,
    image_array: np.ndarray,
    values: tuple[object, ...],
) -> WatershedInputs:
    """Assign and validate ordered auxiliary images against ``image_array`` once."""
    needs_markers = watershed_method.uses_markers
    needs_intensity = watershed_method.uses_intensity or declump_method.uses_intensity
    required_count = int(needs_markers) + int(needs_intensity)
    if len(values) not in (required_count, required_count + 1):
        raise ValueError(
            f"Watershed {watershed_method.value}/{declump_method.value} "
            f"topology requires {required_count} special image input(s) and "
            f"accepts one trailing mask; got {len(values)}."
        )
    position = 0
    raw_markers = None
    if needs_markers:
        raw_markers = values[position]
        position += 1
    raw_intensity = None
    if needs_intensity:
        raw_intensity = values[position]
        position += 1
    raw_mask = values[position] if position < len(values) else None

    intensity_image_array = (
        None
        if raw_intensity is None
        else watershed_image_array(raw_intensity, parameter_name="intensity_image")
    )
    if (
        intensity_image_array is not None
        and intensity_image_array.shape != image_array.shape
    ):
        raise ValueError(
            "Watershed reference image shape must match the input image shape; "
            f"got intensity_image={intensity_image_array.shape!r}, "
            f"image={image_array.shape!r}."
        )
    binary = image_array.astype(bool, copy=False)
    mask_array = (
        binary.astype(bool)
        if raw_mask is None
        else np.asarray(
            watershed_image_array(raw_mask, parameter_name="mask"), dtype=bool
        )
    )
    if mask_array.shape != image_array.shape:
        raise ValueError(
            f"Watershed mask shape must match the input image shape; got mask={mask_array.shape!r}, image={image_array.shape!r}."
        )
    markers_array = (
        None
        if raw_markers is None
        else watershed_image_array(raw_markers, parameter_name="markers").astype(
            np.int32, copy=False
        )
    )
    return WatershedInputs(
        image=image_array,
        intensity_image=intensity_image_array,
        binary=binary,
        mask=mask_array,
        markers=markers_array,
    )

def watershed_image_array(value: object, *, parameter_name: str) -> np.ndarray:
    """Return concrete NumPy image data for Watershed computation."""
    array = np.asarray(value)
    if array.ndim == 0:
        raise TypeError(
            f"Watershed {parameter_name} requires array-like image data, got {type(value).__name__}."
        )
    return array

@dataclass(frozen=True, slots=True)
class WatershedInputs(ImageMaskFieldsMixin):
    intensity_image: np.ndarray | None
    binary: np.ndarray
    markers: np.ndarray | None

    def required_intensity_image(
        self,
        message: str = "Watershed intensity mode requires a declared reference image.",
    ) -> np.ndarray:
        if self.intensity_image is None:
            raise ValueError(message)
        return self.intensity_image

    def required_markers(self, message: str) -> np.ndarray:
        if self.markers is None:
            raise ValueError(message)
        return np.asarray(self.markers)

    def for_library_runtime(self, downsample: int) -> WatershedInputs:
        """Prepare binary, mask, marker, and optional intensity arrays for library mode."""

        working_image: np.ndarray = self.binary
        working_mask: np.ndarray = self.mask
        working_markers = (
            None
            if self.markers is None
            else object_label_dense_array(self.markers, dtype=np.int32)
        )
        working_intensity_image = (
            None
            if self.intensity_image is None
            else np.asarray(self.intensity_image)
        )
        if downsample > 1:
            factors = watershed_xy_downsample_factors(self.binary.ndim, downsample)
            working_image = downscale_local_mean(
                self.binary.astype(np.float32), factors
            )
            if working_intensity_image is not None:
                working_intensity_image = downscale_local_mean(
                    working_intensity_image.astype(np.float32), factors
                )
            working_mask = (
                downscale_local_mean(working_mask.astype(np.float32), factors) > 0
            )
            if working_markers is not None:
                working_markers = downscale_local_mean(
                    working_markers.astype(np.float32), factors
                )
        return WatershedInputs(
            image=working_image,
            intensity_image=working_intensity_image,
            binary=working_image,
            mask=working_mask,
            markers=working_markers,
        )

    def for_inputs_markers(self, parameters: WatershedInvocationRequest) -> np.ndarray:
        """Handle inputs presence for MarkerWatershedMethodStrategy.markers."""
        if self.markers is None:
            raise ValueError('Watershed marker mode requires marker labels.')
        markers = object_label_dense_array(self.markers, dtype=np.int32)
        if markers.shape != self.image.shape:
            raise ValueError(f'Watershed marker shape must match the input image shape; got markers={markers.shape!r}, image={self.image.shape!r}.')
        return dilation(markers, footprint=parameters.structuring_element_for(markers.ndim)).astype(np.int32, copy=False)


class CellProfiler4DistanceMarkerBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Build CellProfiler 4 distance-watershed markers through a typed backend."""


    @abstractmethod
    def distance_markers(
        self,
        distance: np.ndarray,
        peak_footprint: np.ndarray,
        seed_connectivity: np.ndarray,
    ) -> tuple[np.ndarray, int, np.ndarray]:
        """Return seed markers, marker count, and the regional-maxima mask."""

class MahotasCellProfiler4DistanceMarkerBackendStrategy(
    NativeNumpyBackend, CellProfiler4DistanceMarkerBackendStrategy
):
    """Reference CellProfiler 4 marker backend."""
    def distance_markers(
        self,
        distance: np.ndarray,
        peak_footprint: np.ndarray,
        seed_connectivity: np.ndarray,
    ) -> tuple[np.ndarray, int, np.ndarray]:
        import mahotas

        peaks = mahotas.regmax(distance, peak_footprint)
        seed_markers, marker_count = mahotas.label(peaks, seed_connectivity)
        return (seed_markers, int(marker_count), peaks)

class NumbaCellProfiler4DistanceMarkerBackendStrategy(
    NumbaNumpyDefaultBackend,
    CellProfiler4DistanceMarkerBackendStrategy,
):
    """Exact numba backend for CellProfiler 4 regional-maxima markers."""

    def distance_markers(
        self,
        distance: np.ndarray,
        peak_footprint: np.ndarray,
        seed_connectivity: np.ndarray,
    ) -> tuple[np.ndarray, int, np.ndarray]:

        distance_array = np.ascontiguousarray(distance)
        peak_footprint_array = np.asarray(peak_footprint, dtype=bool)
        if distance_array.ndim != 3 or peak_footprint_array.ndim != 3:
            return MahotasCellProfiler4DistanceMarkerBackendStrategy().distance_markers(
                distance_array, peak_footprint_array, seed_connectivity
            )
        local_maxima = (
            distance_array
            == scipy.ndimage.maximum_filter(
                distance_array,
                footprint=peak_footprint_array,
                mode=NDIMAGE_CONSTANT_MODE,
                cval=0,
            )
        ) & (distance_array > 0)
        peaks = _cellprofiler4_regional_maxima_from_candidates_3d_numba(
            distance_array,
            np.ascontiguousarray(local_maxima),
            _footprint_offsets_3d(peak_footprint_array),
        )
        sparse_markers = _sparse_connected_peak_markers_3d(peaks, seed_connectivity)
        if sparse_markers is not None:
            seed_markers, marker_count = sparse_markers
            return (seed_markers, marker_count, peaks)
        import mahotas

        seed_markers, marker_count = mahotas.label(peaks, seed_connectivity)
        return (seed_markers, int(marker_count), peaks)

    def prepare_backend(self) -> None:
        distance = np.zeros((8, 16, 16), dtype=np.uint8)
        distance[2:6, 4:12, 4:12] = 1
        distance[3:5, 6:10, 6:10] = 2
        footprint = np.ones((4, 4, 4), dtype=bool)
        connectivity = np.ones((4, 4, 4), dtype=bool)
        self.distance_markers(distance, footprint, connectivity)

def _sparse_connected_peak_markers_3d(
    peaks: np.ndarray, seed_connectivity: np.ndarray
) -> tuple[np.ndarray, int] | None:
    """Label sparse 3-D peak masks under dense CellProfiler seed connectivity."""
    peaks_array = np.ascontiguousarray(peaks, dtype=bool)
    connectivity_array = np.asarray(seed_connectivity, dtype=bool)
    if peaks_array.ndim != 3 or connectivity_array.ndim != 3:
        return None
    if not bool(np.all(connectivity_array)):
        return None
    coords = np.ascontiguousarray(np.argwhere(peaks_array), dtype=np.int64)
    return _sparse_connected_peak_markers_3d_numba(
        coords,
        int(peaks_array.shape[0]),
        int(peaks_array.shape[1]),
        int(peaks_array.shape[2]),
        int(connectivity_array.shape[0]) // 2,
        int(connectivity_array.shape[1]) // 2,
        int(connectivity_array.shape[2]) // 2,
    )

@njit(cache=True)
def _sparse_connected_peak_markers_3d_numba(
    coords: np.ndarray,
    z_count: int,
    y_count: int,
    x_count: int,
    radius_z: int,
    radius_y: int,
    radius_x: int,
) -> tuple[np.ndarray, int]:
    labels = np.zeros((z_count, y_count, x_count), dtype=np.int32)
    point_count = coords.shape[0]
    if point_count == 0:
        return (labels, 0)
    parents = np.empty(point_count, dtype=np.int64)
    for index in range(point_count):
        parents[index] = index
    for left in range(point_count):
        left_root = _sparse_peak_find_root(parents, left)
        left_z = coords[left, 0]
        left_y = coords[left, 1]
        left_x = coords[left, 2]
        for right in range(left + 1, point_count):
            delta_z = left_z - coords[right, 0]
            if delta_z < 0:
                delta_z = -delta_z
            if delta_z > radius_z:
                continue
            delta_y = left_y - coords[right, 1]
            if delta_y < 0:
                delta_y = -delta_y
            if delta_y > radius_y:
                continue
            delta_x = left_x - coords[right, 2]
            if delta_x < 0:
                delta_x = -delta_x
            if delta_x > radius_x:
                continue
            right_root = _sparse_peak_find_root(parents, right)
            if left_root != right_root:
                parents[right_root] = left_root
    root_labels = np.zeros(point_count, dtype=np.int32)
    label_count = 0
    for index in range(point_count):
        root = _sparse_peak_find_root(parents, index)
        label = root_labels[root]
        if label == 0:
            label_count += 1
            label = label_count
            root_labels[root] = label
        labels[coords[index, 0], coords[index, 1], coords[index, 2]] = label
    return (labels, label_count)

@njit(cache=True)
def _sparse_peak_find_root(parents: np.ndarray, index: int) -> int:
    root = index
    while parents[root] != root:
        root = parents[root]
    while parents[index] != index:
        parent = parents[index]
        parents[index] = root
        index = parent
    return root

def _footprint_offsets_3d(footprint: np.ndarray) -> np.ndarray:
    center = np.asarray(footprint.shape, dtype=np.int64) // 2
    offsets = np.argwhere(footprint).astype(np.int64) - center
    return np.ascontiguousarray(offsets[np.any(offsets != 0, axis=1)])

@njit(cache=True)
def _cellprofiler4_regional_maxima_from_candidates_3d_numba(
    image: np.ndarray, candidates: np.ndarray, offsets: np.ndarray
) -> np.ndarray:
    z_size, y_size, x_size = image.shape
    voxel_count = image.size
    visited = np.zeros(voxel_count, np.uint8)
    output = np.zeros(image.shape, np.bool_)
    stack = np.empty(voxel_count, np.int64)
    component = np.empty(voxel_count, np.int64)
    plane_size = y_size * x_size
    for start_index in range(voxel_count):
        z_start = start_index // plane_size
        start_remainder = start_index - z_start * plane_size
        y_start = start_remainder // x_size
        x_start = start_remainder - y_start * x_size
        if not candidates[z_start, y_start, x_start] or visited[start_index]:
            continue
        value = image[z_start, y_start, x_start]
        visited[start_index] = 1
        stack_size = 1
        stack[0] = start_index
        component_size = 0
        has_higher_neighbor = False
        while stack_size > 0:
            stack_size -= 1
            index = stack[stack_size]
            component[component_size] = index
            component_size += 1
            z_index = index // plane_size
            remainder = index - z_index * plane_size
            y_index = remainder // x_size
            x_index = remainder - y_index * x_size
            for offset_index in range(offsets.shape[0]):
                z_neighbor = z_index + offsets[offset_index, 0]
                y_neighbor = y_index + offsets[offset_index, 1]
                x_neighbor = x_index + offsets[offset_index, 2]
                if (
                    z_neighbor < 0
                    or y_neighbor < 0
                    or x_neighbor < 0
                    or (z_neighbor >= z_size)
                    or (y_neighbor >= y_size)
                    or (x_neighbor >= x_size)
                ):
                    continue
                neighbor_value = image[z_neighbor, y_neighbor, x_neighbor]
                if neighbor_value > value:
                    has_higher_neighbor = True
                elif neighbor_value == value:
                    neighbor_index = (
                        z_neighbor * plane_size + y_neighbor * x_size + x_neighbor
                    )
                    if not visited[neighbor_index]:
                        visited[neighbor_index] = 1
                        stack[stack_size] = neighbor_index
                        stack_size += 1
        if not has_higher_neighbor:
            for component_index in range(component_size):
                index = component[component_index]
                z_index = index // plane_size
                remainder = index - z_index * plane_size
                y_index = remainder // x_size
                x_index = remainder - y_index * x_size
                output[z_index, y_index, x_index] = True
    return output

logger = logging.getLogger(__name__)

@dataclass(frozen=True, slots=True)
class WatershedSegmentationSurface:
    watershed_input_image: np.ndarray
    seed_image: np.ndarray | None
    distance_image: np.ndarray | None
    markers: np.ndarray

    def labels(
        self,
        mask: np.ndarray,
        *,
        connectivity: int | np.ndarray = 1,
        compactness: float = 0.0,
        watershed_line: bool = False,
    ) -> np.ndarray:
        """Flood this surface, preserving the native ordering of equal costs."""

        image = np.asarray(self.watershed_input_image)
        markers = np.asarray(self.markers)
        mask_array = np.asarray(mask, dtype=bool)
        eligible = (
            compactness == 0.0
            and not watershed_line
            and image.ndim > 0
            and image.dtype.kind in "biuf"
            and np.can_cast(image.dtype, np.float64, casting="safe")
            and markers.dtype.kind in "iu"
            and markers.dtype.isnative
            and image.shape == markers.shape == mask_array.shape
        )
        if eligible:
            values = image[mask_array]
            eligible = not values.size or (
                np.isfinite(values).all() and np.all(values == values[0])
            )
        if eligible:
            masked_markers = markers * mask_array
            if not np.can_cast(markers.dtype, np.int32, casting="safe"):
                label_range = np.iinfo(np.int32)
                eligible = (
                    masked_markers.min(initial=0) >= label_range.min
                    and masked_markers.max(initial=0) <= label_range.max
                )
        if eligible:
            mask_count = int(np.count_nonzero(mask_array))
            seed_count = int(np.count_nonzero(masked_markers))
            eligible = mask_count - seed_count + 1 <= np.iinfo(np.int32).max
        if not eligible:
            return watershed(
                self.watershed_input_image,
                self.markers,
                mask=mask,
                connectivity=connectivity,
                compactness=compactness,
                watershed_line=watershed_line,
            )
        structure, center = _validate_connectivity(image.ndim, connectivity, None)
        pad_width = [(int(p), int(p)) for p in center]
        output = np.pad(masked_markers.astype(np.int32, copy=False), pad_width)
        padded_mask = np.pad(mask_array, pad_width).ravel()
        offsets = _offsets_to_raveled_neighbors(output.shape, structure, center=center)
        seeds = np.flatnonzero(output)
        _constant_surface_watershed_numba(
            output.ravel(), padded_mask, offsets, seeds, mask_count
        )
        crop = tuple(slice(int(p), int(p) + n) for p, n in zip(center, image.shape))
        return output[crop].astype(markers.dtype, order="C", copy=True)

def watershed_resize_labels(
    labels: np.ndarray,
    output_shape: tuple[int, ...],
) -> np.ndarray:
    """Resize labels exactly while avoiding redundant integer conversions."""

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

def log_watershed_profile(label: str, seconds: float, **fields: object) -> None:
    RuntimeProfileLogger.log(logger, label, seconds, **fields)

@dataclass(frozen=True)
class WatershedProfiler(RuntimePhaseProfiler):
    """Bound profiler for CellProfiler watershed execution phases."""

    def record(self, label: str, started_at: float, **fields: object) -> None:
        log_watershed_profile(label, time.perf_counter() - started_at, **fields)

def cp4_distance_initial_watershed_labels(
    inputs: WatershedInputs,
    parameters: WatershedInvocationRequest,
) -> tuple[np.ndarray, np.ndarray]:
    """Build CP4 distance-method initial watershed labels before refinement."""
    image = inputs.image
    import mahotas

    profiler = WatershedProfiler()
    total_started_at = time.perf_counter()
    input_shape = image.shape
    factor = parameters.downsample
    x_data = image
    if factor > 1:
        phase_started_at = time.perf_counter()
        factors = watershed_xy_downsample_factors(image.ndim, factor)
        x_data = skimage.transform.downscale_local_mean(x_data, factors)
        profiler.record(
            "watershed_cp4_distance_downsample",
            phase_started_at,
            factor=factor,
            ndim=image.ndim,
        )
    phase_started_at = time.perf_counter()
    threshold = skimage.filters.threshold_otsu(x_data)
    x_data = x_data > threshold
    profiler.record("watershed_cp4_distance_threshold", phase_started_at, factor=factor)
    phase_started_at = time.perf_counter()
    distance = scipy.ndimage.distance_transform_edt(x_data)
    profiler.record("watershed_cp4_distance_edt", phase_started_at, factor=factor)
    phase_started_at = time.perf_counter()
    distance = mahotas.stretch(distance)
    surface = distance.max() - distance
    profiler.record("watershed_cp4_distance_surface", phase_started_at, factor=factor)
    phase_started_at = time.perf_counter()
    peak_footprint = np.ones((parameters.footprint,) * image.ndim)
    seed_connectivity = np.ones((16,) * image.ndim)
    seed_markers, marker_count, _peaks = (
        CellProfiler4DistanceMarkerBackendStrategy.for_memory_type(
            MemoryType.NUMPY
        ).distance_markers(distance, peak_footprint, seed_connectivity)
    )
    profiler.record(
        "watershed_cp4_distance_markers",
        phase_started_at,
        factor=factor,
        seeds=marker_count,
    )
    phase_started_at = time.perf_counter()
    y_data = mahotas.cwatershed(surface, seed_markers)
    y_data *= x_data
    profiler.record("watershed_cp4_distance_cwatershed", phase_started_at, factor=factor)
    if factor > 1:
        phase_started_at = time.perf_counter()
        y_data = watershed_resize_labels(y_data, input_shape)
        x_data = image > threshold
        profiler.record("watershed_cp4_distance_upsample", phase_started_at, factor=factor)
    profiler.record("watershed_cp4_distance_initial_total", total_started_at, factor=factor)
    return (y_data, x_data)

def cp4_marker_initial_watershed_labels(
    inputs: WatershedInputs,
    parameters: WatershedInvocationRequest,
) -> tuple[np.ndarray, np.ndarray]:
    """Build CP4 marker-method initial watershed labels before refinement."""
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
    if not np.any(mask_array) and np.issubdtype(markers_array.dtype, np.integer):
        if markers_array.shape == image_array.shape == mask_array.shape:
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

@njit(cache=True, nogil=True)
def _constant_surface_watershed_numba(
    output: np.ndarray,
    mask: np.ndarray,
    offsets: np.ndarray,
    seeds: np.ndarray,
    capacity: int,
) -> None:
    """Keep native seed ties, then flood the unique positive ages in FIFO order."""
    nodes = np.empty(capacity, np.intp)
    ages = np.empty(capacity, np.int64)
    queue = np.empty(capacity - seeds.size, np.intp)
    size = seeds.size
    for index in range(size):
        nodes[index] = seeds[index]
        ages[index] = 0
    tail = 0
    # Nonseed admissions must remain in the heap until every age-zero seed
    # has popped: they affect last-slot root replacement and equal-seed ties.
    for seed_number in range(seeds.size):
        node = nodes[0]
        size -= 1
        if size:
            nodes[0] = nodes[size]
            ages[0] = ages[size]
            parent = 0
            while True:
                left = parent * 2 + 1
                if left >= size:
                    break
                smallest = parent
                if ages[left] < ages[parent]:
                    smallest = left
                right = left + 1
                if right < size and ages[right] < ages[smallest]:
                    smallest = right
                if smallest == parent:
                    break
                nodes[parent], nodes[smallest] = nodes[smallest], nodes[parent]
                ages[parent], ages[smallest] = ages[smallest], ages[parent]
                parent = smallest
        for offset in offsets:
            neighbor = node + offset
            if not mask[neighbor] or output[neighbor] != 0:
                continue
            output[neighbor] = output[node]
            queue[tail] = neighbor
            age = tail + 2
            tail += 1
            child = size
            nodes[child] = neighbor
            ages[child] = age
            size += 1
            while child > 0:
                parent = (child + 1) // 2 - 1
                if ages[child] >= ages[parent]:
                    break
                nodes[parent], nodes[child] = nodes[child], nodes[parent]
                ages[parent], ages[child] = ages[child], ages[parent]
                child = parent
    # Native positive ages are unique and increase at admission. Its remaining
    # heap therefore pops in the same order as this queue, including new nodes.
    head = 0
    while head < tail:
        node = queue[head]
        head += 1
        for offset in offsets:
            neighbor = node + offset
            if not mask[neighbor] or output[neighbor] != 0:
                continue
            output[neighbor] = output[node]
            queue[tail] = neighbor
            tail += 1



logger = logging.getLogger(__name__)

WATERSHED_STRATEGY_REGISTRY_KEY = "strategy_label"

class WatershedRuntimeStrategy(ABC, metaclass=AutoRegisterMeta):
    """One CellProfiler Watershed implementation family, selected by module revision.

    Each family is a subclass; ``strategy_label`` is its registry key.
    """

    __registry_key__ = WATERSHED_STRATEGY_REGISTRY_KEY
    __skip_if_no_key__ = True
    strategy_label: ClassVar[str | None] = None

    def execute(
        self,
        request: WatershedInvocationRequest,
        special_inputs: tuple[object, ...] = (),
    ) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
        """Apply a Watershed request through this declaration-owned runtime family."""

        image_array = watershed_image_array(request.image, parameter_name="image")
        if not np.array_equal(image_array, image_array.astype(bool)):
            raise ValueError("Watershed expects a thresholded image as input.")
        watershed_inputs = resolve_watershed_inputs(
            request.watershed_method,
            request.declump_method,
            image_array,
            special_inputs,
        )
        parameters = request.normalized_for(image_array.ndim)
        labels = self.labels(watershed_inputs, parameters)
        object_count, mean_area = watershed_regionprops_stats(labels)
        stats = WatershedStats(
            slice_index=0,
            object_count=object_count,
            mean_area=mean_area,
        )
        return (
            request.image,
            DataclassMeasurementColumnarRows((stats,), row_type=WatershedStats),
            SourceImageObjectLabelBuildRequest(
                image=request.image,
                labels=labels.astype(np.int32, copy=False),
                declared_object_count=object_count,
                declared_object_ids=tuple(range(1, object_count + 1)),
            ).payload(),
        )

    @abstractmethod
    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        """Return object labels using one CellProfiler runtime family."""

    def segmentation_surface(
        self, inputs: WatershedInputs, parameters: WatershedInvocationRequest
    ) -> WatershedSegmentationSurface:
        """Build the CellProfiler watershed priority image and marker labels."""

        needs_distance = (
            parameters.declump_method.uses_shape
            or parameters.watershed_method is WatershedMethod.DISTANCE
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
        seed_image = parameters.watershed_method.seed_image(inputs, computation)
        markers = parameters.watershed_method.markers(
            inputs,
            computation,
            parameters.seed_method,
            parameters,
        )
        return WatershedSegmentationSurface(
            watershed_input_image=parameters.declump_method.priority_image(
                inputs, computation
            ),
            seed_image=seed_image,
            distance_image=distance,
            markers=markers,
        )

class CellProfiler4WatershedRuntimeStrategy(WatershedRuntimeStrategy):
    """CellProfiler 4.2 module-level Watershed semantics."""

    strategy_label = "cellprofiler4"

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:

        image = inputs.image
        morphology = MorphologyBackendStrategy.for_memory_type(MemoryType.NUMPY)
        profiler = WatershedProfiler()
        phase_started_at = time.perf_counter()
        y_data, x_data = parameters.watershed_method.cp4_initial_labels(
            inputs,
            parameters,
            distance_labels=cp4_distance_initial_watershed_labels,
            marker_labels=cp4_marker_initial_watershed_labels,
        )
        profiler.record_method(
            "watershed_cp4_initial", phase_started_at, parameters.watershed_method
        )
        if parameters.use_advanced_settings:
            structuring_element = parameters.structuring_element_for(image.ndim)
            phase_started_at = time.perf_counter()
            peak_image = scipy.ndimage.distance_transform_edt(y_data > 0)
            profiler.record_method(
                "watershed_cp4_peak_distance", phase_started_at, parameters.watershed_method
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
                "watershed_cp4_gaussian", phase_started_at, parameters.watershed_method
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
                parameters.watershed_method,
                seeds=len(seed_coords),
            )
            phase_started_at = time.perf_counter()
            seeds = np.zeros_like(peak_image, dtype=bool)
            seeds[tuple(seed_coords.T)] = True
            seeds = skimage.morphology.binary_dilation(
                seeds, structuring_element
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
                parameters.watershed_method,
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
                "watershed_cp4_segmentation", phase_started_at, parameters.watershed_method
            )
            phase_started_at = time.perf_counter()
            y_data = watershed_boundaries.copy()
            zeros = np.where(y_data == 0)
            y_data += np.abs(np.min(y_data)) + 1
            y_data[zeros] = 0
            profiler.record_method(
                "watershed_cp4_relabel_prepare", phase_started_at, parameters.watershed_method
            )
        phase_started_at = time.perf_counter()
        labels = morphology.label_equal_values(y_data)
        profiler.record_method(
            "watershed_cp4_final_label", phase_started_at, parameters.watershed_method
        )
        return labels

class LibraryWatershedRuntimeStrategy(WatershedRuntimeStrategy):
    """CellProfiler library-style Watershed semantics."""

    strategy_label = "library"

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:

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
        return DenseObjectLabelConsecutiveRelabelingStrategy.for_value(labels).relabel(
            dtype=np.int32
        )

logger = logging.getLogger(__name__)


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

    return LibraryWatershedRuntimeStrategy().execute(request, topology_inputs)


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

    return CellProfiler4WatershedRuntimeStrategy().execute(request, topology_inputs)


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


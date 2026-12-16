from __future__ import annotations

import logging
import time
from abc import ABC, abstractmethod
from typing import ClassVar

import numpy as np
from arraybridge.types import MemoryType
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.object_labels.object_label_domain_strategies import DenseObjectLabelConsecutiveRelabelingStrategy
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.watershed_inputs import (
    WatershedInputs,
    WatershedInputTopology,
    watershed_image_array,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed_surfaces import (
    CellProfiler4InitialWatershedStrategy,
    WatershedProfiler,
    WatershedSegmentationSurface,
    watershed_resize_labels,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedComputationImages,
    WatershedDeclumpMethod,
    WatershedInvocationRequest,
    WatershedMethod,
    WatershedSeedMethod,
    WatershedStats,
    watershed_regionprops_stats,
)
from skimage.feature import peak_local_max
from scipy.ndimage import label as ndi_label
from skimage.morphology import binary_dilation
from scipy.ndimage import distance_transform_edt
from skimage.filters import gaussian
import scipy.ndimage
from skimage.segmentation import clear_border
import skimage.feature
import skimage.filters
import skimage.morphology
import skimage.segmentation


class WatershedSeedStrategy(
    EnumKeyedStrategyMixin[WatershedSeedMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build seed labels for non-marker Watershed modes."""


    @abstractmethod
    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        """Return marker labels for the supplied seed image."""


class LocalWatershedSeedStrategy(WatershedSeedStrategy):
    strategy_key = WatershedSeedMethod.LOCAL

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:

        coords = peak_local_max(
            seed_image,
            min_distance=parameters.min_distance,
            footprint=np.ones((parameters.footprint,) * inputs.image.ndim),
            threshold_rel=parameters.min_intensity,
            num_peaks=parameters.max_seeds if parameters.max_seeds != -1 else np.inf,
            exclude_border=False,
        )
        seeds = np.zeros(seed_image.shape, dtype=bool)
        seeds[tuple(coords.T)] = True
        seeds = binary_dilation(
            seeds, parameters.structuring_element_for(seed_image.ndim)
        )
        markers, _count = ndi_label(seeds)
        return markers.astype(np.int32, copy=False)


class RegionalWatershedSeedStrategy(WatershedSeedStrategy):
    strategy_key = WatershedSeedMethod.REGIONAL

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        del inputs
        import mahotas

        maxima_footprint = np.ones((parameters.footprint,) * seed_image.ndim)
        seeds = mahotas.regmax(seed_image, maxima_footprint)
        seeds = binary_dilation(
            seeds, parameters.structuring_element_for(seed_image.ndim)
        )
        markers, _count = ndi_label(seeds)
        return markers.astype(np.int32, copy=False)


class ConnectedComponentsWatershedSeedStrategy(WatershedSeedStrategy):
    strategy_key = WatershedSeedMethod.CONNECTED_COMPONENTS

    def markers(
        self,
        seed_image: np.ndarray,
        inputs: WatershedInputs,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        del seed_image, parameters

        markers, _count = ndi_label(inputs.mask)
        return markers.astype(np.int32, copy=False)


class WatershedDeclumpStrategy(
    EnumKeyedStrategyMixin[WatershedDeclumpMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build the watershed priority surface for one declumping family."""


    @abstractmethod
    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        """Return the skimage watershed input image."""


class ShapeWatershedDeclumpStrategy(WatershedDeclumpStrategy):
    strategy_key = WatershedDeclumpMethod.SHAPE

    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del inputs
        return computation.for_computation_priority_image()


class IntensityWatershedDeclumpStrategy(WatershedDeclumpStrategy):
    strategy_key = WatershedDeclumpMethod.INTENSITY

    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del computation
        return 1.0 - inputs.required_intensity_image()


class NoneWatershedDeclumpStrategy(WatershedDeclumpStrategy):
    strategy_key = WatershedDeclumpMethod.NONE

    def priority_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del inputs, computation
        raise ValueError("No-declump watershed should label the binary input directly.")


class WatershedMethodStrategy(
    EnumKeyedStrategyMixin[WatershedMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build seed labels for one CellProfiler watershed seed source."""


    @abstractmethod
    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray | None:
        """Return the image used to derive watershed seeds."""

    def markers(
        self,
        inputs: WatershedInputs,
        computation: WatershedComputationImages,
        seed_strategy: WatershedSeedStrategy,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        seed_image = self.seed_image(inputs, computation)
        if seed_image is None:
            raise ValueError(f"{type(self).__name__} did not provide a seed image.")
        return seed_strategy.markers(seed_image, inputs, parameters)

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
        topology = WatershedInputTopology(
            request.watershed_method,
            request.declump_method,
        )
        watershed_inputs = topology.watershed_inputs(image_array, special_inputs)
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
        method_strategy = WatershedMethodStrategy.for_enum_member(parameters.watershed_method)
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
        y_data, x_data = CellProfiler4InitialWatershedStrategy.for_enum_member(
            parameters.watershed_method
        ).labels(inputs, parameters)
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


class DistanceWatershedMethodStrategy(WatershedMethodStrategy):
    strategy_key = WatershedMethod.DISTANCE

    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del inputs
        return computation.for_computation_seed_image()


class IntensityWatershedMethodStrategy(WatershedMethodStrategy):
    strategy_key = WatershedMethod.INTENSITY

    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray:
        del computation
        return inputs.required_intensity_image()


class MarkerWatershedMethodStrategy(WatershedMethodStrategy):
    strategy_key = WatershedMethod.MARKERS

    def seed_image(
        self, inputs: WatershedInputs, computation: WatershedComputationImages
    ) -> np.ndarray | None:
        del inputs, computation
        return None

    def markers(
        self,
        inputs: WatershedInputs,
        computation: WatershedComputationImages,
        seed_strategy: WatershedSeedStrategy,
        parameters: WatershedInvocationRequest,
    ) -> np.ndarray:
        del computation, seed_strategy
        return inputs.for_inputs_markers(parameters)

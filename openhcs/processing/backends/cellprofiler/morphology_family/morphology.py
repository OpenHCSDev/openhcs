"""Morphology backend strategies for CellProfiler-compatible processing.

This module is the OpenHCS processing-backend seam for CellProfiler-compatible
semantics.  The default implementation is independent NumPy/SciPy/skimage code;
the optional Centrosome provider is allowed for matching legacy morphology
behavior when explicitly requested.
"""
from __future__ import annotations

from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.callable.processing_contracts import (
    FlexibleContract,
    Pure2DContract,
    Pure3DContract,
)
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_profile import RuntimeProfiler


import numpy as np
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.interop.cellprofiler.module_structuring_element_settings import StructuringElementSettingsModule

import logging
from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_module_bases import ZStackFunctionVariantModule
from openhcs.processing.backends.cellprofiler.morphology_family.object_morphology_operations import (
    expand_or_shrink_objects,
    prepare_expand_or_shrink_objects,
)
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
    build_structuring_element,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
)
from arraybridge import SliceBySliceRuntimeParameter
MORPHOLOGY_STRATEGY_REGISTRY_KEY = "strategy_label"
logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import (
    MorphOperation,
    MorphOperationRequest,
    MorphOperationStrategy,
    RepeatMode,
    RepeatModeStrategy,
    _morph_image_payload,
    _morph_image_pixels,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def closing(
    image: ImagePayload,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    morphology_backend_provider: BackendProviderInput = CellProfilerBackendProvider.NATIVE,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply CellProfiler-compatible grayscale closing to an image plane."""
    morphology = MorphologyBackendStrategy.for_callable(
        closing, backend_provider=morphology_backend_provider
    )
    return _morph_image_payload(
        image,
        structuring_element,
        size,
        morphology.grayscale_closing,
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def opening(
    image: ImagePayload,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    morphology_backend_provider: BackendProviderInput = CellProfilerBackendProvider.NATIVE,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply CellProfiler-compatible grayscale opening to an image plane."""
    morphology = MorphologyBackendStrategy.for_callable(
        opening, backend_provider=morphology_backend_provider
    )
    return _morph_image_payload(
        image,
        structuring_element,
        size,
        morphology.grayscale_opening,
    )


class ImageStructuringElementModule(
    StructuringElementSettingsModule,
):
    """Shared declaration for image morphology modules with one image output."""

    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
    )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        setting = cls.declared_structuring_element_setting(module)
        footprint = build_structuring_element(
            setting.structuring_element,
            setting.size,
        )
        return BoundModuleSettings(
            {
                **bound.kwargs,
                SliceBySliceRuntimeParameter.require_parameter_name(): (
                    footprint.ndim == 2
                ),
            },
            bound.unmapped_kwargs,
            bound.setting_coverage,
        )


class ClosingModule(ImageStructuringElementModule):
    module_name = "Closing"
    function_name = "closing"


class DilateImageModule(ImageStructuringElementModule):
    module_name = "DilateImage"
    function_name = "dilate_image"
    aliases = ("Dilation",)


class ErodeImageModule(ImageStructuringElementModule):
    module_name = "ErodeImage"
    function_name = "erode_image"
    aliases = ("Erosion",)


class OpeningModule(ImageStructuringElementModule):
    module_name = "Opening"
    function_name = "opening"


def apply_morph_operation(
    image: np.ndarray,
    operation: MorphOperation = MorphOperation.THIN,
    repeat_mode: RepeatMode = RepeatMode.ONCE,
    custom_repeats: int = 2,
    rescale_values: bool = True,
    line_length: int = 3,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    memory_type: MemoryType = MemoryType.NUMPY,
) -> np.ndarray:
    """Apply one CellProfiler Morph operation through registered backend policies."""
    iterations = RepeatModeStrategy.for_enum_member(repeat_mode).repeat_count(
        custom_repeats
    )
    return MorphOperationStrategy.for_enum_member(operation).apply(
        MorphOperationRequest(
            image=image,
            iterations=iterations,
            rescale_values=rescale_values,
            line_length=line_length,
            backend_provider=morphology_backend_provider,
            memory_type=memory_type,
        )
    )


@numpy_decorator(contract=Pure2DContract)
def morph(
    image: np.ndarray,
    operation: MorphOperation = MorphOperation.THIN,
    repeat_mode: RepeatMode = RepeatMode.ONCE,
    custom_repeats: int = 2,
    rescale_values: bool = True,
    line_length: int = 3,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> np.ndarray:
    """Decorated CellProfiler Morph entrypoint backed by registered strategies.

    Args:
        operation: Morphological operation to apply to the binary foreground.
        repeat_mode: Iteration policy: once, a bounded 10,000-pass approximation
            of ``forever``, or ``custom``.
        custom_repeats: Number of passes used when ``repeat_mode`` is ``custom``.
        rescale_values: Normalize the distance-transform result to 0..1 when using
            the ``distance`` operation.
        line_length: Structuring-line length in pixels for the ``openlines``
            operation.
    """
    return apply_morph_operation(
        image=image,
        operation=operation,
        repeat_mode=repeat_mode,
        custom_repeats=custom_repeats,
        rescale_values=rescale_values,
        line_length=line_length,
        morphology_backend_provider=morphology_backend_provider,
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def dilate_image(
    image: np.ndarray,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply grayscale dilation to an image plane."""
    from skimage.morphology import dilation

    dilated = _morph_image_pixels(
        image,
        structuring_element,
        size,
        lambda spatial_image, footprint: dilation(spatial_image, footprint),
    )
    return dilated.astype(image.dtype)


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def erode_image(
    image: np.ndarray,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply grayscale erosion to an image plane."""
    from skimage.morphology import erosion

    eroded = _morph_image_pixels(
        image,
        structuring_element,
        size,
        lambda spatial_image, footprint: erosion(spatial_image, footprint),
    )
    return eroded.astype(image.dtype, copy=False)


@numpy_decorator(contract=Pure2DContract)
def morphological_skeleton_2d(image: np.ndarray) -> np.ndarray:
    """Compute the 2-D morphological skeleton of a binary image."""
    from skimage.morphology import skeletonize

    return skeletonize(image > 0).astype(np.float32)


@numpy_decorator(contract=Pure3DContract)
def morphological_skeleton_3d(image: np.ndarray) -> np.ndarray:
    """Compute the 3-D morphological skeleton of a binary volume."""
    from skimage.morphology import skeletonize_3d

    return skeletonize_3d(image > 0).astype(np.float32)


@numpy_decorator(contract=Pure2DContract)
def morphologicalskeleton(image: np.ndarray) -> np.ndarray:
    """Compute CellProfiler MorphologicalSkeleton on one image plane."""
    from skimage.morphology import skeletonize

    return skeletonize(image > 0).astype(np.float32)


expand_or_shrink_objects.__arraypipe_prepare__ = prepare_expand_or_shrink_objects


class MorphModule(CellProfilerModule):
    module_name = "Morph"
    function_name = "morph"
    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
    )


class MorphologicalskeletonModule(
    ZStackFunctionVariantModule,
    CellProfilerModule,
):
    module_name = "Morphologicalskeleton"
    function_name = "morphologicalskeleton"
    function_variants = ("morphological_skeleton_3d",)
    validated = True
    confidence = 0.95
    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
    )



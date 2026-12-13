from __future__ import annotations

from abc import abstractmethod

from arraybridge import MemoryType
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.memory import cupy as cupy_func
from arraypipe.pipeline.function_contracts import artifact_inputs
from arraypipe.registry import MethodKeyedStrategy
from arraypipe.util.import_utils import optional_import_placeholder
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.processors import image_stack_operations as operations
from openhcs.processing.backends.processors.cupy_processor import OPERATIONS
from openhcs.processing.backends.processors.method_axes import (
    EdgeMagnitudeMethod,
    ScipyBoundaryMode,
    SobelKernelBoundaryMode,
)

cp = optional_import_placeholder('cupy')


# Lazy initialization of ElementwiseKernel to avoid import errors
_sobel_2d_parallel = None


def _get_sobel_2d_kernel():
    """Get or create the Sobel 2D parallel kernel."""
    global _sobel_2d_parallel
    if _sobel_2d_parallel is None:
        _sobel_2d_parallel = cp.ElementwiseKernel(
            "raw T input, int32 Y, int32 X, int32 mode, T cval",
            "T output",
            """
            // Calculate which slice, row, col this thread handles
            int z = i / (Y * X);
            int y = (i % (Y * X)) / X;
            int x = i % X;

            // Calculate base index for this slice
            int slice_base = z * Y * X;

            // Helper function to get pixel with configurable boundary handling
            auto get_pixel = [&](int py, int px) -> T {
                if (mode == 0) {  // constant
                    if (py < 0 || py >= Y || px < 0 || px >= X) return cval;
                } else if (mode == 1) {  // reflect
                    py = py < 0 ? -py : (py >= Y ? 2*Y - py - 2 : py);
                    px = px < 0 ? -px : (px >= X ? 2*X - px - 2 : px);
                } else if (mode == 2) {  // nearest
                    py = py < 0 ? 0 : (py >= Y ? Y-1 : py);
                    px = px < 0 ? 0 : (px >= X ? X-1 : px);
                } else if (mode == 3) {  // wrap
                    py = py < 0 ? py + Y : (py >= Y ? py - Y : py);
                    px = px < 0 ? px + X : (px >= X ? px - X : px);
                }
                return input[slice_base + py * X + px];
            };

            // Sobel X kernel: [[-1,0,1],[-2,0,2],[-1,0,1]] (within slice only)
            T gx = -get_pixel(y-1, x-1) + get_pixel(y-1, x+1) +
                   -2*get_pixel(y, x-1) + 2*get_pixel(y, x+1) +
                   -get_pixel(y+1, x-1) + get_pixel(y+1, x+1);

            // Sobel Y kernel: [[-1,-2,-1],[0,0,0],[1,2,1]] (within slice only)
            T gy = -get_pixel(y-1, x-1) - 2*get_pixel(y-1, x) - get_pixel(y-1, x+1) +
                    get_pixel(y+1, x-1) + 2*get_pixel(y+1, x) + get_pixel(y+1, x+1);

            // Calculate magnitude
            output = sqrt(gx*gx + gy*gy);
            """,
            "sobel_2d_parallel",
        )
    return _sobel_2d_parallel


@cupy_func
def sobel_2d_vectorized(
    image,
    mode: SobelKernelBoundaryMode = SobelKernelBoundaryMode.REFLECT,
    cval: float = 0.0,
):
    """
    Apply 2D Sobel edge detection to all slices simultaneously - TRUE GPU PARALLELIZED.

    Each slice is treated as an independent 2D grayscale image. All pixels across
    all slices are processed in parallel on the GPU with slice independence guaranteed.
    Uses ElementwiseKernel for maximum performance and true parallelization.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        mode: Boundary handling mode ('constant', 'reflect', 'nearest', 'wrap')
        cval: Constant value for 'constant' mode

    Returns:
        Edge magnitude as 3D CuPy array of shape (Z, Y, X)
    """
    operations.require_stack(OPERATIONS, image)

    Z, Y, X = image.shape
    input_float = image.astype(cp.float32)
    output = cp.zeros_like(input_float)

    # Launch parallel kernel - each thread processes one pixel
    sobel_kernel = _get_sobel_2d_kernel()
    sobel_kernel(input_float, Y, X, mode.kernel_code, cp.float32(cval), output)

    return output.astype(image.dtype)


@cupy_func
def sobel_3d_voxel(
    image,
    mode: ScipyBoundaryMode = ScipyBoundaryMode.REFLECT,
    cval: float = 0.0,
):
    """
    Apply true 3D voxel Sobel edge detection including Z-axis gradients - GPU PARALLELIZED.

    This computes gradients in all three spatial dimensions (X, Y, Z) for true
    volumetric edge detection. Useful for 3D structure analysis where Z-dimension
    has spatial meaning (not just independent slices).

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        mode: Boundary handling mode ('constant', 'reflect', 'nearest', 'wrap', 'mirror')
        cval: Constant value for 'constant' mode

    Returns:
        3D edge magnitude as 3D CuPy array of shape (Z, Y, X)
    """
    return _sobel_3d_voxel(image, mode=mode.value, cval=cval)


def _sobel_3d_voxel(
    image,
    *,
    mode: str,
    cval: float,
):
    """Apply the 3-D Sobel implementation at its library string boundary."""
    from cupyx.scipy import ndimage

    operations.require_stack(OPERATIONS, image)

    # Convert to float32 for processing
    image_float = image.astype(cp.float32)

    # Apply Sobel filters in all three directions - GPU PARALLELIZED
    sobel_x = ndimage.sobel(
        image_float, axis=2, mode=mode, cval=cval
    )  # X-direction gradients
    sobel_y = ndimage.sobel(
        image_float, axis=1, mode=mode, cval=cval
    )  # Y-direction gradients
    sobel_z = ndimage.sobel(
        image_float, axis=0, mode=mode, cval=cval
    )  # Z-direction gradients

    # Calculate 3D magnitude - GPU PARALLELIZED
    magnitude = cp.sqrt(sobel_x**2 + sobel_y**2 + sobel_z**2)

    return magnitude.astype(image.dtype)


@cupy_func
def sobel_components(
    image,
    include_z: bool = False,
    mode: ScipyBoundaryMode = ScipyBoundaryMode.REFLECT,
    cval: float = 0.0,
) -> tuple:
    """
    Return individual Sobel gradient components - GPU PARALLELIZED.

    This provides access to directional gradients for advanced analysis.
    Useful when you need to analyze edge orientation or directional information.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        include_z: Whether to include Z-direction gradients (3D analysis)
        mode: Boundary handling mode ('constant', 'reflect', 'nearest', 'wrap', 'mirror')
        cval: Constant value for 'constant' mode

    Returns:
        Tuple of gradient components:
        - If include_z=False: (sobel_x, sobel_y) - 2D gradients per slice
        - If include_z=True: (sobel_x, sobel_y, sobel_z) - 3D gradients
    """
    from cupyx.scipy import ndimage

    operations.require_stack(OPERATIONS, image)

    # Convert to float32 for processing
    image_float = image.astype(cp.float32)

    # Apply Sobel filters - GPU PARALLELIZED
    sobel_x = ndimage.sobel(image_float, axis=2, mode=mode.value, cval=cval).astype(
        image.dtype
    )  # X-direction
    sobel_y = ndimage.sobel(image_float, axis=1, mode=mode.value, cval=cval).astype(
        image.dtype
    )  # Y-direction

    if include_z:
        sobel_z = ndimage.sobel(image_float, axis=0, mode=mode.value, cval=cval).astype(
            image.dtype
        )  # Z-direction
        return sobel_x, sobel_y, sobel_z
    else:
        return sobel_x, sobel_y


class CupyEdgeMagnitudeStrategy(
    MethodKeyedStrategy[EdgeMagnitudeMethod], metaclass=AutoRegisterMeta
):

    @abstractmethod
    def apply(
        self, image, *, mode: SobelKernelBoundaryMode, cval: float
    ):
        raise NotImplementedError


class CupySlice2DEdgeMagnitudeStrategy(CupyEdgeMagnitudeStrategy):
    method = EdgeMagnitudeMethod.SLICE_2D

    def apply(
        self, image, *, mode: SobelKernelBoundaryMode, cval: float
    ):
        return sobel_2d_vectorized(image, mode=mode, cval=cval)


class CupyVolume3DEdgeMagnitudeStrategy(CupyEdgeMagnitudeStrategy):
    method = EdgeMagnitudeMethod.VOLUME_3D

    def apply(
        self, image, *, mode: SobelKernelBoundaryMode, cval: float
    ):
        return _sobel_3d_voxel(image, mode=mode.value, cval=cval)


@cupy_func
def edge_magnitude(
    image,
    method: EdgeMagnitudeMethod = EdgeMagnitudeMethod.SLICE_2D,
    mode: SobelKernelBoundaryMode = SobelKernelBoundaryMode.REFLECT,
    cval: float = 0.0,
):
    """
    Compute edge magnitude using specified method - GPU PARALLELIZED.

    This dispatcher function provides a unified interface for different Sobel
    approaches, following the pattern of create_projection.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        method: Edge detection method
            - "2d": 2D Sobel applied to each slice independently (slice-wise)
            - "3d": True 3D voxel Sobel including Z-axis gradients (volumetric)
        mode: Boundary handling mode ('constant', 'reflect', 'nearest', 'wrap', 'mirror')
        cval: Constant value for 'constant' mode

    Returns:
        Edge magnitude as 3D CuPy array of shape (Z, Y, X)
    """
    operations.require_stack(OPERATIONS, image)

    return CupyEdgeMagnitudeStrategy.for_enum_member(method).apply(
        image, mode=mode, cval=cval
    )


@artifact_inputs(
    ArtifactSpec.input(
        "mask",
        ImageArtifactType,
        required=False,
        parameter_name="mask",
    )
)
@cupy_func
def sobel(
    image,
    mask=None,
    *,
    axis: int | None = None,
    mode: ScipyBoundaryMode = ScipyBoundaryMode.REFLECT,
    cval: float = 0.0,
):
    """
    Find edges in an image using the Sobel filter (CuCIM backend).

    This function wraps CuCIM's sobel filter to provide a manual, pickleable
    sobel function with full OpenHCS features (slice_by_slice, dtype_config, etc.).

    The @cupy_func decorator automatically provides slice_by_slice processing,
    so this function can handle both 2D and 3D inputs depending on the setting.

    Args:
        image: CuPy array (2D when slice_by_slice=True, 3D when slice_by_slice=False)
        mask: Optional mask array to clip the output (values where mask=0 will be set to 0)
        axis: Compute the edge filter along this axis. If not provided, edge magnitude is computed
        mode: Boundary handling mode ('reflect', 'constant', 'nearest', 'wrap')
        cval: Constant value for 'constant' mode

    Returns:
        Edge-filtered CuPy array (same shape and dtype as input)

    Note:
        This is a manual wrapper around CuCIM's sobel function that provides
        the same functionality as auto-discovered functions but is pickleable
        for subprocess execution.

        CuCIM's sobel normalizes integer inputs to [0, 1] range and returns float64.
        This wrapper always preserves the input dtype by forcing dtype conversion.
    """
    from cucim.skimage import filters as cucim_filters

    # Store original dtype
    original_dtype = image.dtype

    # Call CuCIM sobel
    result = cucim_filters.sobel(
        image, mask=mask, axis=axis, mode=mode.value, cval=cval
    )

    # Always preserve input dtype (CuCIM normalizes integer inputs to [0, 1])
    if result.dtype != original_dtype:
        result = MemoryType.CUPY.library.scale_dtype(result, original_dtype)

    return result

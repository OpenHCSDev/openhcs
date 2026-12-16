"""Shared substrate for processor method strategy families."""

from __future__ import annotations

from collections.abc import Callable
from enum import Enum


class SpatialBinMethod(Enum):
    """Reduction applied within one spatial bin."""

    MEAN = "mean"
    SUM = "sum"
    MAX = "max"
    MIN = "min"

    def reduce(self, ops, array, axis: tuple[int, ...]):
        return getattr(ops, self.value)(array, axis)


class StackProjectionMethod(Enum):
    """Leading-axis projections served by ``image_stack_operations``."""

    MAX = "max_projection"
    MEAN = "mean_projection"
    MIN = "min_projection"

    def reduce_axis0(self, ops, stack):
        return getattr(ops, self.name.lower())(stack, 0)


class EdgeMagnitudeMethod(Enum):
    """Spatial domain used for Sobel edge magnitude."""

    _runner: Callable[..., object]

    SLICE_2D = ("2d", lambda image, mode, cval, slice_2d, _vol_3d: slice_2d(image, mode=mode, cval=cval))
    VOLUME_3D = ("3d", lambda image, mode, cval, _slice_2d, vol_3d: vol_3d(image, mode=mode.value, cval=cval))

    def __new__(cls, label: str, runner: Callable[..., object]):
        member = object.__new__(cls)
        member._value_ = label
        member._runner = runner
        return member

    def compute_sobel(self, image, *, mode, cval: float, slice_2d, volume_3d):
        return self._runner(image, mode, cval, slice_2d, volume_3d)


class ScipyBoundaryMode(Enum):
    """Boundary extension modes supported by SciPy-compatible filters."""

    CONSTANT = "constant"
    REFLECT = "reflect"
    NEAREST = "nearest"
    WRAP = "wrap"
    MIRROR = "mirror"

    @property
    def is_constant(self) -> bool:
        return self is ScipyBoundaryMode.CONSTANT

    @property
    def supports_opencv_median(self) -> bool:
        return self in {ScipyBoundaryMode.CONSTANT, ScipyBoundaryMode.REFLECT}

    def opencv_median_2d(self, cv2_module, np_module, cv2_input, window_size: int):
        """Apply OpenCV's 2-D median filter with the padding owned by this mode."""
        if self is ScipyBoundaryMode.REFLECT:
            return cv2_module.medianBlur(cv2_input, int(window_size))
        pad_width = int(window_size) // 2
        padded = np_module.pad(
            cv2_input,
            pad_width,
            mode=ScipyBoundaryMode.CONSTANT.value,
            constant_values=0,
        )
        return cv2_module.medianBlur(padded, int(window_size))[
            pad_width:-pad_width, pad_width:-pad_width
        ]


class SobelKernelBoundaryMode(Enum):
    """Boundary extension modes implemented by the custom 2-D Sobel kernel."""

    kernel_code: int

    CONSTANT = ("constant", 0)
    REFLECT = ("reflect", 1)
    NEAREST = ("nearest", 2)
    WRAP = ("wrap", 3)

    def __new__(cls, label: str, kernel_code: int):
        member = object.__new__(cls)
        member._value_ = label
        member.kernel_code = kernel_code
        return member


class OrthogonalProjectionPlane(Enum):
    """Plane retained by an orthogonal stack projection."""

    axis: int

    XY = ("xy", 0)
    XZ = ("xz", 1)
    YZ = ("yz", 2)

    def __new__(cls, label: str, axis: int):
        member = object.__new__(cls)
        member._value_ = label
        member.axis = axis
        return member

    def max_project(self, stack):
        return stack.max(axis=self.axis)

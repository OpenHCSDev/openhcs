"""Shared nominal contracts for self-supervised deconvolution backends."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from enum import Enum
from typing import Generic, TypeVar

TensorT = TypeVar("TensorT")
ParamT = TypeVar("ParamT")
BlurOperatorT = TypeVar("BlurOperatorT")


class DeconvolutionBlurOperator(ABC, Generic[TensorT, ParamT]):
    """Stateful or fixed-kernel forward blur operator for deconvolution training."""

    def trainable_parameters(self) -> tuple[ParamT, ...]:
        """Return trainable parameters jointly optimized with the deconvolver."""

        return ()

    def train_mode(self) -> None:
        """Place any trainable blur module into training mode."""

    @abstractmethod
    def apply(self, tensor: TensorT) -> TensorT:
        """Convolve a deconvolved estimate with the forward PSF model."""


class DeconvolutionBlurMode(Enum):
    """Blur model optimized jointly with a deconvolution network."""

    LEARNED = "learned"
    FFT = "fft"
    GAUSSIAN = "gaussian"

    @property
    def uses_fixed_kernel(self) -> bool:
        return self in {self.FFT, self.GAUSSIAN}

    def create_operator(
        self,
        *,
        learned: Callable[[], BlurOperatorT],
        fft: Callable[[], BlurOperatorT],
        gaussian: Callable[[], BlurOperatorT],
    ) -> BlurOperatorT:
        """Construct the blur operator owned by this blur mode."""

        if self is DeconvolutionBlurMode.LEARNED:
            return learned()
        if self is DeconvolutionBlurMode.FFT:
            return fft()
        return gaussian()

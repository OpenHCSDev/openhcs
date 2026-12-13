"""Edge enhancement direction/method enums and request models."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

import numpy as np

from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProvider,
    BackendProviderInput,
    CellProfilerBackendSelection,
    NativeBackendProvider,
    NumbaBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageMaskFieldsMixin


class EdgeMethod(Enum):
    SOBEL = "sobel"
    LOG = "log"
    PREWITT = "prewitt"
    CANNY = "canny"
    ROBERTS = "roberts"
    KIRSCH = "kirsch"

    @property
    def default_backend_provider(self) -> type[BackendProvider]:
        if self is EdgeMethod.SOBEL:
            return NumbaBackendProvider
        return NativeBackendProvider


class EdgeDirection(CellProfilerEnumAttributeMixin, Enum):
    __cellprofiler_attribute_names__ = (
        "_includes_horizontal_response",
        "_includes_vertical_response",
    )

    ALL = ("all", True, True)
    HORIZONTAL = ("horizontal", True, False)
    VERTICAL = ("vertical", False, True)

    @property
    def includes_horizontal_response(self) -> bool:
        return self._includes_horizontal_response

    @property
    def includes_vertical_response(self) -> bool:
        return self._includes_vertical_response

    def compute_gradient_response(
        self,
        image: np.ndarray,
        mask: np.ndarray | None,
        horizontal_filter,
        vertical_filter,
    ) -> np.ndarray:
        if not self.includes_vertical_response:
            return np.abs(horizontal_filter(image, mask=mask))
        if not self.includes_horizontal_response:
            return np.abs(vertical_filter(image, mask=mask))
        horizontal = np.abs(horizontal_filter(image, mask=mask))
        vertical = np.abs(vertical_filter(image, mask=mask))
        return np.sqrt(horizontal**2 + vertical**2)


@dataclass(frozen=True, kw_only=True)
class EdgeEnhancementStrategyFields:
    """Shared backend provider, edge method, and edge direction."""

    backend_provider: type[BackendProvider]
    method: EdgeMethod
    direction: EdgeDirection


@dataclass(frozen=True, slots=True, kw_only=True)
class EdgeEnhancementStrategyKey(EdgeEnhancementStrategyFields):
    @classmethod
    def from_owner(cls, owner: object) -> EdgeEnhancementStrategyKey:
        return cls(
            backend_provider=owner.backend_provider,
            method=owner.method,
            direction=owner.direction,
        )

    @property
    def label(self) -> str:
        return (
            f"{self.backend_provider.selection_name}:{self.method.value}:{self.direction.value}"
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class EdgeEnhancementRequest(ImageMaskFieldsMixin, EdgeEnhancementStrategyFields):
    automatic_threshold: bool
    automatic_low_threshold: bool
    sigma: float
    low_threshold: float
    manual_threshold: float
    threshold_adjustment_factor: float

    @classmethod
    def build(
        cls,
        *,
        image: np.ndarray,
        mask: np.ndarray,
        method: EdgeMethod,
        direction: EdgeDirection,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
        automatic_threshold: bool,
        automatic_low_threshold: bool,
        sigma: float,
        low_threshold: float,
        manual_threshold: float,
        threshold_adjustment_factor: float,
    ) -> EdgeEnhancementRequest:
        resolved_provider = CellProfilerBackendSelection.from_input(
            backend_provider
        ).provider_or(method.default_backend_provider)
        return cls(
            image=image,
            mask=mask,
            backend_provider=resolved_provider,
            method=method,
            direction=direction,
            automatic_threshold=automatic_threshold,
            automatic_low_threshold=automatic_low_threshold,
            sigma=sigma,
            low_threshold=low_threshold,
            manual_threshold=manual_threshold,
            threshold_adjustment_factor=threshold_adjustment_factor,
        )

    @property
    def strategy_key(self) -> EdgeEnhancementStrategyKey:
        return EdgeEnhancementStrategyKey.from_owner(self)

    @property
    def fallback_strategy_key(self) -> EdgeEnhancementStrategyKey:
        return EdgeEnhancementStrategyKey(
            backend_provider=self.backend_provider, method=self.method, direction=EdgeDirection.ALL
        )

"""Nominal contracts shared by flat-field correction implementations."""

from __future__ import annotations
from types import ModuleType
from typing import TypeVar, cast
import numpy as np

from openhcs.processing.backends.processors.image_stack_operations import BackendArray, XpNamespace

_FlatfieldArrayT = TypeVar('_FlatfieldArrayT', np.ndarray, BackendArray)

import logging
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

from arraypipe.axes.axis_declarations import AxisFamily, AxisRole, TileAxis
from arraypipe.payload.projected_image_output import SourceProjectedImageOutput
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection

logger = logging.getLogger(__name__)


class FlatfieldCorrectionMode(Enum):
    """How an estimated illumination field is removed from an image."""

    DIVIDE = "divide"
    SUBTRACT = "subtract"

    def apply(
        self,
        image_float: _FlatfieldArrayT,
        illumination_field: _FlatfieldArrayT,
        *,
        xp: XpNamespace | ModuleType,
        normalize_output: bool,
    ) -> BackendArray:
        """Apply this correction mode to ``image_float`` on array module ``xp``."""
        if self is FlatfieldCorrectionMode.DIVIDE:
            corrected = image_float / (illumination_field + 1e-6)
            if normalize_output:
                corrected *= xp.mean(illumination_field)
            return corrected
        corrected = image_float - illumination_field
        if normalize_output:
            corrected += xp.mean(illumination_field)
        return corrected


def run_low_rank_flatfield_correction(
    image: _FlatfieldArrayT,
    *,
    xp: ModuleType,
    low_rank_fn: Callable[[_FlatfieldArrayT, int], _FlatfieldArrayT],
    max_iters: int,
    lambda_sparse: float,
    lambda_lowrank: float,
    rank: int,
    tol: float,
    correction_mode: FlatfieldCorrectionMode,
    normalize_output: bool,
    verbose: bool,
    max_stagnation: int | None = None,
) -> _FlatfieldArrayT:
    """Run low-rank + sparse alternating minimization and apply illumination correction."""
    if image.ndim != 3:
        raise ValueError(f"Input must be a 3D array, got {image.ndim}D")

    z, y, x = image.shape
    orig_dtype = image.dtype
    image_float = image.astype(xp.float32)
    data = image_float.reshape(z, y * x)
    low_rank = xp.zeros_like(data)
    sparse = xp.zeros_like(data)
    norm_data = xp.linalg.norm(data, "fro")

    prev_residual = float("inf")
    stagnation_count = 0

    for iteration in range(max_iters):
        low_rank = low_rank_fn(data - sparse, rank)
        if lambda_lowrank > 0:
            low_rank = low_rank * (1 - lambda_lowrank)
        residual_matrix = data - low_rank
        sparse = xp.sign(residual_matrix) * xp.maximum(
            xp.abs(residual_matrix) - lambda_sparse, 0
        )

        residual = xp.linalg.norm(data - low_rank - sparse, "fro") / norm_data
        if verbose and (iteration % 10 == 0 or iteration == max_iters - 1):
            logger.info(
                "Iteration %d/%d, residual: %.6f",
                iteration + 1,
                max_iters,
                float(residual),
            )
        if residual < tol:
            if verbose:
                logger.info("Converged after %d iterations", iteration + 1)
            break
        if max_stagnation is not None:
            if prev_residual - residual < tol * 0.1:
                stagnation_count += 1
                if stagnation_count >= max_stagnation:
                    if verbose:
                        logger.info(
                            "Early termination after %d iterations (stagnation)",
                            iteration + 1,
                        )
                    break
            else:
                stagnation_count = 0
            prev_residual = residual

    corrected = correction_mode.apply(
        image_float,
        cast(_FlatfieldArrayT, low_rank.reshape(z, y, x)),
        xp=xp,
        normalize_output=normalize_output,
    )
    if xp.issubdtype(orig_dtype, xp.integer):
        max_val = xp.iinfo(orig_dtype).max
        return cast(_FlatfieldArrayT, xp.clip(corrected, 0, max_val).astype(orig_dtype))
    return cast(_FlatfieldArrayT, xp.clip(corrected, 0, None).astype(orig_dtype))


@dataclass(frozen=True)
class FittedIlluminationFieldOutput(SourceProjectedImageOutput):
    """One fitted field, owned by all independent observations, not one plane."""

    observation_role: ClassVar[type[AxisRole]] = TileAxis
    data: RuntimeArrayData
    observation_count: int

    def __post_init__(self) -> None:
        if self.observation_count < 2:
            raise ValueError("A fitted field requires multiple observations.")
        if self.data.ndim not in (2, 3):
            raise ValueError("A fitted field requires a spatial image or volume.")

    @classmethod
    def validate_observation_domain(cls, source: RuntimeArrayData) -> None:
        """Reject mislabeled metadata-backed ensembles before fitting."""
        metadata = ImagePayload.of(source).metadata
        family = AxisFamily.active()
        retained_axes = tuple(
            family.named(name) for name in metadata.retained_plane_component_values()
        )
        observation_axes = family.with_role(cls.observation_role)
        # Plain NumPy observations have no claimed acquisition domain. Restrict
        # annotated sources using the metadata owner's declared presence state.
        if metadata.has_values and (
            len(retained_axes) != 1 or retained_axes[0] not in observation_axes
        ):
            raise ValueError(
                f"BaSiC requires independent {cls.observation_role.__name__} "
                f"observations ({', '.join(axis.name for axis in observation_axes)}) "
                "with every other source component fixed."
            )

    def resolve_source_context(
        self,
        source: RuntimeArrayData,
        projection: RuntimePlaneAxisValueProjection | None,
    ) -> RuntimeArrayData:
        projection = RuntimePlaneAxisValueProjection.require_complete_projection(
            projection, value_name="A fitted field"
        )
        if projection.axis_size != self.observation_count:
            raise ValueError("Fitted field observation count differs from its source.")
        if source.shape != (self.observation_count, *self.data.shape):
            raise ValueError("A fitted field must retain the source spatial grid.")
        self.validate_observation_domain(source)
        metadata = ImagePayload.of(source).metadata.collapse_leading_plane_axis()
        # Model parameters are not unit-interval input pixels. Contributor source
        # dtypes/identities remain in provenance, not on the fitted field's range.
        metadata = metadata.replace_fields(
            intensity_scale=None,
            source_dtype=None,
            unit_interval_intensity=None,
        )
        return metadata.payload_with(self.data, None)

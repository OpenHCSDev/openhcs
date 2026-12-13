from __future__ import annotations

from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.steps.function_runtime import RuntimeCallableArgument
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import (
    EnumKeyedStrategyMixin,
    StrategyLabelRegistryMixin,
)


class MissingObjectMeasurementValuePolicy(str, Enum):
    """How missing per-object measurement result fields are materialized."""

    NAN = "nan"
    ZERO_WITHIN_POSITIVE_EXTENT = "zero_within_positive_extent"


@dataclass(frozen=True)
class MissingObjectMeasurementValueRequest:
    """Inputs needed to materialize one missing object-measurement cell."""

    object_id: int
    label_payload: ObjectLabelValue
    field_name: str
    positive_label_extent: int | None = None


class MissingObjectMeasurementValueStrategy(
    EnumKeyedStrategyMixin,
    StrategyLabelRegistryMixin,
    metaclass=AutoRegisterMeta,
):
    """Registered materialization policy for missing object-measurement values."""

    __enum_member_attr__ = "value_policy"
    value_policy: ClassVar[MissingObjectMeasurementValuePolicy]

    @abstractmethod
    def missing_value(self, request: MissingObjectMeasurementValueRequest) -> float:
        """Return the materialized value for one missing measurement cell."""

    def missing_value_for(
        self,
        *,
        object_id: int,
        label_payload: ObjectLabelValue,
        field_name: str,
        positive_label_extent: int | None = None,
    ) -> float:
        """Build a missing-value request once and evaluate it with this strategy."""
        return self.missing_value(
            MissingObjectMeasurementValueRequest(
                object_id=int(object_id),
                label_payload=label_payload,
                field_name=field_name,
                positive_label_extent=positive_label_extent,
            )
        )

    def missing_values(
        self,
        *,
        object_ids: Sequence[int],
        label_payload: ObjectLabelValue,
        field_name: str,
        positive_label_extents: Sequence[int | None],
    ) -> tuple[float, ...]:
        """Return one field's missing values with a single strategy resolution."""
        if len(object_ids) != len(positive_label_extents):
            raise ValueError(
                "Missing measurement object IDs and extents must align exactly."
            )
        return tuple(
            self.missing_value_for(
                object_id=object_id,
                label_payload=label_payload,
                field_name=field_name,
                positive_label_extent=positive_label_extent,
            )
            for object_id, positive_label_extent in zip(
                object_ids,
                positive_label_extents,
                strict=True,
            )
        )


class NanMissingObjectMeasurementValueStrategy(MissingObjectMeasurementValueStrategy):
    """Materialize every missing object-measurement value as NaN."""

    value_policy = MissingObjectMeasurementValuePolicy.NAN

    def missing_value(self, request: MissingObjectMeasurementValueRequest) -> float:
        del request
        return np.nan

    def missing_values(
        self,
        *,
        object_ids: Sequence[int],
        label_payload: ObjectLabelValue,
        field_name: str,
        positive_label_extents: Sequence[int | None],
    ) -> tuple[float, ...]:
        del label_payload, field_name
        if len(object_ids) != len(positive_label_extents):
            raise ValueError(
                "Missing measurement object IDs and extents must align exactly."
            )
        return (np.nan,) * len(object_ids)


class ZeroWithinPositiveExtentMissingObjectMeasurementValueStrategy(
    MissingObjectMeasurementValueStrategy
):
    """Use zero for rows inside the positive label extent and NaN beyond it."""

    value_policy = MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT

    def missing_value(self, request: MissingObjectMeasurementValueRequest) -> float:
        extent = request.positive_label_extent
        if extent is None:
            extent = self.positive_label_extent(request.label_payload)
        if request.object_id <= extent:
            return 0.0
        return np.nan

    def missing_values(
        self,
        *,
        object_ids: Sequence[int],
        label_payload: ObjectLabelValue,
        field_name: str,
        positive_label_extents: Sequence[int | None],
    ) -> tuple[float, ...]:
        del field_name
        if len(object_ids) != len(positive_label_extents):
            raise ValueError(
                "Missing measurement object IDs and extents must align exactly."
            )
        fallback_extent: int | None = None
        values: list[float] = []
        for object_id, positive_label_extent in zip(
            object_ids,
            positive_label_extents,
            strict=True,
        ):
            extent = positive_label_extent
            if extent is None:
                if fallback_extent is None:
                    fallback_extent = self.positive_label_extent(label_payload)
                extent = fallback_extent
            values.append(0.0 if int(object_id) <= extent else np.nan)
        return tuple(values)

    @staticmethod
    def positive_label_extent(label_payload: RuntimeCallableArgument) -> int:
        """Return the largest object ID in an explicit payload declaration."""
        if not isinstance(label_payload, ObjectLabelValue):
            raise TypeError(
                "Missing object-measurement values require an ObjectLabelValue, "
                f"got {type(label_payload).__name__}."
            )
        domain = label_payload.object_label_domain()
        if domain.scope.ids_per_plane:
            raise ValueError(
                "Missing object-measurement values require a projected payload "
                "object-ID domain."
            )
        object_ids = domain.explicit_id_domain()
        if object_ids is None:
            raise ValueError(
                "Missing object-measurement values require an explicit object-ID domain."
            )
        return max(object_ids, default=0)

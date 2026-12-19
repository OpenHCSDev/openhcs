from __future__ import annotations

from collections.abc import Sequence
from enum import Enum

import numpy as np
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.object_measurement_row_keys import (
    ObjectMeasurementAxisKey,
)


class MissingObjectMeasurementValuePolicy(str, Enum):
    """How missing per-object measurement result fields are materialized."""

    NAN = "nan"
    ZERO_WITHIN_POSITIVE_EXTENT = "zero_within_positive_extent"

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

    def missing_value_for(
        self,
        *,
        object_id: int,
        label_payload: RuntimeCallableArgument,
        field_name: str,
        positive_label_extent: int | None = None,
    ) -> float:
        """Return the materialized value for one missing measurement cell."""
        del field_name
        if self is MissingObjectMeasurementValuePolicy.NAN:
            return np.nan
        extent = (
            self.positive_label_extent(label_payload)
            if positive_label_extent is None
            else positive_label_extent
        )
        return 0.0 if int(object_id) <= extent else np.nan

    def missing_values(
        self,
        *,
        object_ids: Sequence[int],
        label_payload: ObjectLabelValue,
        field_name: str,
        positive_label_extents: Sequence[int | None],
    ) -> tuple[float, ...]:
        """Return one field's missing values for every requested object ID."""
        del field_name
        if len(object_ids) != len(positive_label_extents):
            raise ValueError(
                "Missing measurement object IDs and extents must align exactly."
            )
        if self is MissingObjectMeasurementValuePolicy.NAN:
            return (np.nan,) * len(object_ids)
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

    def positive_extent(
        self,
        owner,
        label_payload: ObjectLabelValue,
        axis_key: ObjectMeasurementAxisKey,
    ):
        if self is not MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT:
            return None
        return max(owner.label_ids_for_axis(label_payload=label_payload, axis_key=axis_key), default=0)

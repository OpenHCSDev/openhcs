from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from types import MappingProxyType

import numpy as np

from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    ObjectCoreMeasurementFeature,
    ObjectLocationCoordinateValues,
    object_location_coordinate_arrays,
)
from openhcs.core.object_labels.object_label_storage import (
    object_label_axis_centers,
    object_label_project_plane,
)
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    ObjectLabelDomainScope,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerObjectCoreMeasurementFeature


@dataclass(frozen=True, slots=True)
class ObjectLocationCenterValues:
    """Center coordinate values for one object-label domain."""

    object_ids: tuple[int, ...]
    coordinates: tuple[tuple[CellProfilerObjectCoreMeasurementFeature, np.ndarray], ...]

    def feature_values(
        self,
        object_index: int,
    ) -> tuple[tuple[CellProfilerObjectCoreMeasurementFeature, float], ...]:
        return tuple(
            (feature, float(values[object_index]))
            for feature, values in self.coordinates
        )


@dataclass(frozen=True, slots=True)
class CellProfilerObjectLocationMeasurementRows(ABC):
    """Emit declaration-owned CP locations over an exact object-label domain."""

    label_payload: ObjectLabelValue
    object_name: str
    domain_scope: type[ObjectLabelDomainScope] | None = None

    @abstractmethod
    def coordinate_is_measured(
        self, coordinate: ObjectLocationCoordinateValues
    ) -> bool:
        """Select coordinates emitted by this native measurement producer."""

    def __post_init__(self) -> None:
        declared_scope = self.label_payload.object_label_domain().scope
        if self.domain_scope is not None and self.domain_scope is not declared_scope:
            raise ValueError(
                "ObjectLocationMeasurementRows domain_scope must match the "
                f"object-label declaration; got {self.domain_scope.name!r}, "
                f"expected {declared_scope.name!r}."
            )

    def rows(self) -> MeasurementProjectedColumnarRows:
        object_names: list[str] = []
        object_labels: list[int] = []
        slice_indices: list[int] = []
        feature_names: list[str] = []
        values: list[float] = []
        label_plane_domains = self.label_plane_domains()
        for slice_index, (label_plane, domain) in enumerate(label_plane_domains):
            centers = self.centers_for_plane(
                label_plane,
                domain=domain,
            )
            for object_index, object_label in enumerate(centers.object_ids):
                for feature, value in centers.feature_values(object_index):
                    object_names.append(self.object_name)
                    object_labels.append(object_label)
                    slice_indices.append(slice_index)
                    feature_names.append(feature.value)
                    values.append(value)
        columns = MappingProxyType(
            {
                MeasurementRowAxisField.OBJECT_NAME.value: tuple(object_names),
                MeasurementRowAxisField.OBJECT_LABEL.value: tuple(object_labels),
                MeasurementRowAxisField.SLICE_INDEX.value: tuple(slice_indices),
                MeasurementRowAxisField.FEATURE_NAME.value: tuple(feature_names),
                MeasurementRowValueField.RESULT_VALUE.value: tuple(values),
            }
        )
        return MeasurementProjectedColumnarRows(
            columns,
            fields=(
                FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
                FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
                FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                FieldSpec(MeasurementRowAxisField.FEATURE_NAME.value, str),
                FieldSpec(MeasurementRowValueField.RESULT_VALUE.value, float),
            ),
        )

    def label_plane_domains(self) -> tuple[tuple[object, tuple[int, ...]], ...]:
        domain = self.label_payload.object_label_domain()
        return domain.scope.location_measurement_plane_domains(self, domain)

    def _plane_label_plane_domains(
        self,
        domain: ObjectLabelDomain,
    ) -> tuple[tuple[object, tuple[int, ...]], ...]:
        object_id_domains = domain.declared_object_id_domains
        if not object_id_domains:
            raise ValueError(
                "ObjectLocationMeasurementRows requires one declared object-ID "
                "domain per label plane."
            )
        plane_count = self.label_payload.declared_plane_count()
        if plane_count != len(object_id_domains):
            raise ValueError(
                "ObjectLocationMeasurementRows label-plane cardinality must match "
                f"its declared domains; got {plane_count!r} planes and "
                f"{len(object_id_domains)} domains."
            )
        return tuple(
            (
                object_label_project_plane(
                    self.label_payload.labels,
                    plane_index,
                    plane_count=plane_count,
                ),
                object_ids,
            )
            for plane_index, object_ids in enumerate(object_id_domains)
        )

    def centers_for_plane(
        self,
        label_plane: RuntimeCallableArgument,
        *,
        domain: tuple[int, ...],
    ) -> ObjectLocationCenterValues:
        axis_centers, counts = object_label_axis_centers(
            label_plane,
            domain=domain,
        )
        return ObjectLocationCenterValues(
            object_ids=domain,
            coordinates=tuple(
                (
                    CellProfilerObjectCoreMeasurementFeature[
                        ObjectCoreMeasurementFeature(feature_name).name
                    ],
                    np.asarray(coordinate.values, dtype=np.float64)[
                        np.asarray(domain, dtype=np.int64)
                    ],
                )
                for feature_name, coordinate in object_location_coordinate_arrays(
                    axis_centers,
                    counts,
                )
                if self.coordinate_is_measured(coordinate)
            ),
        )


class ObjectLocationMeasurementRows(CellProfilerObjectLocationMeasurementRows):
    """Native ImageSegmentation coordinates, with zero Z embedding in 2D."""

    def coordinate_is_measured(
        self, coordinate: ObjectLocationCoordinateValues
    ) -> bool:
        return True


class LabelDimensionObjectLocationMeasurementRows(
    CellProfilerObjectLocationMeasurementRows
):
    """Native identify utility coordinates over actual label dimensions."""

    def coordinate_is_measured(
        self, coordinate: ObjectLocationCoordinateValues
    ) -> bool:
        return coordinate.axis_present

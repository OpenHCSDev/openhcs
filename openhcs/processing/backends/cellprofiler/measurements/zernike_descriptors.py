"""Object Zernike descriptor declarations, feature authorities, and columnar rows."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from functools import lru_cache
from types import MappingProxyType

import numpy as np

from openhcs.core.equivalence.measurement_feature_semantics import RuntimeMeasurementIndexedDescriptorEquivalence
from openhcs.core.equivalence.measurement_features import MeasurementFeatureStabilityPolicy
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy
from openhcs.core.equivalence.sparse_numeric_tolerances import (
    ShapeDescriptorSparseNumericTolerance,
    SparseNumericCounterToleranceProfile,
)
from openhcs.core.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
    RuntimeMeasurementIndexedDescriptorDeclaration,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import (
    FieldsStoredColumnsRows,
    MeasurementObjectRowIdentity,
)
from openhcs.interop.cellprofiler.measurement_dialect import CellProfilerEquivalencePolicy
from openhcs.interop.cellprofiler.module_measurement_features import (
    IntensityFeature,
    ShapeDescriptorFeature,
)


class ObjectZernikeDescriptorFeature(str, Enum):
    """CellProfiler object Zernike descriptor families owned by this backend."""

    SHAPE = "Zernike"
    INTENSITY_MAGNITUDE = "RadialDistribution_ZernikeMagnitude"
    INTENSITY_PHASE = "RadialDistribution_ZernikePhase"


@lru_cache(maxsize=None)
def indexed_object_intensity_zernike_feature_name(
    feature: ObjectZernikeDescriptorFeature,
    *,
    source_image_name: str,
    degree: int,
    repetition: int,
) -> str:
    """Return the exact indexed intensity Zernike feature identity."""
    return "{0}_{1}_{2}_{3}".format(
        feature.value,
        source_image_name,
        int(degree),
        int(repetition),
    )


@dataclass(frozen=True, slots=True)
class IndexedObjectZernikeDescriptor:
    """Parsed identity for an indexed CellProfiler object Zernike descriptor."""

    family: ObjectZernikeDescriptorFeature
    degree: int
    repetition: int

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
        *,
        family: ObjectZernikeDescriptorFeature | None = None,
        family_names: Sequence[str] | None = None,
        allow_source_qualified: bool = False,
    ) -> IndexedObjectZernikeDescriptor | None:
        normalized_parts = tuple(
            part
            for part in normalize_runtime_identifier(feature_name).split("_")
            if part
        )
        for candidate_family in (
            (family,) if family is not None else tuple(ObjectZernikeDescriptorFeature)
        ):
            candidate_family_names = (
                tuple(family_names)
                if family_names is not None
                else (candidate_family.value,)
            )
            for family_name in candidate_family_names:
                family_parts = tuple(
                    part
                    for part in normalize_runtime_identifier(family_name).split("_")
                    if part
                )
                family_prefixes = (family_parts, ("".join(family_parts),))
                for family_prefix in family_prefixes:
                    minimum_length = len(family_prefix) + 2
                    if len(normalized_parts) < minimum_length:
                        continue
                    if (
                        len(normalized_parts) != minimum_length
                        and not allow_source_qualified
                    ):
                        continue
                    if normalized_parts[: len(family_prefix)] != family_prefix:
                        continue
                    degree_text, repetition_text = normalized_parts[-2:]
                    if not degree_text.isdecimal() or not repetition_text.isdecimal():
                        continue
                    return cls(
                        family=candidate_family,
                        degree=int(degree_text),
                        repetition=int(repetition_text),
                    )
        return None


class ZernikeDescriptorSparseNumericTolerance(SparseNumericCounterToleranceProfile):
    """Zernike descriptor sparse tolerance owned by CellProfiler Zernike support."""

    profile_key = "cellprofiler_zernike_descriptor"

    @classmethod
    def matches_descriptor(cls, descriptor: object) -> bool:
        """Return whether this profile owns ``descriptor`` tolerance."""
        return isinstance(descriptor, IndexedObjectZernikeDescriptor)

    def tolerance(
        self,
        policy: RuntimeEquivalencePolicy,
        *,
        descriptor: object | None,
    ) -> tuple[float, float, int, float]:
        if not isinstance(descriptor, IndexedObjectZernikeDescriptor):
            raise TypeError(
                "Zernike descriptor sparse tolerance requires "
                "IndexedObjectZernikeDescriptor."
            )
        zernike_policy = CellProfilerEquivalencePolicy.for_policy(policy)
        abs_tolerance = (
            zernike_policy.zernike_descriptor_phase_abs_tolerance
            if descriptor.family is ObjectZernikeDescriptorFeature.INTENSITY_PHASE
            else zernike_policy.zernike_descriptor_magnitude_abs_tolerance
        )
        return (
            abs_tolerance,
            zernike_policy.zernike_descriptor_rel_tolerance,
            policy.object_boundary_jitter_max_unstable_values,
            policy.object_boundary_jitter_max_unstable_fraction,
        )


class ObjectZernikeDescriptorDeclaration(
    RuntimeMeasurementIndexedDescriptorDeclaration,
    RuntimeMeasurementIndexedDescriptorEquivalence,
):
    """Registered parser/render/equivalence declaration for one Zernike family."""

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
    ) -> IndexedObjectZernikeDescriptor | None:
        descriptor = IndexedObjectZernikeDescriptor.from_feature_name(
            feature_name,
            family=cls.descriptor_family(),
            family_names=cls.descriptor_family_names(),
            allow_source_qualified=cls.allows_source_qualified_feature_name(),
        )
        if descriptor is None or descriptor.family is not cls.descriptor_family():
            return None
        return descriptor

    @classmethod
    def feature_name(
        cls,
        descriptor: object,
    ) -> str:
        if not isinstance(descriptor, IndexedObjectZernikeDescriptor):
            raise TypeError(
                f"{cls.__name__}.feature_name requires IndexedObjectZernikeDescriptor."
            )
        if descriptor.family is not cls.descriptor_family():
            raise ValueError(
                f"{cls.__name__} cannot render descriptor family "
                f"{descriptor.family.value!r}."
            )
        return cls._feature_name(descriptor)

    @classmethod
    def indexed_suffix_token_width(
        cls,
        feature_tokens: tuple[str, ...],
    ) -> int | None:
        """Return trailing degree/repetition token width for Zernike descriptors."""
        descriptor = cls.from_feature_name("_".join(feature_tokens))
        if descriptor is None:
            return None
        return 2

    @classmethod
    def allows_source_qualified_feature_name(cls) -> bool:
        """Return whether this descriptor family carries source tokens in names."""
        return False

    @classmethod
    @abstractmethod
    def descriptor_family(cls) -> ObjectZernikeDescriptorFeature:
        """Return the concrete Zernike family this declaration owns."""

    @classmethod
    def descriptor_family_names(cls) -> tuple[str, ...]:
        """Return external feature-family prefixes accepted by this declaration."""
        return (cls.descriptor_family().value,)

    @classmethod
    @abstractmethod
    def _feature_name(
        cls,
        descriptor: IndexedObjectZernikeDescriptor,
    ) -> str:
        """Return the CP feature name for ``descriptor``."""

    @classmethod
    def descriptor_snapshots_comparable(
        cls,
        descriptor: object,
        key: object,
        reference: object,
        candidate: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        if not isinstance(descriptor, IndexedObjectZernikeDescriptor):
            raise TypeError(
                f"{cls.__name__}.descriptor_snapshots_comparable requires "
                "IndexedObjectZernikeDescriptor."
            )
        if descriptor.family is not cls.descriptor_family():
            return False
        return cls._descriptor_snapshots_stable(
            descriptor,
            key,
            reference,
            candidate,
            policy,
        )

    @classmethod
    @abstractmethod
    def _descriptor_snapshots_stable(
        cls,
        descriptor: IndexedObjectZernikeDescriptor,
        key: object,
        reference: object,
        candidate: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        """Return whether the descriptor's supporting facts are stable."""


class ShapeObjectZernikeDescriptorDeclaration(ObjectZernikeDescriptorDeclaration):
    """Shape Zernike descriptor declaration owned by CellProfiler Zernike support."""

    declaration_key = "cellprofiler_shape_zernike"

    @classmethod
    def descriptor_family(cls) -> ObjectZernikeDescriptorFeature:
        return ObjectZernikeDescriptorFeature.SHAPE

    @classmethod
    def _feature_name(
        cls,
        descriptor: IndexedObjectZernikeDescriptor,
    ) -> str:
        return "Zernike_{0}_{1}".format(descriptor.degree, descriptor.repetition)

    @classmethod
    def descriptor_values_equivalent(
        cls,
        descriptor: object,
        key: object,
        left: object,
        right: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        del key
        return ShapeDescriptorSparseNumericTolerance.equivalent(left, right, policy, descriptor=descriptor)

    @classmethod
    def _descriptor_snapshots_stable(
        cls,
        descriptor: IndexedObjectZernikeDescriptor,
        key: object,
        reference: object,
        candidate: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        del descriptor
        if not policy.allow_unstable_shape_descriptors:
            return False
        return MeasurementFeatureStabilityPolicy(
            key,
            reference.measurement_fact_counts,
            candidate.measurement_fact_counts,
            policy,
        ).shape_descriptor_geometry_is_stable()


class ShapeZernikeFeatureAuthority(ShapeDescriptorFeature):
    """Shape-Zernike feature taxonomy owned by CellProfiler Zernike support."""

    @classmethod
    def shape_zernike_feature_name(cls, *, degree: int, repetition: int) -> str:
        """Return one CP shape-Zernike feature name through this authority."""
        return ShapeObjectZernikeDescriptorDeclaration.feature_name(
            IndexedObjectZernikeDescriptor(
                ObjectZernikeDescriptorFeature.SHAPE,
                int(degree),
                int(repetition),
            )
        )

    @classmethod
    def shape_zernike_feature_names(cls, *, max_order: int) -> tuple[str, ...]:
        """Return CP shape-Zernike feature names through this authority."""
        return tuple(
            cls.shape_zernike_feature_name(degree=degree, repetition=repetition)
            for degree in range(int(max_order) + 1)
            for repetition in range(degree % 2, degree + 1, 2)
        )


class ShapeZernikeMeasurementFeature(RuntimeMeasurementFeature):
    """Feature families emitted for CellProfiler shape Zernike descriptors."""

    ZERNIKE = (
        "Zernike",
        (),
        (ShapeZernikeFeatureAuthority,),
        (ShapeObjectZernikeDescriptorDeclaration,),
    )


class IntensityMagnitudeObjectZernikeDescriptorDeclaration(
    ObjectZernikeDescriptorDeclaration
):
    """Intensity Zernike magnitude descriptor declaration."""

    declaration_key = "cellprofiler_intensity_zernike_magnitude"

    @classmethod
    def descriptor_family(cls) -> ObjectZernikeDescriptorFeature:
        return ObjectZernikeDescriptorFeature.INTENSITY_MAGNITUDE

    @classmethod
    def allows_source_qualified_feature_name(cls) -> bool:
        return True

    @classmethod
    def _feature_name(
        cls,
        descriptor: IndexedObjectZernikeDescriptor,
    ) -> str:
        return "{0}_{1}_{2}".format(
            cls.descriptor_family().value,
            descriptor.degree,
            descriptor.repetition,
        )

    @classmethod
    def descriptor_values_equivalent(
        cls,
        descriptor: object,
        key: object,
        left: object,
        right: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        del key
        return ZernikeDescriptorSparseNumericTolerance.equivalent(
            left,
            right,
            policy,
            descriptor=descriptor,
        )

    @classmethod
    def _descriptor_snapshots_stable(
        cls,
        descriptor: IndexedObjectZernikeDescriptor,
        key: object,
        reference: object,
        candidate: object,
        policy: RuntimeEquivalencePolicy,
    ) -> bool:
        del descriptor
        if not CellProfilerEquivalencePolicy.for_policy(
            policy
        ).allow_unstable_zernike_descriptors:
            return False
        return MeasurementFeatureStabilityPolicy(
            key,
            reference.measurement_fact_counts,
            candidate.measurement_fact_counts,
            policy,
        ).object_count_values_stable()


class IntensityPhaseObjectZernikeDescriptorDeclaration(
    IntensityMagnitudeObjectZernikeDescriptorDeclaration
):
    """Intensity Zernike phase descriptor declaration."""

    declaration_key = "cellprofiler_intensity_zernike_phase"

    @classmethod
    def descriptor_family(cls) -> ObjectZernikeDescriptorFeature:
        return ObjectZernikeDescriptorFeature.INTENSITY_PHASE


class IntensityZernikeFeatureAuthority(IntensityFeature):
    """Intensity-Zernike feature taxonomy owned by CellProfiler Zernike support."""


class IntensityZernikeMeasurementFeature(RuntimeMeasurementFeature):
    """Feature families emitted for CellProfiler intensity Zernike descriptors."""

    ZERNIKE_MAGNITUDE = (
        "ZernikeMagnitude",
        (),
        (IntensityZernikeFeatureAuthority,),
        (IntensityMagnitudeObjectZernikeDescriptorDeclaration,),
    )
    ZERNIKE_PHASE = (
        "ZernikePhase",
        (),
        (IntensityZernikeFeatureAuthority,),
        (IntensityPhaseObjectZernikeDescriptorDeclaration,),
    )


@dataclass(kw_only=True)
class SourceImageNameSliceIndexMixin(FieldsStoredColumnsRows):
    """Shared source_image_name, slice_index, _fields declarations."""

    __slots__ = ()

    source_image_name: str
    slice_index: int | None = None
    _fields: tuple[FieldSpec, ...] = field(init=False, repr=False, compare=False)


@dataclass(slots=True, kw_only=True)
class ObjectIntensityZernikeMeasurementColumnarRows(
    SourceImageNameSliceIndexMixin,
    ObjectMeasurementColumnarRows,
):
    """Columnar intensity-Zernike measurement rows."""

    object_ids: Sequence[int]
    zernike_indexes: Sequence[tuple[int, int]]
    magnitudes: object
    phases: object
    include_phase: bool
    phase_zero_extent: int | None = None
    object_row_identity: MeasurementObjectRowIdentity | None = None
    _columns: Mapping[str, Sequence[object]] = field(
        init=False,
        repr=False,
        compare=False,
    )

    @classmethod
    def empty(
        cls,
        *,
        source_image_name: str,
        slice_index: int | None = None,
        object_row_identity: MeasurementObjectRowIdentity | None = None,
    ) -> ObjectIntensityZernikeMeasurementColumnarRows:
        return cls(
            object_ids=(),
            zernike_indexes=(),
            magnitudes=np.zeros((0, 0), dtype=np.float64),
            phases=np.zeros((0, 0), dtype=np.float64),
            include_phase=False,
            source_image_name=source_image_name,
            slice_index=slice_index,
            object_row_identity=object_row_identity,
        )

    def __post_init__(self) -> None:
        object_ids = np.asarray(self.object_ids, dtype=np.int32)
        zernike_indexes = tuple((int(n), int(m)) for n, m in self.zernike_indexes)
        field_columns: list[tuple[FieldSpec, Sequence[object]]] = [
            (FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int), object_ids),
            (
                FieldSpec(MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, str),
                np.full(object_ids.size, self.source_image_name, dtype=object),
            ),
        ]
        if object_ids.size and zernike_indexes:
            magnitude_values = np.asarray(self.magnitudes, dtype=np.float64)
            phase_values = np.asarray(self.phases, dtype=np.float64)
            if self.phase_zero_extent is not None:
                zero_phase_rows = object_ids <= int(self.phase_zero_extent)
                phase_values = phase_values.copy()
                phase_values[
                    zero_phase_rows[:, np.newaxis] & np.isnan(phase_values)
                ] = 0.0
                phase_values[~zero_phase_rows, :] = np.nan
            for index, (degree, repetition) in enumerate(zernike_indexes):
                field_columns.append(
                    (
                        FieldSpec(
                            indexed_object_intensity_zernike_feature_name(
                                ObjectZernikeDescriptorFeature.INTENSITY_MAGNITUDE,
                                source_image_name=self.source_image_name,
                                degree=degree,
                                repetition=repetition,
                            ),
                            float,
                        ),
                        magnitude_values[:, index],
                    )
                )
                if self.include_phase:
                    field_columns.append(
                        (
                            FieldSpec(
                                indexed_object_intensity_zernike_feature_name(
                                    ObjectZernikeDescriptorFeature.INTENSITY_PHASE,
                                    source_image_name=self.source_image_name,
                                    degree=degree,
                                    repetition=repetition,
                                ),
                                float,
                            ),
                            phase_values[:, index],
                        )
                    )
        if self.slice_index is not None:
            field_columns.append(
                (
                    FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                    np.full(object_ids.size, int(self.slice_index), dtype=np.int32),
                )
            )
        self._fields = tuple(field_spec for field_spec, _values in field_columns)
        self._columns = MappingProxyType(
            {field_spec.name: values for field_spec, values in field_columns}
        )
        self.validate_fields()

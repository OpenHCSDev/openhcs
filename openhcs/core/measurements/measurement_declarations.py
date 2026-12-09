"""Leaf-level measurement type declarations with no SCC-member imports.

Extracted from runtime_measurements.py to break the
runtime_measurements ↔ measurement_dialect import cycle.
"""

from __future__ import annotations

from abc import ABC
from collections.abc import Callable, Iterable, Sequence
from enum import Enum
from typing import ClassVar

from openhcs.core.axes.alias_property import AliasProperty
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier


# ---------------------------------------------------------------------------
# MeasurementScope
# ---------------------------------------------------------------------------

class MeasurementScope(str, Enum):
    """Semantic entity scope for measurement rows."""

    def __new__(
        cls,
        value: str,
        requires_subject_name: bool = False,
    ):
        obj = str.__new__(cls, value)
        obj._value_ = value
        obj._requires_subject_name = requires_subject_name
        return obj

    ARTIFACT = ("artifact", False)
    SAMPLE = ("sample", True)
    OBJECT = ("object", True)
    RELATIONSHIP = ("relationship", True)
    RUN = ("run", False)
    requires_subject_name = AliasProperty[bool]("_requires_subject_name")

    @property
    def is_artifact(self) -> bool:
        return self is MeasurementScope.ARTIFACT

    @property
    def is_sample(self) -> bool:
        return self is MeasurementScope.SAMPLE

    @property
    def is_object(self) -> bool:
        return self is MeasurementScope.OBJECT

    @property
    def is_run(self) -> bool:
        return self is MeasurementScope.RUN

    @property
    def is_sample_or_object(self) -> bool:
        return self in (MeasurementScope.SAMPLE, MeasurementScope.OBJECT)

    @property
    def exports_to_cpa_tables(self) -> bool:
        return self in (
            MeasurementScope.SAMPLE,
            MeasurementScope.OBJECT,
            MeasurementScope.RUN,
        )

    def project_cpa_rows(self, scoped: object, row_projection: object) -> object | None:
        if not self.exports_to_cpa_tables:
            return None
        if self is MeasurementScope.RUN:
            return scoped.table.rows
        return row_projection.image_set_numbering.project_measurement_rows(
            scope=scoped.execution_scope,
            table=scoped.table,
        )

    def table_subject_name(self, subject_name: str) -> str:
        if self is MeasurementScope.SAMPLE:
            return MeasurementScope.SAMPLE.value
        return subject_name

    def normalize_row_source_name(
        self,
        row_source_name: str | None,
        subject_name: str,
        unqualified_sample_names: Iterable[str],
    ) -> str | None:
        if self is MeasurementScope.SAMPLE and (
            row_source_name == subject_name
            or row_source_name in unqualified_sample_names
        ):
            return None
        return row_source_name

    def bind_source_subject(
        self,
        subject: object,
        source_name: str,
        build_sample_subject: Callable[[str], object],
    ) -> tuple[object, str | None]:
        if self is MeasurementScope.SAMPLE:
            return build_sample_subject(source_name), None
        return subject, source_name

    def fallback_source_name(self, subject_name: str) -> str | None:
        if self is MeasurementScope.SAMPLE:
            return subject_name
        return None

    def source_image_name(
        self,
        subject_name: str,
        unqualified_sample_names: Iterable[str],
    ) -> str | None:
        """Return concrete source image name for sample subjects, or None otherwise."""
        if self is not MeasurementScope.SAMPLE:
            return None
        if normalize_runtime_identifier(subject_name) in unqualified_sample_names:
            return None
        return subject_name


# ---------------------------------------------------------------------------
# RuntimeMeasurementFeatureRelation family
# ---------------------------------------------------------------------------


# ---------------------------------------------------------------------------
# RuntimeMeasurementFeatureSemanticMarker family
# ---------------------------------------------------------------------------

class RuntimeMeasurementFeatureSemanticMarker(ABC):
    """Nominal marker carried by a runtime measurement feature member."""

    family_qualifier: ClassVar[str | None] = None

    @classmethod
    def matches_feature(cls, feature: RuntimeMeasurementFeature) -> bool:
        """Return whether ``feature`` carries this semantic marker."""
        return any(
            issubclass(marker_type, cls) for marker_type in feature.semantic_markers
        )

    @classmethod
    def qualified_family(cls, feature: RuntimeMeasurementFeature) -> str:
        """Return a marker-qualified feature family name."""
        if cls.family_qualifier is None:
            raise ValueError(f"{cls.__name__} does not declare family_qualifier.")
        return normalize_runtime_identifier(f"{cls.family_qualifier}_{feature.value}")

    @classmethod
    def requires_sparse_boundary_object_count_stability(cls) -> bool:
        """Return whether sparse-boundary comparison is gated by object count."""
        return True


class ObjectCountFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Generic marker for object-count measurement features."""

    family_qualifier = "count"
    measurement_dtype: ClassVar[type[object]] = int


class ObjectGroupInvariantFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Generic marker for object features invariant under invocation grouping."""


class ObjectReferenceFeatureMarker(ObjectGroupInvariantFeatureMarker):
    """Generic marker for measurements whose values reference object identities."""


class ObjectIdentifierFeatureMarker(ObjectReferenceFeatureMarker):
    """Generic marker for an object's own identifier measurement."""

    family_qualifier = "identifier"


class MeasuredObjectAnchorFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Generic marker for features proving that an object row was measured."""

    family_qualifier = "object"


class ObjectLocationFeatureMarker(ObjectGroupInvariantFeatureMarker):
    """Generic marker for object-location measurement features."""

    family_qualifier = "location"


class ObjectIntensityFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Generic marker for object-intensity measurement features."""

    family_qualifier = "intensity"


class ObjectCalculatedFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Generic marker for calculated object measurement features."""

    family_qualifier = "calculated"

    @classmethod
    def requires_sparse_boundary_object_count_stability(cls) -> bool:
        """Calculated object aggregates may gain or lose missing boundary rows."""
        return False


# ---------------------------------------------------------------------------
# RuntimeMeasurementRowIdentityContract
# ---------------------------------------------------------------------------


class MeasurementStatistic(str, Enum):
    """Canonical runtime measurement statistic labels."""

    VALUE = "value"
    COUNT = "count"
    MEAN = "mean"

    @classmethod
    def is_value_label(cls, statistic: str) -> bool:
        return statistic == cls.VALUE.value

    @classmethod
    def is_count_prefix(cls, parts: Sequence[str]) -> bool:
        return len(parts) >= 2 and parts[0] == cls.COUNT.value

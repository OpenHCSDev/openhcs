"""Typed CellProfiler measurement-name compatibility over core runtime queries."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from arraypipe.measurements.runtime_measurements import RuntimeMeasurementFeatureDeclaration
from arraypipe.object_labels.runtime_relationships import DirectParentReferenceFeatureMarker


from python_introspect import declared_public_names


@dataclass(frozen=True, slots=True)
class DirectParentReferenceMeasurementFeature:
    """Nominal identity encoded by a ``Parent_<object>`` measurement name."""

    parent_object_name: str

    def __post_init__(self) -> None:
        if not self.parent_object_name:
            raise ValueError("Direct parent-reference object name cannot be empty.")


class DirectParentReferenceFeatureDeclaration(RuntimeMeasurementFeatureDeclaration):
    """Parse and render direct parent references at their row-production owner."""

    declaration_key = "direct_parent_reference"
    semantic_marker_types = (DirectParentReferenceFeatureMarker,)
    prefix = "Parent_"

    @classmethod
    def from_feature_name(
        cls,
        feature_name: str,
    ) -> DirectParentReferenceMeasurementFeature | None:
        if not feature_name.startswith(cls.prefix):
            return None
        parent_object_name = feature_name[len(cls.prefix) :]
        if not parent_object_name:
            return None
        return DirectParentReferenceMeasurementFeature(parent_object_name)

    @classmethod
    def feature_name(cls, identity: object) -> str:
        if not isinstance(identity, DirectParentReferenceMeasurementFeature):
            raise TypeError(
                f"{cls.__name__}.feature_name requires "
                "DirectParentReferenceMeasurementFeature."
            )
        return f"{cls.prefix}{identity.parent_object_name}"


class ChildCountFeatureDeclaration(RuntimeMeasurementFeatureDeclaration):
    """Own the child-name grammar shared by export readers and CP producers."""

    declaration_key = "child_count_reference"
    prefix = "Children_"
    suffix = "_Count"

    @classmethod
    def from_feature_name(cls, feature_name: str) -> str | None:
        if not feature_name.startswith(cls.prefix) or not feature_name.endswith(
            cls.suffix
        ):
            return None
        name = feature_name[len(cls.prefix) : -len(cls.suffix)].strip()
        return name or None

    @classmethod
    def feature_name(cls, identity: str) -> str:
        name = identity.strip()
        if not name:
            raise ValueError(
                "Child-count feature requires a non-empty child object name."
            )
        return f"{cls.prefix}{name}{cls.suffix}"



_OBJECT_COUNT_PREFIX = "Count_"


class CellProfilerMeasurementFeatureKind(Enum):
    """CellProfiler measurement-name conventions."""

    OBJECT_COUNT = ("object_count", False)
    CHILD_COUNT = ("child_count", True)
    OTHER = ("other", True)

    def __init__(self, kind_name: str, needs_prior_measurement_rows: bool) -> None:
        self.kind_name = kind_name
        self.needs_prior_measurement_rows = needs_prior_measurement_rows

    def object_name_in(self, feature_name: str) -> str | None:
        """Return the object name ``feature_name`` targets in this convention."""
        if self is CellProfilerMeasurementFeatureKind.OBJECT_COUNT:
            if not feature_name.startswith(_OBJECT_COUNT_PREFIX):
                return None
            return feature_name[len(_OBJECT_COUNT_PREFIX) :].strip() or None
        if self is CellProfilerMeasurementFeatureKind.CHILD_COUNT:
            return ChildCountFeatureDeclaration.from_feature_name(feature_name)
        return None

    def feature(self, object_name: str) -> CellProfilerMeasurementFeature:
        """Return the feature this convention names for ``object_name``."""
        if self is CellProfilerMeasurementFeatureKind.OBJECT_COUNT:
            normalized = object_name.strip()
            if not normalized:
                raise ValueError("Object-count feature requires a non-empty object name.")
            return CellProfilerMeasurementFeature(
                name=f"{_OBJECT_COUNT_PREFIX}{normalized}",
                kind=self,
                object_name=normalized,
            )
        if self is CellProfilerMeasurementFeatureKind.CHILD_COUNT:
            return CellProfilerMeasurementFeature(
                name=ChildCountFeatureDeclaration.feature_name(object_name),
                kind=self,
                object_name=object_name.strip(),
            )
        raise TypeError(f"{self.name} does not name features after object sets.")

    def answer_needs_prior_measurement_rows(self, feature_name: str) -> tuple[str, ...]:
        """Answer whether ``feature_name`` requires prior measurement rows."""
        if not self.needs_prior_measurement_rows:
            return ()
        return (feature_name,)


@dataclass(frozen=True, slots=True)
class CellProfilerMeasurementFeature:
    """Structured view of one CellProfiler measurement feature name."""

    name: str
    kind: CellProfilerMeasurementFeatureKind
    object_name: str | None = None

    @classmethod
    def parse(cls, feature_name: str) -> CellProfilerMeasurementFeature | None:
        """Parse a CellProfiler feature name into its convention and object."""
        normalized = feature_name.strip()
        if not normalized:
            return None
        for kind in CellProfilerMeasurementFeatureKind:
            object_name = kind.object_name_in(normalized)
            if object_name is not None:
                return cls(normalized, kind, object_name)
        return cls(normalized, CellProfilerMeasurementFeatureKind.OTHER)

    @classmethod
    def child_count_object_names(
        cls,
        feature_names: tuple[object, ...],
    ) -> tuple[str, ...]:
        """Return ordered unique child object names referenced by count features."""
        child_names = (
            CellProfilerMeasurementFeatureKind.CHILD_COUNT.object_name_in(
                str(feature_name).strip()
            )
            for feature_name in feature_names
        )
        return tuple(dict.fromkeys(name for name in child_names if name is not None))

    def for_feature_prior_measurement_lineage_refs(self):
        """Handle feature presence for PriorMeasurementArtifactInputModule.prior_measurement_lineage_refs."""
        if self.object_name is not None:
            yield self.object_name


def count_feature_object_name(feature_name: str) -> str | None:
    """Return the object-set name encoded by a CellProfiler Count_* feature."""
    return CellProfilerMeasurementFeatureKind.OBJECT_COUNT.object_name_in(
        feature_name.strip()
    )


def child_count_feature_child_name(feature_name: str) -> str | None:
    """Return the child object name encoded by Children_<object>_Count."""
    return CellProfilerMeasurementFeatureKind.CHILD_COUNT.object_name_in(
        feature_name.strip()
    )


__all__ = declared_public_names(
    globals(),
    extra_names=("measurement_values_for_feature",),
)

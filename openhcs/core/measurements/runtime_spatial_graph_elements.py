from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field

import numpy as np

SpatialGraphFeatureValue = str | int | float | bool | None


SpatialCoordinate = tuple[float, ...]


def _validated_coordinates(
    value: Sequence[Sequence[float]] | np.ndarray,
    *,
    subject: str,
) -> np.ndarray:
    """Return an immutable finite N-dimensional coordinate matrix."""

    coordinates = np.array(value, dtype=float, copy=True)
    if coordinates.ndim != 2 or coordinates.shape[1] not in (2, 3):
        raise ValueError(
            f"{subject} must be an N x 2 or N x 3 array, got {coordinates.shape!r}."
        )
    if len(coordinates) < 2:
        raise ValueError(f"{subject} must contain at least two points.")
    if not np.all(np.isfinite(coordinates)):
        raise ValueError(f"{subject} must contain only finite values.")
    coordinates.setflags(write=False)
    return coordinates


def _validated_features(
    features: Sequence[tuple[str, SpatialGraphFeatureValue]],
    *,
    subject: str,
) -> tuple[tuple[str, SpatialGraphFeatureValue], ...]:
    normalized = tuple((str(name), value) for name, value in features)
    feature_names = tuple(name for name, _value in normalized)
    if any(not name for name in feature_names):
        raise ValueError(f"{subject} feature names cannot be empty.")
    if len(set(feature_names)) != len(feature_names):
        raise ValueError(f"{subject} feature names must be unique.")
    return normalized


@dataclass(frozen=True, slots=True)
class SpatialGraphNode:
    """One topology node with features and radius in its graph's analysis unit."""

    node_id: int
    coordinates: SpatialCoordinate
    radius: float = 1.0
    features: tuple[tuple[str, SpatialGraphFeatureValue], ...] = ()

    def __post_init__(self) -> None:
        if self.node_id <= 0:
            raise ValueError("SpatialGraphNode.node_id must be positive.")
        coordinates = tuple(float(value) for value in self.coordinates)
        if len(coordinates) not in (2, 3):
            raise ValueError(
                "SpatialGraphNode.coordinates must contain two or three values."
            )
        if not np.all(np.isfinite(coordinates)):
            raise ValueError("SpatialGraphNode.coordinates must be finite.")
        radius = float(self.radius)
        if not np.isfinite(radius) or radius <= 0:
            raise ValueError("SpatialGraphNode.radius must be finite and positive.")
        object.__setattr__(self, "coordinates", coordinates)
        object.__setattr__(self, "radius", radius)
        object.__setattr__(
            self,
            "features",
            _validated_features(self.features, subject=type(self).__name__),
        )

    @classmethod
    def from_features(
        cls,
        *,
        node_id: int,
        coordinates: Sequence[float],
        radius: float = 1.0,
        features: Mapping[str, SpatialGraphFeatureValue],
    ) -> SpatialGraphNode:
        """Build a node while preserving declared feature order."""

        return cls(
            node_id=node_id,
            coordinates=tuple(coordinates),
            radius=radius,
            features=tuple(features.items()),
        )

    def feature_mapping(self) -> dict[str, SpatialGraphFeatureValue]:
        """Return scalar node features for interchange projections."""

        return dict(self.features)


@dataclass(frozen=True, slots=True)
class SpatialGraphEdge:
    """One directed edge whose path begins and ends at its referenced nodes."""

    edge_id: int
    source: SpatialGraphNode
    target: SpatialGraphNode
    coordinates: np.ndarray = field(compare=False, repr=False)
    features: tuple[tuple[str, SpatialGraphFeatureValue], ...] = ()

    def __post_init__(self) -> None:
        if self.edge_id <= 0:
            raise ValueError("SpatialGraphEdge.edge_id must be positive.")
        if self.source is self.target:
            raise ValueError("SpatialGraphEdge cannot connect a node to itself.")
        coordinates = _validated_coordinates(
            self.coordinates,
            subject="SpatialGraphEdge.coordinates",
        )
        if (
            len(self.source.coordinates) != coordinates.shape[1]
            or len(self.target.coordinates) != coordinates.shape[1]
        ):
            raise ValueError(
                "SpatialGraphEdge path dimensionality must match both endpoint nodes."
            )
        if not np.allclose(coordinates[0], self.source.coordinates):
            raise ValueError(
                "SpatialGraphEdge.coordinates must begin at source.coordinates."
            )
        if not np.allclose(coordinates[-1], self.target.coordinates):
            raise ValueError(
                "SpatialGraphEdge.coordinates must end at target.coordinates."
            )
        object.__setattr__(self, "coordinates", coordinates)
        object.__setattr__(
            self,
            "features",
            _validated_features(self.features, subject=type(self).__name__),
        )

    @property
    def source_node_id(self) -> int:
        """Return the referenced source node identity."""

        return self.source.node_id

    @property
    def target_node_id(self) -> int:
        """Return the referenced target node identity."""

        return self.target.node_id

    @classmethod
    def from_features(
        cls,
        *,
        edge_id: int,
        source: SpatialGraphNode,
        target: SpatialGraphNode,
        coordinates: Sequence[Sequence[float]] | np.ndarray,
        features: Mapping[str, SpatialGraphFeatureValue],
    ) -> SpatialGraphEdge:
        """Build an edge while preserving declared feature order."""

        return cls(
            edge_id=edge_id,
            source=source,
            target=target,
            coordinates=np.asarray(coordinates),
            features=tuple(features.items()),
        )

    def feature_mapping(self) -> dict[str, SpatialGraphFeatureValue]:
        """Return scalar edge features for table and transport projection."""

        return dict(self.features)

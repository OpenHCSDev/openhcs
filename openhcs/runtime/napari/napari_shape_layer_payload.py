from __future__ import annotations

import colorsys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.artifacts.payload_relations import ObjectArtifactSubjectBinding
from arraypipe.runtime.viewer.viewer_layer_projection import ViewerLayerAxisProjection
from napari.layers.shapes._shapes_constants import ShapeType
from zmqruntime.viewer_protocol import ViewerWireField

from arraypipe.payload.roi_source_metadata import ROIArchiveSourceMetadata
from openhcs.runtime.napari.napari_aggregate_axis_bindings import NapariAggregateAxisBindingSet
from openhcs.runtime.napari.napari_axis_presentation import NapariAxisPresentation
from openhcs.runtime.napari.napari_streaming_handlers import (
    NapariStreamLayerItem,
    ShapePayloadMap,
    ShapePayloadValue,
)


class VisualMetadataField(str, Enum):
    """Optional visual metadata fields attached to Napari shape payloads."""

    CENTROID = "centroid"
    LABEL = "label"
    AREA = "area"
    COMPONENT = "component"


class NapariShapeLabels:
    """Own validation and allocation of streamed ROI object identities."""

    MAX_LABEL: ClassVar[int] = int(np.iinfo(np.uint32).max)

    @staticmethod
    def declared_label(shape_dict: ShapePayloadMap) -> int | None:
        metadata = shape_dict.get(ViewerWireField.METADATA.value)
        if not isinstance(metadata, Mapping):
            return None
        label = metadata.get(VisualMetadataField.LABEL.value)
        if isinstance(label, np.integer):
            label = int(label)
        if isinstance(label, bool) or not isinstance(label, int):
            return None
        if label <= 0:
            raise ValueError(
                "Napari ROI shape metadata label must be a positive integer, "
                f"got {label!r}."
            )
        if label > NapariShapeLabels.MAX_LABEL:
            raise ValueError(
                "Napari ROI shape metadata label exceeds the uint32 ROI-label "
                f"domain: {label!r}."
            )
        return label

    @classmethod
    def declared_labels(
        cls,
        layer_items: Sequence[NapariStreamLayerItem],
    ) -> set[int]:
        return {
            label_id
            for item in layer_items
            for shape_dict in item.data
            if (label_id := cls.declared_label(shape_dict)) is not None
        }


@dataclass(slots=True)
class NapariShapeLabelAllocator:
    """Allocate stable fallback identities without colliding with declared labels."""

    reserved_labels: set[int]
    next_fallback_label: int = 1

    @classmethod
    def for_items(
        cls,
        layer_items: Sequence[NapariStreamLayerItem],
    ) -> NapariShapeLabelAllocator:
        return cls(NapariShapeLabels.declared_labels(layer_items))

    def label_for(self, shape_dict: ShapePayloadMap) -> int:
        declared_label = NapariShapeLabels.declared_label(shape_dict)
        if declared_label is not None:
            return declared_label
        while self.next_fallback_label in self.reserved_labels:
            self.next_fallback_label += 1
        label = self.next_fallback_label
        self.next_fallback_label += 1
        return label


@dataclass(slots=True)
class NapariShapeFeatureColumns:
    """Accumulate native feature columns without materializing row mirrors."""

    values: dict[str, list[object]] = field(default_factory=dict)
    row_count: int = 0

    def append(
        self,
        metadata: Mapping[str, ShapePayloadValue],
        *,
        label: int,
        path: str,
        element_identity: str,
    ) -> None:
        """Append one metadata row while preserving first-seen column order."""

        for column_values in self.values.values():
            column_values.append(None)
        for name, value in ROIArchiveSourceMetadata.feature_metadata(metadata).items():
            if name in (
                ObjectArtifactSubjectBinding.SUBJECT_FEATURE,
                ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE,
            ):
                continue
            self._set_last(str(name), NapariShapeLayerPayload._feature_value(value))
        self._set_last(VisualMetadataField.LABEL.value, label)
        self._set_last(ViewerWireField.PATH.value, path)
        self._set_last(NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE, element_identity)
        self.row_count += 1

    def _set_last(self, name: str, value: object) -> None:
        if name not in self.values:
            self.values[name] = [None] * self.row_count + [value]
            return
        self.values[name][-1] = value


@dataclass(frozen=True)
class NapariShapeColorProjection:
    """One authoritative label-to-color projection for a Shapes payload."""

    cycle: list[tuple[float, float, float, float]]
    member_colors: list[tuple[float, float, float, float]]

    @classmethod
    def from_labels(
        cls,
        labels: Sequence[object],
    ) -> NapariShapeColorProjection:
        """Build the cycle and member projection in one label-domain pass."""

        label_order = tuple(dict.fromkeys(labels))
        golden_ratio_conjugate = 0.618033988749895
        cycle = [
            (
                *colorsys.hsv_to_rgb(
                    (int(label) * golden_ratio_conjugate) % 1.0,
                    0.78,
                    1.0,
                ),
                1.0,
            )
            for label in label_order
        ]
        colors_by_label = dict(zip(label_order, cycle))
        return cls(
            cycle=cycle,
            member_colors=[colors_by_label[label] for label in labels],
        )


@dataclass(frozen=True)
class NapariShapeLayerPayload:
    """Native N-D Napari Shapes data assembled from streamed ROI payloads."""

    data: list[np.ndarray]
    shape_types: list[ShapeType]
    features: dict[str, list[object]]
    ndim: int
    result_metadata: dict[str, object] = field(default_factory=dict)

    @property
    def color_projection(self) -> NapariShapeColorProjection:
        """Project the payload's authoritative labels to one color domain."""

        labels = self.features.get(VisualMetadataField.LABEL.value, ())
        return NapariShapeColorProjection.from_labels(labels)

    def chunks(
        self,
        *,
        max_shape_count: int,
        max_vertex_count: int,
    ) -> tuple[NapariShapeLayerPayload, ...]:
        """Partition members in order into bounded native Shapes work units."""

        if max_shape_count <= 0 or max_vertex_count <= 0:
            raise ValueError("Napari Shapes chunk limits must be positive.")
        if not self.data:
            return (self,)

        bounds: list[tuple[int, int]] = []
        start = 0
        vertex_count = 0
        for index, coordinates in enumerate(self.data):
            member_vertex_count = max(1, len(coordinates))
            shape_limit_reached = index - start >= max_shape_count
            vertex_limit_reached = (
                index > start and vertex_count + member_vertex_count > max_vertex_count
            )
            if shape_limit_reached or vertex_limit_reached:
                bounds.append((start, index))
                start = index
                vertex_count = 0
            vertex_count += member_vertex_count
        bounds.append((start, len(self.data)))
        return tuple(self._slice(start, stop) for start, stop in bounds)

    def _slice(self, start: int, stop: int) -> NapariShapeLayerPayload:
        result_metadata = dict(self.result_metadata)
        subject_ids = result_metadata.get(
            ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE
        )
        if isinstance(subject_ids, tuple):
            result_metadata[ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE] = (
                subject_ids[start:stop]
            )
        return NapariShapeLayerPayload(
            data=self.data[start:stop],
            shape_types=self.shape_types[start:stop],
            features={
                name: values[start:stop] for name, values in self.features.items()
            },
            ndim=self.ndim,
            result_metadata=result_metadata,
        )

    def align_display_axes(
        self,
        presentation: NapariAxisPresentation,
    ) -> NapariShapeLayerPayload:
        """Project every ROI into the viewer's declaration-owned axis slots."""

        return NapariShapeLayerPayload(
            data=[
                presentation.align_coordinates(coordinates) for coordinates in self.data
            ],
            shape_types=self.shape_types,
            features=self.features,
            ndim=len(presentation.display_axis_components) + 2,
            result_metadata=self.result_metadata,
        )

    @classmethod
    def build(
        cls,
        *,
        layer_items: Sequence[NapariStreamLayerItem],
        axis_projection: ViewerLayerAxisProjection,
        aggregate_axis_bindings: NapariAggregateAxisBindingSet | None = None,
    ) -> NapariShapeLayerPayload:
        if aggregate_axis_bindings is None:
            aggregate_axis_bindings = NapariAggregateAxisBindingSet()

        shape_data: list[np.ndarray] = []
        shape_types: list[ShapeType] = []
        feature_columns = NapariShapeFeatureColumns()
        object_subject_tokens: list[object] = []
        object_subject_ids: list[object] = []
        subject_metadata_member_count = 0
        label_allocator = NapariShapeLabelAllocator.for_items(layer_items)

        for item in layer_items:
            if not isinstance(item.data, Sequence) or isinstance(
                item.data,
                (str, bytes),
            ):
                raise TypeError(
                    "Napari SHAPES payload data must be a sequence of shape mappings."
                )
            for member_index, shape_dict in enumerate(item.data):
                if not isinstance(shape_dict, Mapping):
                    raise TypeError(
                        "Napari SHAPES payload entries must be shape mappings."
                    )
                shape_type_value = shape_dict.get(ViewerWireField.TYPE.value)
                if not isinstance(shape_type_value, str) or not shape_type_value:
                    raise TypeError(
                        "Napari SHAPES payload type must be a non-empty string."
                    )
                shape_type = ShapeType(shape_type_value)
                coordinates = np.asarray(shape_dict["coordinates"], dtype=float)
                if coordinates.ndim != 2 or coordinates.shape[1] != 2:
                    raise ValueError(
                        "Napari streamed ROI coordinates must be an Nx2 YX array, "
                        f"got shape {coordinates.shape!r}."
                    )
                components = aggregate_axis_bindings.for_item(
                    item
                ).shape_component_values(
                    shape_dict,
                )
                indices = axis_projection.coordinate_index(
                    components,
                    context="Napari shape item",
                )
                if indices:
                    prefix = np.broadcast_to(
                        np.asarray(indices, dtype=float),
                        (len(coordinates), len(indices)),
                    )
                    coordinates = np.concatenate((prefix, coordinates), axis=1)

                metadata = shape_dict.get(ViewerWireField.METADATA.value, {})
                if not isinstance(metadata, Mapping):
                    raise TypeError("Napari SHAPES payload metadata must be a mapping.")
                subject_token = metadata.get(
                    ObjectArtifactSubjectBinding.SUBJECT_FEATURE
                )
                subject_id = metadata.get(
                    ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE
                )
                if subject_token is not None or subject_id is not None:
                    if subject_token is None or subject_id is None:
                        raise ValueError(
                            "OpenHCS ROI subject metadata requires both subject and ID."
                        )
                    subject_metadata_member_count += 1
                    object_subject_tokens.append(cls._feature_value(subject_token))
                    object_subject_ids.append(cls._feature_value(subject_id))
                feature_columns.append(
                    metadata,
                    label=label_allocator.label_for(shape_dict),
                    path=item.address.path,
                    element_identity=item.element_identity(member_index),
                )

                shape_data.append(coordinates)
                shape_types.append(shape_type)
        result_metadata: dict[str, object] = {}
        if subject_metadata_member_count:
            if subject_metadata_member_count != len(shape_data):
                raise ValueError(
                    "One Napari result layer cannot mix subject-bound and unbound ROIs."
                )
            subject_tokens = tuple(dict.fromkeys(object_subject_tokens))
            if len(subject_tokens) != 1:
                raise ValueError(
                    "One Napari result layer cannot mix multiple object subjects."
                )
            result_metadata = {
                ObjectArtifactSubjectBinding.SUBJECT_FEATURE: subject_tokens[0],
                ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE: tuple(
                    object_subject_ids
                ),
            }
        return cls(
            data=shape_data,
            shape_types=shape_types,
            features=feature_columns.values,
            ndim=len(axis_projection.projected_axis_components) + 2,
            result_metadata=result_metadata,
        )

    @staticmethod
    def _feature_value(value: object) -> object:
        """Keep Napari feature columns scalar while retaining metadata detail."""

        if isinstance(value, np.generic):
            return value.item()
        if value is None or isinstance(value, (str, int, float, bool)):
            return value
        return repr(value)

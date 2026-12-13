from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping
from contextlib import ExitStack
from dataclasses import dataclass, field
from numbers import Integral
from types import MappingProxyType
from typing import Sequence, cast

import numpy as np
from arraypipe.artifacts.payload_relations import ObjectArtifactSubjectBinding
from arraypipe.runtime.viewer.viewer_controls import FeatureSelectionFields
from qtpy.QtWidgets import QDockWidget

from openhcs.napari_roi_manager import QRoiManager
from openhcs.runtime.napari.napari_streaming_handlers import (
    NapariLayerHandle,
    NapariShapesLayerHandle,
)

try:
    import napari
except ImportError:
    napari = None


_DEFAULT_RESULT_SELECTION_HIGHLIGHT_THICKNESS = 4


_NAPARI_STOCK_HIGHLIGHT_COLOR = (0.0, 0.6, 1.0, 1.0)


_DEFAULT_RESULT_SELECTION_HIGHLIGHT_COLOR = (1.0, 0.82, 0.0, 1.0)


@dataclass(frozen=True)
class NapariResultSelectionSurface:
    """One native mount and the event subscriptions owned by that mount."""

    dock: QDockWidget
    manager: QRoiManager
    subscriptions: ExitStack = field(default_factory=ExitStack, init=False, repr=False, compare=False)

    def connect_event(self, emitter, callback: Callable) -> None:
        """Keep each non-Qt event connection within this mount's lifetime."""

        emitter.connect(callback)
        self.subscriptions.callback(emitter.disconnect, callback)

    def release(self) -> None:
        """Disconnect observers before disposing their native presentation."""

        self.subscriptions.close()


@dataclass(frozen=True)
class NapariResultElementSelectionState(FeatureSelectionFields):
    """Observed native feature-row selection for one mounted Napari layer."""

    supported: bool


@dataclass(frozen=True)
class NapariResultSelectionGroupBinding:
    """Bind native feature rows to one declared cross-layer object subject."""

    subject_token: object
    id_feature: str

    def __post_init__(self) -> None:
        if not self.id_feature:
            raise ValueError(
                "NapariResultSelectionGroupBinding.id_feature cannot be empty."
            )


@dataclass(frozen=True)
class NapariResultSelectionGroupState:
    """One object subject represented by one or more native feature rows."""

    subject_token: object
    subject_id: object
    member_indices: tuple[int, ...]


@dataclass(frozen=True)
class NapariResultSelectionGroupIndex:
    """Runtime-derived member lookup for one declared object subject."""

    binding: NapariResultSelectionGroupBinding
    subject_ids_by_index: tuple[Hashable, ...]
    member_indices_by_subject_id: Mapping[Hashable, tuple[int, ...]]

    def state(self, data_index: int) -> NapariResultSelectionGroupState:
        """Resolve one feature row without rescanning mounted layer features."""

        if data_index < 0 or data_index >= len(self.subject_ids_by_index):
            raise ValueError(
                f"Result group data index {data_index} is outside "
                f"{len(self.subject_ids_by_index)} row(s)."
            )
        subject_id = self.subject_ids_by_index[data_index]
        return NapariResultSelectionGroupState(
            subject_token=self.binding.subject_token,
            subject_id=subject_id,
            member_indices=self.member_indices_by_subject_id[subject_id],
        )

    def members_for(self, subject_id: object) -> tuple[int, ...]:
        """Return members for one compatible cross-layer subject identifier."""

        if not isinstance(subject_id, Hashable):
            return ()
        return self.member_indices_by_subject_id.get(subject_id, ())


class NapariResultSelectionGroups:
    """Resolve object-owned ROI groups from framework-declared feature metadata."""

    @staticmethod
    def feature_values(
        layer: NapariLayerHandle,
        feature_name: str,
    ) -> tuple[object, ...] | None:
        try:
            values = cast(Mapping[str, Sequence[object]], layer.features)[feature_name]
        except (KeyError, TypeError):
            metadata = cast(NapariShapesLayerHandle, layer).metadata
            metadata_values = metadata.get(feature_name)
            if (
                metadata_values is None
                or isinstance(metadata_values, (str, bytes))
                or not isinstance(metadata_values, Sequence)
            ):
                return None
            values = metadata_values
        return tuple(
            value.item() if isinstance(value, np.generic) else value for value in values
        )

    @classmethod
    def declared_binding(
        cls,
        layer: NapariLayerHandle,
    ) -> NapariResultSelectionGroupBinding | None:
        layer_metadata = cast(NapariShapesLayerHandle, layer).metadata
        metadata_subject = layer_metadata.get(
            ObjectArtifactSubjectBinding.SUBJECT_FEATURE
        )
        metadata_ids = cls.feature_values(
            layer,
            ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE,
        )
        if metadata_subject is not None or metadata_ids is not None:
            if metadata_subject is None or metadata_ids is None:
                raise ValueError(
                    "OpenHCS result layer metadata requires both subject and ID values."
                )
            if len(metadata_ids) != len(layer.features):
                raise ValueError(
                    "OpenHCS result layer subject IDs do not align with feature rows."
                )
            return NapariResultSelectionGroupBinding(
                subject_token=metadata_subject,
                id_feature=ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE,
            )

        return None

    @classmethod
    def index(
        cls,
        layer: NapariLayerHandle,
        binding: NapariResultSelectionGroupBinding,
    ) -> NapariResultSelectionGroupIndex:
        """Derive the immutable row-to-subject lookup when a layer is mounted."""

        values = cls.feature_values(layer, binding.id_feature)
        if values is None:
            raise ValueError(
                f"Bound result group feature {binding.id_feature!r} is absent."
            )
        members_by_subject_id: dict[Hashable, list[int]] = {}
        subject_ids: list[Hashable] = []
        for data_index, subject_id in enumerate(values):
            if not isinstance(subject_id, Hashable):
                raise TypeError(
                    "OpenHCS result group subject IDs must be hashable; "
                    f"row {data_index} carried {type(subject_id).__name__}."
                )
            subject_ids.append(subject_id)
            members_by_subject_id.setdefault(subject_id, []).append(data_index)
        return NapariResultSelectionGroupIndex(
            binding=binding,
            subject_ids_by_index=tuple(subject_ids),
            member_indices_by_subject_id=MappingProxyType(
                {
                    subject_id: tuple(indices)
                    for subject_id, indices in members_by_subject_id.items()
                }
            ),
        )


class NapariResultElementSelections:
    """Own native feature-row selection without layer-kind or assay dispatch."""

    @classmethod
    def state(
        cls,
        layer: NapariLayerHandle | None,
    ) -> NapariResultElementSelectionState:
        if layer is None:
            return NapariResultElementSelectionState(supported=False)
        selectable_layer = cast(NapariShapesLayerHandle, layer)
        try:
            feature_row_count = len(selectable_layer.features)
            native_selected_data = tuple(selectable_layer.selected_data)
        except AttributeError:
            return NapariResultElementSelectionState(supported=False)
        if feature_row_count < 0:
            raise ValueError("Napari feature row count must be nonnegative.")
        selected_data_indices: list[int] = []
        for index in native_selected_data:
            if isinstance(index, bool) or not isinstance(index, Integral) or index < 0:
                raise TypeError(
                    "Napari selected_data must contain nonnegative integer indices."
                )
            selected_data_indices.append(int(index))
        return NapariResultElementSelectionState(
            supported=True,
            feature_row_count=feature_row_count,
            selected_data_indices=tuple(sorted(selected_data_indices)),
        )

    @classmethod
    def require_data_index(
        cls,
        layer: NapariLayerHandle,
        data_index: int,
    ) -> NapariResultElementSelectionState:
        state = cls.state(layer)
        if not state.supported:
            raise ValueError(
                "Target layer does not support native feature-bearing data selection."
            )
        if data_index >= state.feature_row_count:
            raise ValueError(
                f"Viewer data_index {data_index} is outside "
                f"{state.feature_row_count} populated feature row(s)."
            )
        return state

    @classmethod
    def select(
        cls,
        layer: NapariLayerHandle,
        data_index: int,
    ) -> NapariResultElementSelectionState:
        return cls.select_indices(layer, (data_index,))

    @classmethod
    def select_indices(
        cls,
        layer: NapariLayerHandle,
        data_indices: Iterable[int],
    ) -> NapariResultElementSelectionState:
        """Select one exact, validated set of native feature rows."""

        indices = tuple(sorted(set(data_indices)))
        for data_index in indices:
            if isinstance(data_index, bool) or not isinstance(data_index, Integral):
                raise TypeError("Napari result selection indices must be integers.")
            cls.require_data_index(layer, int(data_index))
        selectable_layer = cast(NapariShapesLayerHandle, layer)
        selectable_layer.selected_data = set(indices)
        observed = cls.state(layer)
        if observed.selected_data_indices != indices:
            raise RuntimeError(
                "Napari did not retain the requested native data selection."
            )
        return observed

    @classmethod
    def displayed_indices(
        cls,
        layer: NapariLayerHandle,
        data_indices: Iterable[int],
    ) -> tuple[int, ...]:
        """Project a logical subject onto Napari's actual current slice.

        Subject membership does not imply native displayed geometry. In
        particular, Shapes cannot construct a multi-member interaction box
        when none of its selected members has displayed vertices.
        """
        indices = tuple(sorted(set(data_indices)))
        for data_index in indices:
            cls.require_data_index(layer, data_index)
        native_layer = cast(napari.layers.Shapes | napari.layers.Points, layer)
        displayed = set(native_layer._view_indices)
        return tuple(index for index in indices if index in displayed)

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import _MISSING_TYPE, MISSING, dataclass, field, replace
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.materialization.options import SourceOptions
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    _materialization_sequence,
)
from openhcs.core.payload.runtime_array_values import runtime_array_operand
from openhcs.core.payload.runtime_image_values import as_runtime_value
from openhcs.core.payload.runtime_projection_source_identity import (
    OptionalSourceIdentity,
    RuntimeProjectionSourceIdentityRequest,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeProjectedPayloadItem


class MaterializationSourceProjection(ABC, metaclass=AutoRegisterMeta):
    """Projection strategy for writer source options."""

    __registry_key__ = "source_type"
    __skip_if_no_key__ = True
    source_type: ClassVar[type | None] = None
    __registry__: ClassVar[dict[type, type[MaterializationSourceProjection]]] = {}

    @classmethod
    def from_source(cls, source) -> MaterializationSourceProjection:
        source_type = source.__class__
        try:
            projection_type = cls.__registry__[source_type]
        except KeyError as exc:
            raise TypeError(
                "Unsupported materialization source selector type: "
                f"{source_type.__name__}"
            ) from exc
        return projection_type.build(source)

    @classmethod
    @abstractmethod
    def build(cls, source) -> MaterializationSourceProjection:
        """Build a projection from the declared source selector."""

    @abstractmethod
    def project(self, value: MaterializationValue) -> MaterializationValue:
        """Return the payload seen by materialization writers."""


def _materialization_sequence_type(value: MaterializationValue) -> type | None:
    if isinstance(value, (list, tuple)):
        return value.__class__
    return None


@dataclass(frozen=True)
class MaterializationInputItem(RuntimeProjectedPayloadItem):
    """One materialization payload item with semantic metadata preserved."""

    @property
    def data(self) -> MaterializationValue:
        return runtime_array_operand(as_runtime_value(self.value).array_data)

    def has_leading_plane_axis(self) -> bool:
        """Whether the payload's first dimension is a declared plane axis."""
        return self.metadata.plane_axis.leading_plane_dimensions > 0


@dataclass(frozen=True)
class SourcePlaneProjectionContract:
    """Source-plane provenance declared by the payload before slice projection."""

    plane_count_sources: tuple[int, ...] = ()

    @classmethod
    def from_payloads(
        cls,
        payloads: tuple[MaterializationValue, ...],
    ) -> SourcePlaneProjectionContract:
        return cls(
            tuple(
                plane_count_source
                for payload in payloads
                for plane_count_source in (
                    as_runtime_value(payload).image_metadata.source_provenance.plane_count_sources
                )
            )
        )

    @property
    def requires_source_identity(self) -> bool:
        return bool(self.plane_count_sources)


@dataclass(frozen=True)
class MaterializationInput:
    """Normalized writer input with data and metadata from one authority."""

    items: tuple[MaterializationInputItem, ...]
    unprojected_items: tuple[MaterializationInputItem, ...] = ()
    sequence_type: type | None = None
    source_plane_projection: SourcePlaneProjectionContract = field(
        default_factory=SourcePlaneProjectionContract
    )

    @classmethod
    def from_value(
        cls,
        value: MaterializationValue,
        options: SourceOptions,
    ) -> MaterializationInput:
        projected = MaterializationSourceProjection.from_source(options.source).project(
            value
        )
        source_payloads = _materialization_sequence(projected)
        items = tuple(
            MaterializationInputItem(
                value=item,
                source_description="materialization payload",
            )
            for item in source_payloads
        )
        return cls.classified(
            items=items,
            unprojected_items=items,
            sequence_type=_materialization_sequence_type(projected),
        )

    @classmethod
    def _projected_items_for_payload(
        cls,
        value: MaterializationValue,
        *,
        source_description: str,
    ) -> tuple[MaterializationInputItem, ...]:
        return tuple(
            MaterializationInputItem(
                value=item.value,
                source_description=item.source_description,
                runtime_plane_metadata=item.runtime_plane_metadata,
            )
            for item in OptionalSourceIdentity.project_payload_items(
                RuntimeProjectionSourceIdentityRequest(
                    value=value,
                    source_description=source_description,
                    plane_projection=as_runtime_value(
                        value
                    ).materialization_plane_projection(),
                )
            )
        )

    @classmethod
    def from_runtime_slice_projected_value(
        cls,
        value: MaterializationValue,
        options: SourceOptions,
    ) -> MaterializationInput:
        projected = MaterializationSourceProjection.from_source(options.source).project(
            value
        )
        source_payloads = _materialization_sequence(projected)
        return cls.classified(
            items=tuple(
                item
                for source_payload in source_payloads
                for item in cls._projected_items_for_payload(
                    source_payload,
                    source_description="materialization payload",
                )
            ),
            unprojected_items=tuple(
                MaterializationInputItem(
                    value=source_payload,
                    source_description="materialization payload",
                )
                for source_payload in source_payloads
            ),
            sequence_type=_materialization_sequence_type(projected),
            source_plane_projection=SourcePlaneProjectionContract.from_payloads(
                source_payloads
            ),
        )

    @classmethod
    def from_image_value(
        cls,
        value: MaterializationValue,
        options: SourceOptions,
    ) -> MaterializationInput:
        """Preserve intrinsic images while projecting ordinary runtime planes."""
        unprojected = cls.from_value(value, options)
        items = []
        for image in unprojected.items:
            if image.metadata.persists_whole_image():
                items.append(image)
            else:
                items.extend(
                    cls._projected_items_for_payload(
                        image.value,
                        source_description=image.source_description,
                    )
                )
        return replace(
            unprojected,
            items=tuple(items),
            source_plane_projection=SourcePlaneProjectionContract.from_payloads(
                tuple(item.value for item in unprojected.items)
            ),
        )

    def is_sequence(self) -> bool:
        """Whether the writer received an explicit sequence of payloads."""
        return False

    @property
    def data(self) -> MaterializationValue:
        data_items = [item.data for item in self.items]
        if self.sequence_type is None:
            if not data_items:
                return None
            return data_items[0]
        return self.sequence_type(data_items)

    @classmethod
    def classified(cls, items: tuple[MaterializationInputItem, ...], unprojected_items: tuple[MaterializationInputItem, ...] = (), sequence_type: type | None = None, source_plane_projection: SourcePlaneProjectionContract | _MISSING_TYPE = MISSING) -> MaterializationInput:
        if isinstance(source_plane_projection, _MISSING_TYPE):
            source_plane_projection = SourcePlaneProjectionContract()
        return (
            IsSequenceMaterializationInput(items=items, unprojected_items=unprojected_items, sequence_type=sequence_type, source_plane_projection=source_plane_projection)
            if sequence_type is not None
            else cls(items=items, unprojected_items=unprojected_items, sequence_type=sequence_type, source_plane_projection=source_plane_projection)
        )

    def slices(self) -> tuple[MaterializationValue, ...]:
        if len(self.items) != 1:
            raise ValueError('TIFF stack materialization requires exactly one payload or an explicit payload sequence.')
        item = self.items[0]
        if not item.has_leading_plane_axis():
            return (item.data,)
        data = np.asarray(item.data)
        if data.ndim < 3 or data.shape[0] <= 0:
            raise ValueError(f'TIFF stack payload storage does not match its declared leading plane axis: shape {data.shape!r}.')
        return tuple((data[index] for index in range(data.shape[0])))


@dataclass(frozen=True)
class IsSequenceMaterializationInput(MaterializationInput):
    """MaterializationInput subtype where is_sequence holds."""

    def is_sequence(self) -> bool:
        return True

    def slices(self) -> tuple[MaterializationValue, ...]:
        return tuple((item.data for item in self.items))

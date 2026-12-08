from __future__ import annotations

from dataclasses import dataclass

from openhcs.core.axes.axis_declarations import AxisFamily, StackAxis
from openhcs.core.source.source_image_identity import (
    SourceComponentMetadata,
    common_source_component_metadata,
)
from openhcs.core.source.source_matching import (
    source_component_metadata_value,
    source_metadata_value,
)
from openhcs.core.source.source_metadata import (
    SOURCE_PLANE_COUNT_FIELD,
    SOURCE_PLANE_INDEX_FIELD,
    SourceMetadataFields,
)


@dataclass(frozen=True, slots=True)
class SourcePlaneIndexedMetadata:
    """Source metadata for one indexed plane inside a single source image."""

    scalar_metadata: SourceComponentMetadata
    scalar_plane_index: int
    source_plane_count: int

    @staticmethod
    def projected_component() -> type[Axis]:
        """Return the stack axis that indexed source-plane metadata represents."""
        return AxisFamily.active().one(StackAxis)

    @classmethod
    def from_metadata(
        cls,
        metadata: SourceComponentMetadata,
        *,
        expected_plane_count: int,
    ) -> SourcePlaneIndexedMetadata | None:
        index_value = source_metadata_value(metadata, SOURCE_PLANE_INDEX_FIELD)
        count_value = source_metadata_value(metadata, SOURCE_PLANE_COUNT_FIELD)
        if index_value is None and count_value is None:
            return None
        if index_value is None or count_value is None:
            raise ValueError(
                "Source-plane metadata must carry both "
                f"{SOURCE_PLANE_INDEX_FIELD!r} and {SOURCE_PLANE_COUNT_FIELD!r}."
            )
        indexed_metadata = cls(
            scalar_metadata=metadata,
            scalar_plane_index=cls.parse_source_plane_value(
                index_value,
                field_name=SOURCE_PLANE_INDEX_FIELD,
            ),
            source_plane_count=cls.parse_source_plane_value(
                count_value,
                field_name=SOURCE_PLANE_COUNT_FIELD,
            ),
        )
        if indexed_metadata.source_plane_count != expected_plane_count:
            raise ValueError(
                "Declared source-plane count conflicts with the owning runtime "
                f"axis: {indexed_metadata.source_plane_count} != "
                f"{expected_plane_count}."
            )
        indexed_metadata.validate_scalar_plane_index()
        return indexed_metadata

    @classmethod
    def from_declared_source_metadata(
        cls,
        metadata: SourceComponentMetadata,
    ) -> SourcePlaneIndexedMetadata | None:
        """Return exact source-plane semantics declared by source metadata."""
        index_value = source_metadata_value(metadata, SOURCE_PLANE_INDEX_FIELD)
        count_value = source_metadata_value(metadata, SOURCE_PLANE_COUNT_FIELD)
        if index_value is None and count_value is None:
            return None
        if index_value is None or count_value is None:
            raise ValueError(
                "Source-plane metadata must carry both "
                f"{SOURCE_PLANE_INDEX_FIELD!r} and {SOURCE_PLANE_COUNT_FIELD!r}."
            )
        indexed_metadata = cls(
            scalar_metadata=metadata,
            scalar_plane_index=cls.parse_source_plane_value(
                index_value,
                field_name=SOURCE_PLANE_INDEX_FIELD,
            ),
            source_plane_count=cls.parse_source_plane_value(
                count_value,
                field_name=SOURCE_PLANE_COUNT_FIELD,
            ),
        )
        indexed_metadata.validate_scalar_plane_index()
        return indexed_metadata

    @classmethod
    def from_scalar_origin(
        cls,
        metadata: SourceComponentMetadata,
        *,
        source_plane_count: int,
    ) -> SourcePlaneIndexedMetadata | None:
        index_value = source_metadata_value(metadata, SOURCE_PLANE_INDEX_FIELD)
        count_value = source_metadata_value(metadata, SOURCE_PLANE_COUNT_FIELD)
        if index_value is None and count_value is None:
            return None
        if (index_value is None) != (count_value is None):
            raise ValueError(
                "Source-plane metadata must carry both "
                f"{SOURCE_PLANE_INDEX_FIELD!r} and {SOURCE_PLANE_COUNT_FIELD!r}."
            )
        scalar_plane_index = (
            0
            if index_value is None
            else cls.parse_source_plane_value(
                index_value,
                field_name=SOURCE_PLANE_INDEX_FIELD,
            )
        )
        declared_count = (
            source_plane_count
            if count_value is None
            else cls.parse_source_plane_value(
                count_value,
                field_name=SOURCE_PLANE_COUNT_FIELD,
            )
        )
        if declared_count != source_plane_count:
            raise ValueError(
                "Volumetric source metadata plane count disagrees with image "
                f"shape: {declared_count} != {source_plane_count}."
            )
        indexed_metadata = cls(
            scalar_metadata=metadata,
            scalar_plane_index=scalar_plane_index,
            source_plane_count=source_plane_count,
        )
        indexed_metadata.validate_scalar_plane_index()
        return indexed_metadata

    @classmethod
    def from_declared_runtime_stack_origin(
        cls,
        metadata: SourceComponentMetadata,
        *,
        source_plane_count: int,
    ) -> SourcePlaneIndexedMetadata | None:
        indexed_metadata = cls.from_scalar_origin(
            metadata,
            source_plane_count=source_plane_count,
        )
        if indexed_metadata is not None:
            return indexed_metadata
        scalar_axis_value = source_component_metadata_value(
            metadata,
            cls.projected_component(),
        )
        if scalar_axis_value is None:
            return None
        indexed_metadata = cls(
            scalar_metadata=metadata,
            scalar_plane_index=0,
            source_plane_count=source_plane_count,
        )
        indexed_metadata.validate_scalar_plane_index()
        return indexed_metadata

    @staticmethod
    def parse_source_plane_value(value: str, *, field_name: str) -> int:
        try:
            return int(value)
        except ValueError as exc:
            raise ValueError(
                f"Source-plane metadata field {field_name!r} must be numeric, "
                f"got {value!r}."
            ) from exc

    def validate_scalar_plane_index(self) -> None:
        if not 0 <= self.scalar_plane_index < self.source_plane_count:
            raise ValueError(
                "Source-plane metadata index is outside the declared plane "
                f"domain: {self.scalar_plane_index} for "
                f"{self.source_plane_count} planes."
            )

    def component_metadata(self) -> tuple[SourceComponentMetadata, ...]:
        return tuple(
            self.component_metadata_for_plane(plane_index)
            for plane_index in range(self.source_plane_count)
        )

    def component_metadata_for_plane(
        self,
        plane_index: int,
    ) -> SourceComponentMetadata:
        metadata = SourceMetadataFields.with_fields(
            SourceMetadataFields.composition_snapshot(self.scalar_metadata),
            {
                SOURCE_PLANE_INDEX_FIELD: str(plane_index),
                SOURCE_PLANE_COUNT_FIELD: str(self.source_plane_count),
            },
            components=(
                (self.projected_component(), self.stack_value_for_plane(plane_index)),
            ),
        )
        return SourceMetadataFields.readonly_snapshot(metadata)

    def stack_value_for_plane(self, plane_index: int) -> int:
        stack_axis = self.projected_component()
        scalar_value = source_component_metadata_value(self.scalar_metadata, stack_axis)
        if scalar_value is None:
            return plane_index + 1
        try:
            first_value = int(scalar_value) - self.scalar_plane_index
        except ValueError as exc:
            raise ValueError(
                f"Source-plane metadata {stack_axis.name} must be numeric when "
                f"expanding indexed plane provenance, got {scalar_value!r}."
            ) from exc
        return first_value + plane_index

    def common_component_metadata(self) -> SourceComponentMetadata | None:
        return common_source_component_metadata(self.component_metadata())

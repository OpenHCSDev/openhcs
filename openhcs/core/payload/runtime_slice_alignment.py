"""Non-image values aligned to runtime slices."""

from __future__ import annotations


from openhcs.core.payload.runtime_plane_projection import (
    RuntimeSliceCountRuntimeSliceProjectableValue,
    RuntimeSlicePlaneAxis,
)

from abc import abstractmethod
from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import Any, Generic, TypeVar

import numpy as np

from openhcs.core.payload.runtime_plane_projection import (
    NO_PLANE_OUTPUT_PROJECTION,
    DebugValueFactProvider,
    RuntimePlaneAxisValueProjection,
    RuntimePlaneOutputProjection,
)
from openhcs.core.payload.runtime_image_values import (
    ImagePayload,
    as_runtime_value,
    stack_image_payloads,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.payload.runtime_tabular_values import ColumnarRows


SliceValueT = TypeVar("SliceValueT")
MappedValueT = TypeVar("MappedValueT")


class RuntimeSliceAlignedValueSet(
    RuntimeSliceCountRuntimeSliceProjectableValue,
    DebugValueFactProvider,
    Generic[SliceValueT],
):
    """Values carried one per runtime slice."""

    @property
    @abstractmethod
    def slice_count(self) -> int:
        """Return the number of runtime slices carried by this value."""

    @abstractmethod
    def value_at(self, slice_index: int) -> SliceValueT:
        """Return the value for one runtime slice."""

    @property
    def values(self) -> tuple[SliceValueT, ...]:
        """Return the value of every runtime slice, in slice order."""
        return tuple(self.value_at(index) for index in range(self.slice_count))

    def debug_value_facts(
        self,
        plane_projector: object | None,
    ) -> tuple[list[str], RuntimePlaneAxisValueProjection | None]:
        return [
            f"slice_count={self.slice_count}",
            f"declared_cardinality={self.slice_count}",
        ], None

    def map_slices(
        self, transform: Callable[[SliceValueT], MappedValueT],
    ) -> RuntimeSliceAlignedValues[MappedValueT]:
        """Apply ``transform`` to each slice's value, keeping slice alignment."""
        return RuntimeSliceAlignedValues(tuple(transform(value) for value in self.values))

    def map_indexed_slices(
        self, transform: Callable[[int, SliceValueT], MappedValueT],
    ) -> RuntimeSliceAlignedValues[MappedValueT]:
        """Apply ``transform`` to each slice's index and value, keeping alignment."""
        return RuntimeSliceAlignedValues(
            tuple(transform(index, value) for index, value in enumerate(self.values))
        )

    def stored_slices(self) -> tuple[SliceValueT, ...]:
        return self.values

    def unwrap_aligned_runtime_values(self, artifact_type: Any) -> object:
        return self.map_slices(artifact_type.unwrap_runtime_value)

    def normalize_output_plan_payload(
        self, kind: Any, plan: Any, *, axis_id: str
    ) -> object:
        return kind.normalize_slice_aligned_value(self, plan, axis_id=axis_id)

    def bind_compiled_object_label_name(self, kind: Any, name: str) -> object:
        del kind, name
        return self

    def spatial_grid_measurement_tables(self, dialect: Any) -> tuple[Any, ...]:
        return self.map_indexed_slices(
            lambda slice_index, grid: grid.measurement_table(dialect, (slice_index,))
        ).values

    def spatial_grid_composition_layout(self) -> tuple[object, ...]:
        return (
            "runtime-slice-aligned",
            tuple(grid.as_mapping() for grid in self.values),
        )

    def spatial_grid_materialization_payload(self) -> tuple[dict[str, object], ...]:
        return tuple(
            grid.spatial_grid_materialization_payload() for grid in self.values
        )

    def contextualized_output(
        self,
        kind: Any,
        source: object,
        target: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> object:
        return kind.contextualize_aligned(source, self, target, plane_projection)

    def value_for_aligned_slice(
        self,
        slice_index: int,
        slice_count: int,
    ) -> SliceValueT:
        """Return the value for an explicitly declared, exactly aligned slice."""
        if self.slice_count != slice_count:
            raise ValueError(
                "Runtime-slice-aligned value count must exactly match the declared "
                f"outer slice count: {self.slice_count} != {slice_count}."
            )
        if slice_index < 0 or slice_index >= slice_count:
            raise ValueError(
                "Runtime-slice-aligned value index is outside the declared outer "
                f"slice count: index {slice_index}, count {slice_count}."
            )
        return self.value_at(slice_index)

    # -- RuntimeSliceProjectableValue -------------------------------------


    def _value_for_runtime_slice_axis(
        self, context: RuntimePlaneAxisValueProjection
    ) -> Any:
        return self.value_for_aligned_slice(
            context.require_plane_index(), context.require_declared_axis_size()
        )

    def aligned_value(self, resolver: AlignedImageStackKwargResolver) -> Any:
        return self.value_for_aligned_slice(
            resolver.projection_axis.require_plane_index(),
            resolver.projection_axis.require_declared_axis_size(),
        )

    def alignment_slices(self) -> tuple[SliceValueT, ...]:
        return self.values

    def slice_source_provenances(self) -> tuple[Any, ...]:
        return tuple(value.scalar_source_provenance() for value in self.values)

    def project_declared_source(
        self, source_image_name: str,
    ) -> RuntimeSliceAlignedValues[Any]:
        """Project each slice's image to one declared source image."""
        return self.map_slices(
            lambda value: value.project_declared_source(source_image_name)
        )

    # -- derived image outputs ------------------------------------------------

    def requires_output_plane_contextualization(
        self, output: Any, plane_projection: RuntimePlaneOutputProjection,
    ) -> bool:
        del output, plane_projection
        return False

    def fill_output_source_context(self, output: Any) -> Any:
        """Aligned values carry no scalar image context to fill an output from."""
        return output

    def contextualize_image_output(
        self, output: Any, plane_projection: RuntimePlaneOutputProjection,
    ) -> Any:
        """Attach each slice's source context to that slice of a derived output."""
        return plane_projection.contextualize_aligned_image_output(self, output)

    def contextualize_unprojected_image_output(self, output: Any) -> Any:
        """Attach a singleton aligned source's context without an outer plane projection."""
        if self.slice_count != 1:
            raise ValueError(
                "Runtime-slice-aligned image output has multiple source values "
                "but no declared runtime plane projection."
            )
        source = self.value_for_aligned_slice(0, 1)
        return source.contextualize_image_output(output, NO_PLANE_OUTPUT_PROJECTION)

    def contextualize_projected_image_output(
        self, output: Any, plane_projection: RuntimePlaneAxisValueProjection,
    ) -> Any:
        """Attach each aligned slice's context along ``plane_projection``."""
        if plane_projection.axis_size != self.slice_count:
            raise ValueError(
                "Runtime-slice image output projection must exactly match its "
                f"aligned source count: {plane_projection.axis_size} != "
                f"{self.slice_count}."
            )
        output_array = np.asarray(output.data)
        plane_projection.validate_shape(
            output_array.shape,
            value_name="Runtime-slice-aligned image output",
        )
        return stack_image_payloads(
            self.map_indexed_slices(
                lambda index, source: source.contextualize_image_output(
                    output.slice_payload(
                        output_array[index], index, plane_axis=plane_projection.axis,
                    ),
                    NO_PLANE_OUTPUT_PROJECTION,
                )
            ).values,
            metadata_mode=RuntimeSlicePlaneAxis,
        )

    def object_label_output(
        self,
        source: Any,
        plane_projection: RuntimePlaneAxisValueProjection | None,
        *,
        build_request_cls: type,
    ) -> RuntimeSliceAlignedValues[Any]:
        """Build object labels for each slice from that slice of ``source``."""
        projection = RuntimePlaneAxisValueProjection.require_runtime_slice_axis(
            plane_projection,
            self.slice_count,
            value_name="Runtime-slice-aligned object-label output",
        )

        return self.map_indexed_slices(
            lambda index, output: ImagePayload.of(output).object_label_output(
                RuntimeSliceProjection.value_for_slice(
                    source, projection.selected_plane(index),
                ),
                None,
                build_request_cls=build_request_cls,
            )
        )

    def align_for_measurement_image(
        self,
        image_payload: Any,
        *,
        raw_labels: Any,
        label_payload: Any = None,
    ) -> Any:
        del raw_labels, label_payload
        return image_payload.validate_slice_aligned_measurement_labels(self)

    def validate_for_measurement_image(
        self,
        image_payload: Any,
        *,
        raw_labels: Any,
        label_payload: Any,
        validate_dense_pair: Any,
    ) -> None:
        del raw_labels
        image_payload.validate_slice_aligned_measurement_labels(self)
        image_payload.validate_measurement_alignment(
            self,
            label_payload=label_payload,
            validate_dense_pair=validate_dense_pair,
        )

    def aligned_stack_label_slices(
        self,
        slice_count: int,
        *,
        label_payload: Any,
        project_plane: Any,
    ) -> tuple[Any, ...]:
        del label_payload, project_plane
        if self.slice_count != slice_count:
            raise ValueError(
                "Runtime-slice-aligned labels must match the aligned image count: "
                f"{self.slice_count} != {slice_count}."
            )
        return self.values


@dataclass(frozen=True, slots=True)
class RuntimeSliceAlignedValues(RuntimeSliceAlignedValueSet[SliceValueT]):
    """Non-image payload with one backend-native value per runtime slice."""

    slices: tuple[SliceValueT, ...]

    def __post_init__(self) -> None:
        slices = tuple(self.slices)
        if not slices:
            raise ValueError("RuntimeSliceAlignedValues.slices cannot be empty.")
        object.__setattr__(self, "slices", slices)

    @property
    def slice_count(self) -> int:
        return len(self.slices)

    @property
    def values(self) -> tuple[SliceValueT, ...]:
        return self.slices

    def value_at(self, slice_index: int) -> SliceValueT:
        return self.slices[slice_index]

    def handle_current_plane_relationship_for(self, owner, plane_index):
        plane_count = owner.adapter.runtime_slice_axis_size()
        if plane_count is None:
            plane_count = self.payload.slice_count
        return self.value_for_aligned_slice(plane_index, plane_count)

    def handle_relationship_pairs_by_slice(self) -> tuple[dict[int | None, tuple[tuple[int, int], ...]], int | None]:
        return ({slice_index: tuple(zip(relationship.payload.source_ids, relationship.payload.target_ids, strict=True)) for slice_index, relationship in enumerate(self.slices)}, self.slice_count)

    def as_measurement_table_rows(self, concatenated_cls: Any) -> ColumnarRows:
        return concatenated_cls(
            tuple(
                as_runtime_value(row).as_flat_columnar_rows()
                for row in self.slices
            )
        )

    def canonical_relationships_for(
        self,
        recorder: Any,
        spec: Any,
        declaration: Any,
    ) -> tuple[Any, ...]:
        relationships: list[Any] = []
        slice_count = len(self.slices)
        for slice_index, slice_value in enumerate(self.slices):
            for relationship in recorder.canonical_relationships(
                spec,
                declaration,
                slice_value,
            ):
                if relationship.payload.slice_count not in (None, 1):
                    raise ValueError(
                        "RuntimeSliceAlignedValues relationship entries must "
                        "be payload-local before outer-axis projection."
                    )
                local_indices = tuple(relationship.payload.slice_indices)
                if local_indices and any(index != 0 for index in local_indices):
                    raise ValueError(
                        "RuntimeSliceAlignedValues relationship entries must "
                        "use payload-local slice_index 0."
                    )
                relationships.append(
                    replace(
                        relationship,
                        payload=replace(
                            relationship.payload,
                            slice_indices=tuple(
                                slice_index
                                for _source_id in relationship.payload.source_ids
                            ),
                            slice_count=slice_count,
                        ),
                    )
                )
        return tuple(relationships)

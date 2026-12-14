from __future__ import annotations

from typing import cast

from arraypipe.artifacts.payload_kinds import (
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.runtime_batch_executors import runtime_callable_defaults
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeatureDeclaration,
    RuntimeMeasurementFeatureSemanticMarker,
)
from arraypipe.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    DirectParentReferenceFeatureMarker,
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_measurement_features import FormattingMeasurementFeatureTemplate
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import (
    RelateObjectsDistanceMethod,
)
from openhcs.processing.backends.cellprofiler.relations.relationships_parent_mean_rows import (
    RelateObjectsParentMeanRowsMixin,
)


class RelateObjectsChildMeanFeatureMarker(RuntimeMeasurementFeatureSemanticMarker):
    """Semantic marker for a RelateObjects aggregate over child measurements."""


class RelateObjectsFeatureDeclarationsMixin:
    """Feature templates and child-mean aggregation policy for RelateObjects."""

    @classmethod
    def aggregates_child_measurement_feature(cls, feature_name: str) -> bool:
        """Return whether CellProfiler derives a per-parent mean for this feature."""

        if RuntimeMeasurementFeatureDeclaration.feature_has_semantic_marker(
            feature_name,
            DirectParentReferenceFeatureMarker,
        ):
            return False
        return not RuntimeMeasurementFeatureDeclaration.feature_has_semantic_marker(
            feature_name,
            RelateObjectsChildMeanFeatureMarker,
        )

    class DistanceMeasurementFeature(FormattingMeasurementFeatureTemplate):
        """Parent-qualified distance features emitted by RelateObjects."""

        DISTANCE_CENTROID = ("Distance_Centroid_{parent_object_name}", float)
        DISTANCE_MINIMUM = ("Distance_Minimum_{parent_object_name}", float)

        @classmethod
        def database_measurement_dtype(cls) -> type[object]:
            """Match CellProfiler's integer SQLite declaration for distances."""

            return int

        @property
        def unqualified_feature_name(self) -> str:
            """Return this declaration's parent-neutral feature identity."""

            suffix = "_{parent_object_name}"
            if not self.value.endswith(suffix):
                raise ValueError(
                    f"{type(self).__name__}.{self.name} must end with {suffix!r}."
                )
            return normalize_runtime_identifier(self.value.removesuffix(suffix))

        @classmethod
        def matching_feature(
            cls,
            feature_name: str,
            *,
            parent_object_name: str,
        ) -> RelateObjectsFeatureDeclarationsMixin.DistanceMeasurementFeature | None:
            """Resolve a raw or parent-qualified name to its declaration."""

            normalized_feature_name = normalize_runtime_identifier(feature_name)
            normalized_parent_name = normalize_runtime_identifier(parent_object_name)
            matching = tuple(
                feature
                for feature in cls
                if normalized_feature_name
                in (
                    feature.unqualified_feature_name,
                    normalize_runtime_identifier(
                        feature.feature_name(parent_object_name=normalized_parent_name)
                    ),
                )
            )
            if len(matching) > 1:
                raise ValueError(
                    "RelateObjects distance declarations overlap for feature "
                    f"{feature_name!r}."
                )
            return matching[0] if matching else None

    class AggregateMeasurementFeature(FormattingMeasurementFeatureTemplate):
        """Per-parent aggregate features emitted by RelateObjects."""

        MEAN_CHILD = ("Mean_{child_object_name}_{child_feature_name}", float)


class RelateObjectsRelationshipMeasurementRows(RelateObjectsParentMeanRowsMixin):
    """RelateObjects additionally projects configured child-parent distances."""

    @classmethod
    def _centroid_distance_feature(cls, parent_object_name: str) -> tuple[str, FieldSpec]:
        feature = RelateObjectsFeatureDeclarationsMixin.DistanceMeasurementFeature.DISTANCE_CENTROID
        feature_name = feature.feature_name(parent_object_name=parent_object_name)
        return feature_name, feature.field_spec(feature_name, required=True)

    @classmethod
    def _minimum_distance_feature(cls, parent_object_name: str) -> tuple[str, FieldSpec]:
        feature = RelateObjectsFeatureDeclarationsMixin.DistanceMeasurementFeature.DISTANCE_MINIMUM
        feature_name = feature.feature_name(parent_object_name=parent_object_name)
        return feature_name, feature.field_spec(feature_name, required=True)

    @classmethod
    def _mean_child_feature(
        cls,
        *,
        child_object_name: str,
        child_feature_name: str,
    ) -> tuple[str, FieldSpec]:
        feature = RelateObjectsFeatureDeclarationsMixin.AggregateMeasurementFeature.MEAN_CHILD
        feature_name = feature.feature_name(
            child_object_name=child_object_name,
            child_feature_name=child_feature_name,
        )
        return feature_name, feature.field_spec(feature_name, required=False)

    @classmethod
    def _mean_child_field_spec(cls, mean_feature_name: str) -> FieldSpec:
        return RelateObjectsFeatureDeclarationsMixin.AggregateMeasurementFeature.MEAN_CHILD.field_spec(
            mean_feature_name,
            required=False,
        )

    @classmethod
    def _aggregates_child_measurement_feature(cls, feature_name: str) -> bool:
        return RelateObjectsFeatureDeclarationsMixin.aggregates_child_measurement_feature(
            feature_name
        )

    def rows(self) -> ColumnarRows:
        row_batches: list[ColumnarRows] = [super().rows()]
        callable_contract = self.request.callable_contract
        module_type = CellProfilerModule.require_callable_contract_owner(
            callable_contract
        )
        declared_artifacts = callable_contract.artifact_specs
        for relationship_spec, declaration, payload in self.output_entries():
            if not module_type.relationship_distance_measurements_apply(
                callable_contract,
                relationship_spec,
            ):
                continue
            parent_spec = declared_artifacts.by_ref(declaration.source)
            child_spec = declared_artifacts.by_ref(declaration.target)
            if parent_spec is None or child_spec is None:
                raise ValueError(
                    f"Callable {callable_contract.function_name!r} relationship "
                    f"output {relationship_spec.name!r} references undeclared "
                    f"endpoints {declaration.source!r}, {declaration.target!r}."
                )
            if self.per_parent_means_enabled():
                row_batches.append(
                    self._parent_mean_upstream_measurement_rows(
                        parent_spec=parent_spec,
                        child_spec=child_spec,
                        payload=payload,
                    )
                )
            row_batches.append(
                self.distance_rows(
                    parent_spec=parent_spec,
                    child_spec=child_spec,
                    payload=payload,
                )
            )
            for (
                other_parent,
                supporting_relationship,
                supporting_declaration,
            ) in self.other_parent_relationship_inputs(
                callable_contract,
                main_parent_spec=parent_spec,
                child_spec=child_spec,
            ):
                other_parent_payload = self.compose_other_parent_payload(
                    main_parent_spec=parent_spec,
                    main_payload=payload,
                    other_parent_spec=other_parent,
                    supporting_relationship_spec=supporting_relationship,
                    supporting_declaration=supporting_declaration,
                )
                row_batches.append(
                    self.distance_rows(
                        parent_spec=other_parent,
                        child_spec=child_spec,
                        payload=other_parent_payload,
                        parent_mean_spec=parent_spec,
                        parent_mean_payload=payload,
                    )
                )
        return ConcatenatedColumnarRows(tuple(row_batches))

    @staticmethod
    def other_parent_relationship_inputs(
        callable_contract: CallableContract,
        *,
        main_parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
    ) -> tuple[tuple[ArtifactSpec, ArtifactSpec, ObjectRelationshipDeclaration], ...]:
        """Return each repeated parent with its exact supporting relationship."""

        endpoint_refs = {main_parent_spec.ref(), child_spec.ref()}
        other_parents = tuple(
            spec
            for spec in callable_contract.artifact_inputs.of_artifact_type(
                ObjectLabelsArtifactType
            )
            if spec.ref() not in endpoint_refs
        )
        relationship_inputs = cast(
            tuple[tuple[ArtifactSpec, ObjectRelationshipDeclaration], ...],
            callable_contract.artifact_inputs.relation_refs(
                ObjectRelationshipDeclaration
            ),
        )
        resolved: list[
            tuple[ArtifactSpec, ArtifactSpec, ObjectRelationshipDeclaration]
        ] = []
        for other_parent in other_parents:
            matches = tuple(
                (spec, declaration)
                for spec, declaration in relationship_inputs
                if declaration.projects_parent_child_measurements()
                and {declaration.source, declaration.target}
                == {main_parent_spec.ref(), other_parent.ref()}
            )
            if len(matches) != 1:
                raise ValueError(
                    "RelateObjects active repeated parent requires one exact "
                    "supporting relationship input: "
                    f"{main_parent_spec.name!r} <-> {other_parent.name!r}; got "
                    f"{tuple(spec.name for spec, _declaration in matches)!r}."
                )
            supporting_spec, supporting_declaration = matches[0]
            resolved.append((other_parent, supporting_spec, supporting_declaration))
        return tuple(resolved)

    def compose_other_parent_payload(
        self,
        *,
        main_parent_spec: ArtifactSpec,
        main_payload: ObjectRelationship,
        other_parent_spec: ArtifactSpec,
        supporting_relationship_spec: ArtifactSpec,
        supporting_declaration: ObjectRelationshipDeclaration,
    ) -> DirectedObjectRelationshipPayload:
        """Compose child-to-main and main-to-step-parent declarations exactly."""

        supporting_value = self.request.adapter.get_relationship(
            supporting_relationship_spec.name,
            artifact_type=cast(
                type[ObjectLineageArtifactType],
                supporting_relationship_spec.artifact_type,
            ),
        )
        main_slices, main_slice_count = self.relationship_pairs_by_slice(main_payload)
        supporting_slices, supporting_slice_count = self.relationship_pairs_by_slice(
            supporting_value
        )
        if (
            main_slice_count is not None
            and supporting_slice_count is not None
            and main_slice_count != supporting_slice_count
        ):
            raise ValueError(
                "RelateObjects repeated-parent relationship axis does not align "
                f"with the main relationship: {supporting_slice_count} != "
                f"{main_slice_count}."
            )
        if tuple(main_slices) != tuple(supporting_slices):
            raise ValueError(
                "RelateObjects repeated-parent relationship slices do not align "
                f"with the main relationship: {tuple(supporting_slices)!r} != "
                f"{tuple(main_slices)!r}."
            )

        main_ref = main_parent_spec.ref()
        other_ref = other_parent_spec.ref()
        parent_ids: list[int] = []
        child_ids: list[int] = []
        slice_indices: list[int] = []
        for slice_index, main_pairs in main_slices.items():
            step_parent_by_main: dict[int, int] = {}
            for source_id, target_id in supporting_slices[slice_index]:
                if (
                    supporting_declaration.source == other_ref
                    and supporting_declaration.target == main_ref
                ):
                    step_parent_by_main[int(target_id)] = int(source_id)
                elif (
                    supporting_declaration.source == main_ref
                    and supporting_declaration.target == other_ref
                ):
                    step_parent_by_main[int(source_id)] = int(target_id)
                else:
                    raise ValueError(
                        "RelateObjects supporting relationship declaration does not "
                        "match its repeated-parent endpoints."
                    )
            for main_parent_id, child_id in main_pairs:
                other_parent_id = step_parent_by_main.get(int(main_parent_id), 0)
                if other_parent_id <= 0:
                    continue
                parent_ids.append(other_parent_id)
                child_ids.append(int(child_id))
                if slice_index is not None:
                    slice_indices.append(slice_index)
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(parent_ids),
            target_ids=tuple(child_ids),
            slice_indices=tuple(slice_indices),
            slice_count=main_slice_count,
        )

    @staticmethod
    def relationship_pairs_by_slice(
        value: ObjectRelationship | RuntimeSliceAlignedValues[ObjectRelationship],
    ) -> tuple[
        dict[int | None, tuple[tuple[int, int], ...]],
        int | None,
    ]:
        """Project one exact relationship value into ordered per-slice pairs."""

        return value.handle_relationship_pairs_by_slice()

    def distance_rows(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        payload: ObjectRelationship | DirectedObjectRelationshipPayload,
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_payload: ObjectRelationship | None = None,
    ) -> ColumnarRows:
        if not self.distance_measurements_declared():
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        directed_payload = (
            payload.handle_distance_rows()
        )
        sliced_pairs = directed_payload.runtime_slice_pairs()
        parent_mean_slices = (
            None
            if parent_mean_payload is None
            else parent_mean_payload.payload.runtime_slice_pairs()
        )
        parent_mean_pairs_by_slice: dict[int | None, tuple[tuple[int, int], ...]]
        if parent_mean_payload is None:
            parent_mean_pairs_by_slice = {}
        elif parent_mean_slices is None:
            parent_mean_pairs_by_slice = {
                None: tuple(
                    zip(
                        parent_mean_payload.payload.source_ids,
                        parent_mean_payload.payload.target_ids,
                        strict=True,
                    )
                )
            }
        else:
            parent_mean_pairs_by_slice = dict(parent_mean_slices)
        if sliced_pairs is not None:
            slice_count = len(sliced_pairs)
            row_batches: list[ColumnarRows] = []
            for slice_index, pairs in sliced_pairs:
                row_batches.append(
                    self.distance_rows_for_slice(
                        parent_spec=parent_spec,
                        child_spec=child_spec,
                        pairs=pairs,
                        slice_index=slice_index,
                        slice_count=slice_count,
                        parent_mean_spec=parent_mean_spec,
                        parent_mean_pairs=parent_mean_pairs_by_slice.get(slice_index),
                    )
                )
            return ConcatenatedColumnarRows(tuple(row_batches))
        unsliced_parent_mean_pairs = (
            None
            if parent_mean_payload is None
            else parent_mean_pairs_by_slice.get(None)
        )
        return self.distance_rows_unsliced(
            parent_spec=parent_spec,
            child_spec=child_spec,
            pairs=tuple(
                (
                    (int(parent_id), int(child_id))
                    for parent_id, child_id in zip(
                        directed_payload.source_ids,
                        directed_payload.target_ids,
                        strict=True,
                    )
                )
            ),
            parent_mean_spec=parent_mean_spec,
            parent_mean_pairs=unsliced_parent_mean_pairs,
        )

    def distance_method(self) -> RelateObjectsDistanceMethod:
        callable_contract = self.request.callable_contract
        module_type = CellProfilerModule.require_callable_contract_owner(
            callable_contract
        )
        func = module_type.require_callable(callable_contract.function_name)
        call_kwargs = {
            **runtime_callable_defaults(func),
            **self.request.kwargs,
        }
        return cast(RelateObjectsDistanceMethod, call_kwargs["calculate_distances"])

    def distance_measurements_declared(self) -> bool:
        distance_method = self.distance_method()
        return bool(
            distance_method.calculates_centroid_distance
            or distance_method.calculates_minimum_distance
        )

    def per_parent_means_enabled(self) -> bool:
        value = (
            self.request.kwargs["calculate_per_parent_means"]
            if "calculate_per_parent_means" in self.request.kwargs
            else False
        )
        return bool(value)

    def distance_rows_for_slice(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        pairs: tuple[tuple[int, int], ...],
        slice_index: int,
        slice_count: int,
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_pairs: tuple[tuple[int, int], ...] | None = None,
    ) -> ColumnarRows:
        if not pairs:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        return self._distance_rows_from_label_planes(
            parent_spec=parent_spec,
            child_spec=child_spec,
            parent_labels=self.endpoint(parent_spec).object_labels(
                slice_index=slice_index, slice_count=slice_count
            ),
            child_labels=self.endpoint(child_spec).object_labels(
                slice_index=slice_index, slice_count=slice_count
            ),
            pairs=pairs,
            slice_axis_fields=((MeasurementRowAxisField.SLICE_INDEX.value, slice_index),),
            parent_mean_spec=parent_mean_spec,
            parent_mean_pairs=parent_mean_pairs,
        )

    def distance_rows_unsliced(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        pairs: tuple[tuple[int, int], ...],
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_pairs: tuple[tuple[int, int], ...] | None = None,
    ) -> ColumnarRows:
        if not pairs:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        return self._distance_rows_from_label_planes(
            parent_spec=parent_spec,
            child_spec=child_spec,
            parent_labels=self.endpoint(parent_spec).object_labels(
                slice_index=None, slice_count=None
            ),
            child_labels=self.endpoint(child_spec).object_labels(
                slice_index=None, slice_count=None
            ),
            pairs=pairs,
            slice_axis_fields=(),
            parent_mean_spec=parent_mean_spec,
            parent_mean_pairs=parent_mean_pairs,
        )


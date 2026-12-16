"""Tracking backends for CellProfiler-compatible TrackObjects."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar

import numpy as np

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.axes.axis_declarations import TimeAxis
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.callable.object_label_execution_modes import FullStackLabels
from arraypipe.callable.processing_contracts import Pure3DContract
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from arraypipe.measurements.measurement_row_values import (
    measurement_row_has_object_identity,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
)
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
    measurement_row_mapping,
)
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    required_axis_roles,
    special_inputs,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.measurement_scope import CELLPROFILER_SCOPE_NAMES
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    StandardImageOutputSettingMixin,
)
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    CurrentPayloadMeasurementRecordMixin,
    NoObjectNameMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    CellProfilerObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.segmentation.tracking_numba_backend import (
    ObjectTrackingBackendStrategy,
    TrackingFrameRequest,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderSelectionInput,
)
from openhcs.processing.backends.cellprofiler.segmentation.tracking_display import (
    TrackingDisplayMode,
)
from openhcs.processing.backends.cellprofiler.segmentation.tracking_results import (
    TrackingFrameResult,
    TrackingFrameResults,
    TrackingImageMeasurement,
    TrackingObjectMeasurement,
    TrackObjectsResult,
    _label_frames,
    _tracking_object_rows,
    _TrackingObjectState,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)


class TrackingMethod(Enum):
    """CellProfiler TrackObjects tracking method."""

    OVERLAP = "overlap"
    DISTANCE = "distance"
    MEASUREMENTS = "measurements"
    LAP = "lap"

    def require_supported(self) -> None:
        """Validate compiler choices against the supported tracking methods."""
        if self not in (TrackingMethod.OVERLAP, TrackingMethod.DISTANCE):
            raise NotImplementedError(
                "TrackObjects tracking method is not supported by the converter: "
                f"{self.value!r}"
            )

    def track(
        self,
        request: TrackingFrameRequest,
        backend_provider: BackendProviderSelectionInput,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Assign stable object identities for the current frame."""
        backend = ObjectTrackingBackendStrategy.for_memory_type(
            backend_provider=backend_provider
        )
        if self is TrackingMethod.OVERLAP:
            return backend.track_by_overlap(request)
        if self is TrackingMethod.DISTANCE:
            return backend.track_by_distance(request)
        raise NotImplementedError(
            f"TrackObjects tracking method is not supported: {self.value!r}"
        )

    def relationship_pairs(
        self,
        request: TrackingFrameRequest,
        parent_object_numbers: np.ndarray,
        backend_provider: BackendProviderSelectionInput,
    ) -> tuple[tuple[int, int], ...]:
        """Return CP's union of forward and reverse frame correspondences."""
        forward_pairs = tuple(
            (int(parent_id), child_id)
            for child_id, parent_id in enumerate(parent_object_numbers, start=1)
            if int(parent_id) > 0
        )
        if self is TrackingMethod.OVERLAP:
            reverse_pairs = request.for_request_reverse_relationship_pairs()
        elif self is TrackingMethod.DISTANCE:
            reverse_pairs = request.distance_reverse_relationship_pairs(
                ObjectTrackingBackendStrategy.for_memory_type(
                    backend_provider=backend_provider
                )
            )
        else:
            raise NotImplementedError(
                f"TrackObjects tracking method is not supported: {self.value!r}"
            )
        return tuple(sorted(set((*forward_pairs, *reverse_pairs))))



class MovementModel(Enum):
    """CellProfiler TrackObjects movement model for LAP-style settings."""

    RANDOM = "random"
    VELOCITY = "velocity"
    BOTH = "both"


class TrackObjectsModule(
    StandardImageOutputSettingMixin,
    CellProfilerObjectMeasurementRowPolicy,
    FieldDerivedMeasurementFeatureModule,
    NoObjectNameMeasurementRecordMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    ObjectArtifactInputModule,
    CurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    explicit_row_ownership_required = True
    module_name = "TrackObjects"
    function_name = "track_objects"
    output_image_binding: ClassVar[SettingToKeywordBinding]
    parent_relationship_type = "Parent"

    tracking_method_setting = "Choose a tracking method"
    tracked_objects_setting = "Select the objects to track"
    pixel_radius_setting = "Maximum pixel distance to consider matches"
    movement_model_setting = "Select the movement model"
    radius_standard_deviation_setting = (
        "Number of standard deviations for search radius"
    )
    search_radius_limit_setting = SettingNameFamily(
        "Search radius limit, in pixel units",
        aliases=("Search radius limit, in pixel units (Min,Max)",),
    )
    second_phase_setting = "Run the second phase of the LAP algorithm?"
    gap_cost_setting = "Gap closing cost"
    split_cost_setting = "Split alternative cost"
    merge_cost_setting = "Merge alternative cost"
    mitosis_cost_setting = "Mitosis alternative cost"
    maximum_gap_displacement_setting = "Maximum gap displacement in pixel units"
    maximum_split_score_setting = "Maximum split score"
    maximum_merge_score_setting = "Maximum merge score"
    maximum_frame_distance_setting = "Maximum temporal gap in frames"
    maximum_mitosis_distance_setting = "Maximum mitosis distance in pixel units"
    filter_by_lifetime_setting = "Filter objects by lifetime?"
    use_minimum_lifetime_setting = "Filter using a minimum lifetime?"
    minimum_lifetime_setting = "Minimum lifetime"
    use_maximum_lifetime_setting = "Filter using a maximum lifetime?"
    maximum_lifetime_setting = "Maximum lifetime"
    display_option_setting = "Select display option"
    retain_image_setting = "Save color-coded image?"
    ignored_settings = (
        "Average cell diameter in pixels",
        "Cost of cell to empty matching",
        "Select object measurement to use for tracking",
        "Use advanced configuration parameters",
        "Weight of area difference in function matching cost",
    )
    default_output_image_name = "TrackedCells"
    tracked_objects_binding = SettingToKeywordBinding.input(
        tracked_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use the tracked-object labels as the invocation image domain."""

        return cls.tracked_objects_binding

    @classmethod
    def canonical_output_artifact_name(
        cls,
        *,
        artifact_type: type[ArtifactType],
        output_position: int,
        block_position: int,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        """Preserve the callable-owned default identity for the retained image."""

        expected_type = cls.output_image_binding.require_artifact_type()
        if artifact_type is not expected_type or output_position != 0:
            raise ValueError(
                f"{cls.__name__} declares one retained-image output slot, got "
                f"{artifact_type.__name__} at position {output_position}."
            )
        del block_position, step_context
        return cls.default_output_image_name

    setting_bindings = (
        SettingToKeywordBinding(
            display_option_setting,
            "display_mode",
            normalize_cellprofiler_setting_name,
        ),
        tracked_objects_binding,
        SettingToKeywordBinding(
            tracking_method_setting,
            "tracking_method",
            normalize_cellprofiler_setting_name,
        ),
        SettingToKeywordBinding(
            pixel_radius_setting,
            "pixel_radius",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            movement_model_setting,
            "movement_model",
            normalize_cellprofiler_setting_name,
        ),
        SettingToKeywordBinding(
            radius_standard_deviation_setting,
            "radius_std",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            second_phase_setting,
            "run_second_phase",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(gap_cost_setting, "gap_cost", parse_cellprofiler_int),
        SettingToKeywordBinding(
            split_cost_setting,
            "split_cost",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            merge_cost_setting,
            "merge_cost",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            mitosis_cost_setting,
            "mitosis_cost",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_gap_displacement_setting,
            "max_gap_displacement",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_split_score_setting,
            "max_split_score",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_merge_score_setting,
            "max_merge_score",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_frame_distance_setting,
            "max_frame_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_mitosis_distance_setting,
            "mitosis_max_distance",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            filter_by_lifetime_setting,
            "filter_by_lifetime",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            use_minimum_lifetime_setting,
            "use_minimum_lifetime",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            minimum_lifetime_setting,
            "minimum_lifetime",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            use_maximum_lifetime_setting,
            "use_maximum_lifetime",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            maximum_lifetime_setting,
            "maximum_lifetime",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            retain_image_setting,
            "save_color_coded_image",
            parse=parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        retain_image = parse_cellprofiler_bool(
            required_setting_value(module, cls.retain_image_setting)
        )
        return tuple(
            binding
            for binding in bindings
            if retain_image or binding is not cls.output_image_binding
        )

    @classmethod
    def _tracking_method(cls, module: ModuleBlock) -> TrackingMethod:
        """Return the nominal tracking method declared by one module."""

        method = coerce_cellprofiler_enum(
            TrackingMethod,
            required_setting_value(module, cls.tracking_method_setting),
        )
        method.require_supported()
        return method

    @classmethod
    def _tracked_object_input(
        cls,
        module: ModuleBlock,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec:
        """Return the tracked object artifact from its setting-owned role."""

        return artifact_inputs.require_by_name_and_artifact_type(
            required_setting_value(module, cls.tracked_objects_setting),
            ObjectLabelsArtifactType,
        )

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        """Declare CP's temporal Parent relationship before measurement rows."""

        cls._tracking_method(module)
        tracked_objects = cls._tracked_object_input(module, artifact_inputs)
        declaration = ObjectRelationshipDeclaration(
            source=tracked_objects.ref(),
            target=tracked_objects.ref(),
            relationship_type=cls.parent_relationship_type,
            source_role="parent",
            target_role="child",
            source_id_field="parent_id",
            target_id_field="child_id",
            producer_module_number=module.module_num,
            source_runtime_slice_offset=-1,
        )
        relationship = ArtifactSpec.output(
            declaration.artifact_name(),
            RelationshipsArtifactType,
            relations=(
                SourceStackLineageSourceRelation(source=tracked_objects.ref()),
                declaration,
            ),
        )
        inherited = list(
            super().artifact_contract_outputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        measurement_positions = tuple(
            index
            for index, spec in enumerate(inherited)
            if spec.artifact_type is MeasurementsArtifactType
        )
        if len(measurement_positions) != 1:
            raise ValueError(
                "TrackObjects requires exactly one measurement output, got "
                f"{tuple(spec.ref() for spec in inherited)!r}."
            )
        inherited.insert(measurement_positions[0], relationship)
        return tuple(inherited)

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        tracking_method = cls._tracking_method(module)
        kwargs["tracking_method"] = tracking_method
        movement_model = optional_setting_value(module, cls.movement_model_setting)
        if movement_model is not None:
            kwargs["movement_model"] = coerce_cellprofiler_enum(
                MovementModel,
                movement_model,
            )
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        search_radius = optional_setting_value(
            module,
            cls.search_radius_limit_setting,
        )
        if search_radius is not None:
            limits = tuple(part.strip() for part in search_radius.split(","))
            if len(limits) != 2 or not all(limits):
                raise ValueError(
                    "TrackObjects search radius limit must contain two values, got "
                    f"{search_radius!r}."
                )
            kwargs["radius_limit_min"], kwargs["radius_limit_max"] = tuple(
                parse_cellprofiler_float(value) for value in limits
            )
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(
                    cls.search_radius_limit_setting.canonical
                ),
                None,
            )
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project typed tracking records with contract-owned qualifiers."""

        object_name: str

        @classmethod
        def for_request(cls, module_type, request):
            object_name = (
                module_type.runtime_object_measurement_row_policy().table_object_owner(
                    request.callable_contract.artifact_inputs.specs
                )
            )
            if object_name is None:
                raise ValueError(
                    "TrackObjects measurement projection requires one tracked "
                    "object input."
                )
            return cls(
                request.output_value,
                module_type=module_type,
                object_name=object_name,
            )

        def source_records(self, record_type: type[object]) -> tuple[object, ...]:
            batches = self.results.flat_row_batches()
            matching = tuple(
                batch
                for batch in batches
                if isinstance(batch, DataclassMeasurementColumnarRows)
                and batch.row_type is record_type
            )
            if len(matching) != 1:
                raise TypeError(
                    "TrackObjects measurement projection requires exactly one "
                    f"{record_type.__name__} batch, got {matching!r}."
                )
            return tuple(matching[0].rows)

        def project_records(
            self,
            records: tuple[object, ...],
            *,
            qualified_parts: tuple[object, ...],
        ) -> list[dict[str, object]]:
            """Embed the declared scale axis once in final feature identities."""

            projected_rows: list[dict[str, object]] = []
            for record in records:
                axis_values = self.module_type.measurement_record_axis_values(record)
                axis_values.pop(MeasurementRowAxisField.SCALE.value)
                projected_rows.extend(
                    self.module_type.measurement_feature_rows(
                        axis_values=axis_values,
                        feature_values=(
                            self.module_type.measurement_record_field_values(record)
                        ),
                        qualified_parts=qualified_parts,
                        value_field=type(record).measurement_value_field,
                    )
                )
            return projected_rows

        def rows(self) -> MeasurementSparseColumnarRows:
            object_records = self.source_records(TrackingObjectMeasurement)
            image_records = self.source_records(TrackingImageMeasurement)
            scale_values = {
                self.module_type.measurement_record_axis_values(record)[
                    MeasurementRowAxisField.SCALE.value
                ]
                for record in (*object_records, *image_records)
            }
            if len(scale_values) != 1:
                raise ValueError(
                    "TrackObjects typed measurement rows must declare exactly one "
                    f"scale, got {scale_values!r}."
                )
            scale_qualifier = (scale_values.pop(),)
            projected_rows = self.project_records(
                object_records,
                qualified_parts=scale_qualifier,
            )
            projected_rows.extend(
                self.project_records(
                    image_records,
                    qualified_parts=(self.object_name, *scale_qualifier),
                )
            )
            object_records_by_slice: dict[int, list[MeasurementFeatureRecord]] = {}
            for record in object_records:
                axis_values = self.module_type.measurement_record_axis_values(record)
                slice_index = int(
                    axis_values[MeasurementRowAxisField.SLICE_INDEX.value]
                )
                object_records_by_slice.setdefault(slice_index, []).append(record)
            for slice_index, slice_records in object_records_by_slice.items():
                projected_rows.extend(
                    self.module_type.mean_measurement_feature_rows_from_records(
                        tuple(slice_records),
                        axis_values={
                            MeasurementRowAxisField.SLICE_INDEX.value: slice_index,
                        },
                        object_name=self.object_name,
                        qualified_parts=scale_qualifier,
                    )
                )
            fields = FieldSpec.merge_exact(
                (
                    tuple(
                        field
                        for field in self.module_type.measurement_feature_row_fields(
                            TrackingObjectMeasurement
                        )
                        if field.name != MeasurementRowAxisField.SCALE.value
                    ),
                    tuple(
                        field
                        for field in self.module_type.measurement_feature_row_fields(
                            TrackingImageMeasurement
                        )
                        if field.name != MeasurementRowAxisField.SCALE.value
                    ),
                ),
                context="TrackObjects projected measurement fields",
            )
            rows = MeasurementSparseColumnarRows.from_rows(
                projected_rows,
                fields=fields,
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )
            row_policy = self.module_type.runtime_object_measurement_row_policy()
            return row_policy.annotate_record_rows(
                rows,
                object_name=self.object_name,
                source_image_name=CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE].casefold(),
            )

    def direct_record_source_image_name(
        self,
        source_image_name: str | None,
    ) -> None:
        """Keep mixed tracking rows independent of the current image channel."""

        del source_image_name
        return None

    @classmethod
    def complete_table_measurement_rows(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> ColumnarRows:
        """Leave the empty raw-row branch to the nominal typed projector."""

        del cls, request
        return rows

    def row_is_object_scoped(self, row: RuntimeCallableArgument) -> bool:
        row_mapping = measurement_row_mapping(row)
        return measurement_row_has_object_identity(row_mapping)

    def image_row_source_image_name(self, source_image_name: str | None) -> str:
        """Own image-level counts without qualifying them by an input channel."""

        del source_image_name
        return CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE].casefold()


@dataclass
class _TrackingLoopState:
    track_states: dict[int, _TrackingObjectState] = field(default_factory=dict)
    old_labels: np.ndarray | None = None
    old_object_numbers: np.ndarray = field(default_factory=lambda: np.array([], int))
    max_object_number: int = 0


@required_axis_roles(TimeAxis)
@numpy(contract=Pure3DContract)
@object_label_input_execution_mode(FullStackLabels)
@special_inputs("labels")
def track_objects(
    image: ImagePayload,
    labels: ObjectLabelValue,
    tracking_method: TrackingMethod = TrackingMethod.OVERLAP,
    pixel_radius: int = 50,
    movement_model: MovementModel = MovementModel.BOTH,
    radius_std: float = 3.0,
    radius_limit_min: float = 2.0,
    radius_limit_max: float = 10.0,
    run_second_phase: bool = True,
    gap_cost: int = 40,
    split_cost: int = 40,
    merge_cost: int = 40,
    mitosis_cost: int = 80,
    max_gap_displacement: int = 5,
    max_split_score: int = 50,
    max_merge_score: int = 50,
    max_frame_distance: int = 5,
    mitosis_max_distance: int = 40,
    filter_by_lifetime: bool = False,
    use_minimum_lifetime: bool = True,
    minimum_lifetime: int = 1,
    use_maximum_lifetime: bool = False,
    maximum_lifetime: int = 100,
    save_color_coded_image: bool = False,
    display_mode: TrackingDisplayMode = TrackingDisplayMode.COLOR_AND_NUMBER,
    name_the_output_image: str = TrackObjectsModule.default_output_image_name,
    tracking_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[
    RuntimeArrayData,
    DirectedObjectRelationshipPayload,
    ConcatenatedColumnarRows,
]:
    """Track objects across sequential frames.

    Args:
        labels: Object-label stack whose per-frame regions are linked into tracks.
        radius_limit_min: Minimum object-radius estimate accepted by the movement
            model, in pixels.
        radius_limit_max: Maximum object-radius estimate accepted by the movement
            model, in pixels.
    """
    del (
        movement_model,
        radius_std,
        radius_limit_min,
        radius_limit_max,
        run_second_phase,
        gap_cost,
        split_cost,
        merge_cost,
        mitosis_cost,
        max_gap_displacement,
        max_split_score,
        max_merge_score,
        max_frame_distance,
        mitosis_max_distance,
        filter_by_lifetime,
        use_minimum_lifetime,
        minimum_lifetime,
        use_maximum_lifetime,
        maximum_lifetime,
        name_the_output_image,
    )
    label_frames = _label_frames(labels)
    tracking_state = _initial_tracking_state()
    frame_results: TrackingFrameResults = []
    relationship_parent_ids: list[int] = []
    relationship_child_ids: list[int] = []
    relationship_slice_indices: list[int] = []
    for frame_index, current_labels in enumerate(label_frames):
        image_number = frame_index + 1
        old_labels = tracking_state.old_labels
        old_object_numbers = tracking_state.old_object_numbers
        max_object_number = tracking_state.max_object_number
        frame_request = TrackingFrameRequest(
            current_labels=current_labels,
            old_labels=old_labels,
            old_object_numbers=old_object_numbers,
            max_object_number=max_object_number,
            pixel_radius=pixel_radius,
        )
        new_labels, parent_obj_nums, parent_img_nums, max_object_number = (
            tracking_method.track(
                frame_request,
                tracking_backend_provider,
            )
        )
        parent_img_nums = np.where(parent_obj_nums > 0, image_number - 1, 0)
        relationship_pairs = tracking_method.relationship_pairs(
            frame_request,
            parent_obj_nums,
            tracking_backend_provider,
        )
        relationship_parent_ids.extend(
            parent_id for parent_id, _child_id in relationship_pairs
        )
        relationship_child_ids.extend(
            child_id for _parent_id, child_id in relationship_pairs
        )
        relationship_slice_indices.extend(
            frame_index for _parent_id, _child_id in relationship_pairs
        )
        centers = ObjectTrackingBackendStrategy.for_memory_type(
            backend_provider=tracking_backend_provider
        ).label_centers(current_labels)
        object_rows = _tracking_object_rows(
            centers,
            slice_index=frame_index,
            measurement_scale=int(pixel_radius),
            track_labels=new_labels,
            parent_object_numbers=parent_obj_nums,
            parent_image_numbers=parent_img_nums,
            previous_object_states=tracking_state.track_states,
        )
        new_object_count = int(np.sum(parent_obj_nums == 0))
        if old_labels is None:
            lost_object_count = 0
            split_count = _split_track_count(new_labels)
            merge_count = 0
        else:
            lost_object_count, split_count, merge_count = _tracking_transition_counts(
                old_labels,
                current_labels,
                old_object_numbers,
                new_labels,
                tracking_backend_provider,
            )
        frame_results.append(
            TrackingFrameResult(
                frame_index,
                object_rows,
                new_object_count,
                lost_object_count,
                split_count,
                merge_count,
                centers,
            )
        )
        tracking_state.old_labels = current_labels.copy()
        tracking_state.old_object_numbers = new_labels.copy()
        tracking_state.max_object_number = max_object_number
    return TrackObjectsResult.from_frames(
        image=image,
        labels=labels,
        frame_results=frame_results,
        measurement_scale=int(pixel_radius),
        parent_relationship=DirectedObjectRelationshipPayload(
            source_ids=tuple(relationship_parent_ids),
            target_ids=tuple(relationship_child_ids),
            slice_indices=tuple(relationship_slice_indices),
            slice_count=len(label_frames),
        ),
        save_color_coded_image=save_color_coded_image,
        display_mode=display_mode,
    )


def _initial_tracking_state() -> _TrackingLoopState:
    return _TrackingLoopState()


def _split_track_count(track_labels: np.ndarray) -> int:
    return sum(
        1 for count in _positive_value_counts(track_labels).values() if count > 1
    )


def _tracking_transition_counts(
    previous_labels: np.ndarray,
    current_labels: np.ndarray,
    previous_track_labels: np.ndarray,
    current_track_labels: np.ndarray,
    tracking_backend_provider: BackendProviderInput,
) -> tuple[int, int, int]:
    previous_counts = _positive_value_counts(previous_track_labels)
    current_counts = _positive_value_counts(current_track_labels)
    split_count = sum(1 for count in current_counts.values() if count > 1)
    lost_count, overlap_merge_count = (
        ObjectTrackingBackendStrategy.for_memory_type(
            backend_provider=tracking_backend_provider
        ).overlap_transition_counts(
            previous_labels, current_labels, previous_track_labels, current_track_labels
        )
    )
    track_merge_count = sum(
        previous_counts[track_label] - current_counts[track_label]
        for track_label in set(previous_counts) | set(current_counts)
        if 0 < current_counts.get(track_label, 0) < previous_counts.get(track_label, 0)
    )
    merge_count = max(overlap_merge_count, track_merge_count)
    return (int(lost_count), int(split_count), int(merge_count))


def _positive_value_counts(values: np.ndarray) -> dict[int, int]:
    counts: dict[int, int] = {}
    for value in np.asarray(values, dtype=int).ravel():
        if value <= 0:
            continue
        counts[value] = counts.get(value, 0) + 1
    return counts



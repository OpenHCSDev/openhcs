"""Tracking backends for CellProfiler-compatible TrackObjects."""

from __future__ import annotations
from openhcs.core.callable.object_label_execution_modes import FullStackLabels
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_row_values import measurement_row_has_object_identity
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.payload.field_spec import FieldSpec

from openhcs.core.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationshipDeclaration,
)
from openhcs.interop.cellprofiler.measurement_scope import CELLPROFILER_SCOPE_NAMES

from dataclasses import dataclass, field
from enum import Enum
from typing import Annotated, ClassVar, NamedTuple

import numpy as np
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
from openhcs.processing.backends.cellprofiler.segmentation.tracking_backend import (
    TrackingMethod,
    TrackObjectsMethodStrategy,
)
from openhcs.processing.backends.cellprofiler.segmentation.tracking_display import (
    TrackingDisplayMode,
    TrackingImageDisplayStrategy,
)
from openhcs.processing.backends.cellprofiler.segmentation.tracking_numba_backend import (
    ObjectTrackingBackendStrategy,
    TrackingFrameRequest,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)

from openhcs.core.axes.axis_declarations import TimeAxis

from openhcs.core.artifacts.kinds import (
    ArtifactType,
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    RelationshipsArtifactType,
)
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import (object_label_input_execution_mode, required_axis_roles, special_inputs)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.interop.cellprofiler.image_normalization import (
    normalize_cellprofiler_image_payload,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.runtime_output_matching import RuntimeOutputBundle
from openhcs.core.payload.runtime_tabular_values import (
    MeasurementObjectRowIdentity,
    measurement_row_mapping,
)
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementScope,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.core.callable.processing_contracts import (
    Pure3DContract,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    CellProfilerObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
)
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.interop.cellprofiler.runtime.output_record_request import (
CellProfilerOutputRecordRequest,
)
from openhcs.core.steps.function_runtime import RuntimeCallableArgument

class TrackObjectsObjectMeasurementRowPolicy(CellProfilerObjectMeasurementRowPolicy):
    """TrackObjects emits object rows and image-level tracking counts together."""

    explicit_row_ownership_required = True

    def row_is_object_scoped(self, row: RuntimeCallableArgument) -> bool:
        row_mapping = measurement_row_mapping(row)
        return measurement_row_has_object_identity(row_mapping)

    def image_row_source_image_name(self, source_image_name: str | None) -> str:
        """Own image-level counts without qualifying them by an input channel."""

        del source_image_name
        return CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE].casefold()


class TrackObjectsModule(
    TrackObjectsObjectMeasurementRowPolicy,
    FieldDerivedMeasurementFeatureModule,
    NoObjectNameMeasurementRecordMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    ObjectArtifactInputModule,
    CurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    module_name = "TrackObjects"
    function_name = "track_objects"
    parent_relationship_type = "Parent"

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
    output_image_setting = "Name the output image"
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

    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )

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
        output_image_binding,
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
    def tracking_method(cls, module: ModuleBlock) -> TrackingMethod:
        """Return the nominal tracking method declared by one module."""

        method = coerce_cellprofiler_enum(
            TrackingMethod,
            required_setting_value(module, cls.tracking_method_setting),
        )
        TrackObjectsMethodStrategy.require_supported_method(method)
        return method

    @classmethod
    def tracked_object_input(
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

        cls.tracking_method(module)
        tracked_objects = cls.tracked_object_input(module, artifact_inputs)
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
        tracking_method = cls.tracking_method(module)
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


class MovementModel(Enum):
    """CellProfiler TrackObjects movement model for LAP-style settings."""

    RANDOM = "random"
    VELOCITY = "velocity"
    BOTH = "both"


@dataclass
class TrackingResult:
    """Tracking measurements for objects in current frame."""

    slice_index: int
    object_count: int
    new_object_count: int
    lost_object_count: int
    split_count: int
    merge_count: int


@dataclass
class ObjectTrackingData:
    """Per-object tracking data."""

    label: np.ndarray
    parent_object_number: np.ndarray
    parent_image_number: np.ndarray
    trajectory_x: np.ndarray
    trajectory_y: np.ndarray
    distance_traveled: np.ndarray
    displacement: np.ndarray
    integrated_distance: np.ndarray
    linearity: np.ndarray
    lifetime: np.ndarray


TrackingObjectFrameKey = tuple[int, int]


@dataclass(slots=True)
class TrackingObjectMeasurement(MeasurementFeatureRecord):
    """Raw TrackObjects measurements before CP row projection."""

    measurement_value_field: ClassVar[MeasurementRowValueField] = (
        MeasurementRowValueField.MEASUREMENT_VALUE
    )
    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_label: Annotated[int, MeasurementRowAxisField.OBJECT_LABEL]
    scale: Annotated[int, MeasurementRowAxisField.SCALE]
    displacement: float
    distance_traveled: float
    final_age: int
    integrated_distance: float
    label: int
    lifetime: int
    linearity: float
    parent_image_number: int
    parent_object_number: int
    trajectory_x: float
    trajectory_y: float


@dataclass(frozen=True, slots=True)
class TrackingImageMeasurement(MeasurementFeatureRecord):
    """Raw TrackObjects image-level count measurements."""

    measurement_value_field: ClassVar[MeasurementRowValueField] = (
        MeasurementRowValueField.MEASUREMENT_VALUE
    )
    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    scale: Annotated[int, MeasurementRowAxisField.SCALE]
    new_object_count: int
    lost_object_count: int
    split_object_count: int
    merged_object_count: int


class TrackingFrameResult(NamedTuple):
    """Completed frame measurements and their shared label-centroid domain."""

    slice_index: int
    object_rows: list[TrackingObjectMeasurement]
    new_object_count: int
    lost_object_count: int
    split_count: int
    merge_count: int
    centers: tuple[np.ndarray, np.ndarray]


TrackingFrameResults = list[TrackingFrameResult]


@dataclass(frozen=True, slots=True)
class TrackObjectsResult(RuntimeOutputBundle):
    """Nominal TrackObjects result with its temporal CP relationship."""

    output_image: RuntimeArrayData
    parent_relationship: DirectedObjectRelationshipPayload
    tracking_measurements: ConcatenatedColumnarRows

    @classmethod
    def from_frames(
        cls,
        *,
        image: RuntimeArrayData,
        labels: ObjectLabelValue,
        frame_results: TrackingFrameResults,
        measurement_scale: int,
        parent_relationship: DirectedObjectRelationshipPayload,
        save_color_coded_image: bool,
        display_mode: TrackingDisplayMode,
    ) -> TrackObjectsResult:
        """Assemble the image and measurement ABI from completed tracking frames."""
        _apply_final_age_measurements(frame_results)
        object_measurements = []
        image_measurements = []
        for frame_result in frame_results:
            object_measurements.extend(frame_result.object_rows)
            image_measurements.append(
                TrackingImageMeasurement(
                    slice_index=frame_result.slice_index,
                    scale=measurement_scale,
                    new_object_count=frame_result.new_object_count,
                    lost_object_count=frame_result.lost_object_count,
                    split_object_count=frame_result.split_count,
                    merged_object_count=frame_result.merge_count,
                )
            )
        if np.asarray(image).ndim != 3:
            raise ValueError("TrackObjects requires a declared 3-D timepoint stack.")
        output_image = image
        if save_color_coded_image:
            display = TrackingImageDisplayStrategy.for_enum_member(display_mode)
            rendered = np.stack(
                tuple(
                    display.render_frame(
                        frame,
                        np.array(
                            [row.label for row in frame_result.object_rows],
                            dtype=np.int64,
                        ),
                        frame_result.centers,
                    )
                    for frame, frame_result in zip(
                        _label_frames(labels), frame_results, strict=True
                    )
                )
            )
            normalized = normalize_cellprofiler_image_payload(rendered)
            metadata = normalized.metadata.with_axis(ColourSampleAxisSpec(), -1).with_source_context_from(labels.metadata)
            output_image = metadata.payload_with(normalized.data, None)
        return cls(
            output_image=output_image,
            parent_relationship=parent_relationship,
            tracking_measurements=ConcatenatedColumnarRows(
                (
                    DataclassMeasurementColumnarRows(
                        tuple(object_measurements), row_type=TrackingObjectMeasurement
                    ),
                    DataclassMeasurementColumnarRows(
                        tuple(image_measurements), row_type=TrackingImageMeasurement
                    ),
                )
            ),
        )

    def as_runtime_tuple(
        self,
    ) -> tuple[
        RuntimeArrayData,
        DirectedObjectRelationshipPayload,
        ConcatenatedColumnarRows,
    ]:
        """Lower to the canonical image, relationship, and measurement ABI."""

        return (
            self.output_image,
            self.parent_relationship,
            self.tracking_measurements,
        )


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
    tracking_strategy = TrackObjectsMethodStrategy.for_method(tracking_method)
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
            tracking_strategy.track(
                frame_request,
                tracking_backend_provider,
            )
        )
        parent_img_nums = np.where(parent_obj_nums > 0, image_number - 1, 0)
        relationship_pairs = tracking_strategy.relationship_pairs(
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


def _label_frames(labels: ObjectLabelValue) -> np.ndarray:
    if not isinstance(labels, ObjectLabelValue):
        raise TypeError("TrackObjects requires a nominal ObjectLabelValue input.")
    plane_count = labels.declared_plane_count()
    if plane_count is None:
        raise ValueError(
            "TrackObjects requires object labels with a declared plane domain."
        )
    label_array = object_label_dense_array(labels, dtype=np.int32)
    if label_array.ndim != 3 or label_array.shape[0] != plane_count:
        raise ValueError(
            "TrackObjects requires one dense 2-D label plane per declared timepoint; "
            f"got shape {label_array.shape!r} for {plane_count} planes."
        )
    return label_array


@dataclass(frozen=True)
class _TrackingObjectState:
    origin: tuple[float, float]
    previous: tuple[float, float]
    integrated_distance: float
    lifetime: int


def _tracking_object_rows(
    centers: tuple[np.ndarray, np.ndarray],
    *,
    slice_index: int,
    measurement_scale: int,
    track_labels: np.ndarray,
    parent_object_numbers: np.ndarray,
    parent_image_numbers: np.ndarray,
    previous_object_states: dict[int, _TrackingObjectState],
) -> list[TrackingObjectMeasurement]:
    y_centers, x_centers = centers
    next_object_states: dict[int, _TrackingObjectState] = {}
    rows: list[TrackingObjectMeasurement] = []
    for object_index, track_label in enumerate(track_labels):
        object_number = object_index + 1
        track_id = int(track_label)
        y = float(y_centers[object_index])
        x = float(x_centers[object_index])
        parent_object_number = int(parent_object_numbers[object_index])
        previous_state = (
            previous_object_states.get(parent_object_number)
            if parent_object_number > 0
            else None
        )
        if previous_state is None:
            origin = (y, x)
            previous = (y, x)
            integrated_distance = 0.0
            lifetime = 1
        else:
            origin = previous_state.origin
            previous = previous_state.previous
            integrated_distance = previous_state.integrated_distance
            lifetime = previous_state.lifetime + 1
        trajectory_y = y - float(previous[0])
        trajectory_x = x - float(previous[1])
        distance_traveled = float(np.hypot(trajectory_y, trajectory_x))
        integrated_distance += distance_traveled
        displacement = float(np.hypot(y - float(origin[0]), x - float(origin[1])))
        linearity = (
            displacement / integrated_distance
            if integrated_distance > 0.0
            else float("nan")
        )
        next_object_states[object_number] = _TrackingObjectState(
            origin=origin,
            previous=(y, x),
            integrated_distance=integrated_distance,
            lifetime=lifetime,
        )
        rows.append(
            TrackingObjectMeasurement(
                slice_index=slice_index,
                object_label=object_number,
                scale=measurement_scale,
                displacement=displacement,
                distance_traveled=distance_traveled,
                final_age=float("nan"),
                integrated_distance=integrated_distance,
                label=track_id,
                lifetime=lifetime,
                linearity=linearity,
                parent_image_number=int(parent_image_numbers[object_index]),
                parent_object_number=int(parent_object_numbers[object_index]),
                trajectory_x=trajectory_x,
                trajectory_y=trajectory_y,
            )
        )
    previous_object_states.clear()
    previous_object_states.update(next_object_states)
    return rows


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


def _apply_final_age_measurements(frame_results: TrackingFrameResults) -> None:
    labels_by_frame: dict[int, set[int]] = {}
    object_values: dict[TrackingObjectFrameKey, tuple[int, int]] = {}
    final_age_records: dict[TrackingObjectFrameKey, TrackingObjectMeasurement] = {}
    for frame_result in frame_results:
        slice_index = frame_result.slice_index
        for measurement in frame_result.object_rows:
            object_label = measurement.object_label
            key = (slice_index, object_label)
            track_label = int(float(measurement.label))
            labels_by_frame.setdefault(slice_index, set()).add(track_label)
            object_values[key] = (track_label, int(measurement.lifetime))
            final_age_records[key] = measurement
    last_slice_index = frame_results[-1].slice_index if frame_results else 0
    for (slice_index, object_label), (track_label, lifetime) in object_values.items():
        next_labels = labels_by_frame.get(slice_index + 1, set())
        if slice_index != last_slice_index and track_label in next_labels:
            continue
        final_age_records[slice_index, object_label].final_age = int(lifetime)



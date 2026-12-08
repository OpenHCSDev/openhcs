"""Image-quality backends for CellProfiler-compatible processing."""

from __future__ import annotations
from collections.abc import Iterator
from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_row_values import is_structural_missing_measurement_cell
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.payload.field_spec import FieldSpec


from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from enum import Enum
import logging
import time
from types import MappingProxyType
from typing import Annotated, ClassVar

from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedMeasurementFeatureModule
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_quality_backend import (
    image_quality_focus_score,
    image_quality_haralick_correlation,
    image_quality_local_focus_score,
    image_quality_power_spectrum_slope,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_quality_thresholds import (
    ImageQualityOtsuObjective,
    ImageQualityThresholdMethod,
    image_quality_threshold,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
)
import numpy as np

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.memory.decorators import numpy
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
    MeasurementProjectedColumnarRows,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementScope,
    MeasurementSubject,
)
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.parser import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import ImageMeasurementInputModule
from openhcs.interop.cellprofiler.runtime.measurement_recording import SourceQualifiedInputPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
    measurement_source_image_name_for_projected_slice,
    measurement_source_image_name_for_unstacked_slice,
)
from openhcs.interop.cellprofiler.setting_names import (
    optional_setting_value,
    setting_values,
    split_symbol_names,
)
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext


class ImageQualityThresholdAggregate(Enum):
    """Experiment-level reductions declared by MeasureImageQuality."""

    def __new__(cls, value: str, reducer: Callable[[np.ndarray], np.floating]):
        member = object.__new__(cls)
        member._value_ = value
        member._reducer = reducer
        return member

    MEAN = ("mean", np.mean)
    MEDIAN = ("median", np.median)
    STANDARD_DEVIATION = ("std", np.std)

    def feature_field_name(self, method: ImageQualityThresholdMethod) -> str:
        """Return the field-derived native aggregate feature member."""

        return f"threshold_{self.value}_{method.value}"

    def reduce(self, values: Sequence[float]) -> float:
        """Reduce finite plate values with CellProfiler's population statistic."""

        return float(self._reducer(np.asarray(values, dtype=np.float64)))


class MeasureImageQualityModule(
    SourceQualifiedInputPayloadMeasurementRecordMixin,
    FieldDerivedMeasurementFeatureModule,
    SourceQualifiedMeasurementFeatureModule,
    ImageMeasurementInputModule,
):
    module_name = "MeasureImageQuality"
    function_name = "measure_image_quality"
    measurement_category_prefixes = (("image", "quality"), ("quality",))
    measurement_feature_family = "ImageQuality"
    scale_qualified_measurement_feature_prefixes = (("local", "focus", "score"),)
    image_selection_setting = "Calculate metrics for which images?"
    all_loaded_images_selection = "All loaded images"
    selected_images_selection = "Select..."
    selected_images_setting: ClassVar[str] = "Select the images to measure"
    image_count_setting = "Image count"
    scale_count_setting = "Scale count"
    threshold_count_setting = "Threshold count"
    include_scaling_setting = "Include the image rescaling value?"
    calculate_blur_setting = "Calculate blur metrics?"
    blur_scale_setting = "Spatial scale for blur measurements"
    calculate_saturation_setting = "Calculate saturation metrics?"
    calculate_intensity_setting = "Calculate intensity metrics?"
    calculate_threshold_setting = "Calculate thresholds?"
    use_all_threshold_methods_setting = "Use all thresholding methods?"
    threshold_method_setting = "Select a thresholding method"
    object_fraction_setting = "Typical fraction of the image covered by objects"
    otsu_class_count_setting = "Two-class or three-class thresholding?"
    otsu_objective_setting = "Minimize the weighted variance or the entropy?"
    otsu_assignment_setting = "Assign pixels in the middle intensity class to the foreground or the background?"
    ignored_settings = (
        image_count_setting,
        image_selection_setting,
        threshold_count_setting,
        use_all_threshold_methods_setting,
        scale_count_setting,
    )
    setting_bindings = (
        SettingToKeywordBinding(
            include_scaling_setting,
            "include_scaling",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            calculate_blur_setting, "calculate_blur", parse_cellprofiler_bool
        ),
        SettingToKeywordBinding(
            calculate_saturation_setting,
            "calculate_saturation",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            calculate_intensity_setting,
            "calculate_intensity",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            calculate_threshold_setting,
            "calculate_threshold",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            object_fraction_setting,
            "object_fraction",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            blur_scale_setting,
            "blur_scales",
            parse_cellprofiler_int,
            repeated=True,
        ),
        SettingToKeywordBinding(
            threshold_method_setting,
            "threshold_method",
            cellprofiler_enum_setting_parser(ImageQualityThresholdMethod),
        ),
        SettingToKeywordBinding(
            otsu_class_count_setting,
            "otsu_class_count",
            cellprofiler_enum_setting_parser(CellProfilerOtsuMethod),
        ),
        SettingToKeywordBinding(
            otsu_objective_setting,
            "otsu_objective",
            cellprofiler_enum_setting_parser(ImageQualityOtsuObjective),
        ),
        SettingToKeywordBinding(
            otsu_assignment_setting,
            "assign_middle_to_foreground",
            cellprofiler_enum_setting_parser(CellProfilerThresholdAssignment),
        ),
    )

    measurement_feature_token_aliases = (("mad", "MAD"),)

    @classmethod
    def _threshold_feature_identity(
        cls,
        feature_name: str,
    ) -> tuple[ImageQualityThresholdMethod, str] | None:
        """Parse one exact source-qualified threshold feature emitted by this module."""

        for method in ImageQualityThresholdMethod:
            prefix = f"{cls.measurement_feature_name(method.feature_field_name)}_"
            if feature_name.startswith(prefix) and len(feature_name) > len(prefix):
                return method, feature_name[len(prefix) :]
        return None

    @classmethod
    def experiment_measurement_tables(
        cls,
        tables: Sequence[MeasurementTable],
    ) -> Iterator[MeasurementTable]:
        """Derive native threshold summary measurements across the plate."""

        values_by_identity: dict[
            tuple[ImageQualityThresholdMethod, str],
            list[float],
        ] = {}
        for table in tables:
            if not table.subject.scope.is_sample:
                continue
            for field in table.rows.fields:
                identity = cls._threshold_feature_identity(field.name)
                if identity is None:
                    continue
                for value in table.rows.column_values(field.name):
                    if value is None or is_structural_missing_measurement_cell(value):
                        continue
                    numeric_value = float(value)
                    if np.isfinite(numeric_value):
                        values_by_identity.setdefault(identity, []).append(
                            numeric_value
                        )
        if not values_by_identity:
            return

        experiment_row: dict[str, float] = {}
        fields: list[FieldSpec] = []
        for (method, suffix), values in values_by_identity.items():
            for aggregate in ImageQualityThresholdAggregate:
                feature_name = cls.measurement_feature_name(
                    aggregate.feature_field_name(method),
                    suffix,
                )
                experiment_row[feature_name] = aggregate.reduce(values)
                fields.append(FieldSpec(feature_name, float, required=False))
        yield MeasurementTable(
            name=f"{cls.module_name}_experiment_measurements",
            rows=MeasurementProjectedColumnarRows(
                MappingProxyType(
                    {field.name: (experiment_row[field.name],) for field in fields}
                ),
                fields=tuple(fields),
            ),
            subject=MeasurementSubject(MeasurementScope.RUN),
            measurement_feature_owner=cls,
        )

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project image-quality records into source-qualified CP features."""

        source_metadata: ImagePayloadMetadata
        plane_projection: RuntimePlaneAxisValueProjection | None

        @classmethod
        def for_request(cls, module_type, request):
            return cls(
                request.output_value,
                module_type=module_type,
                source_metadata=request.source.payload.metadata,
                plane_projection=request.source.plane_projection,
            )

        def rows(self) -> ColumnarRows:
            source_rows = self.results
            if not source_rows.fields:
                return MeasurementSparseColumnarRows.from_rows((), fields=())

            fields_by_name = {field.name: field for field in source_rows.fields}
            slice_field_name = MeasurementRowAxisField.SLICE_INDEX.value
            source_field_name = MeasurementRowAxisField.SOURCE_IMAGE_NAME.value
            scale_field_name = MeasurementRowAxisField.SCALE.value
            feature_field_name = MeasurementRowAxisField.FEATURE_NAME.value
            value_field_name = MeasurementRowValueField.RESULT_VALUE.value
            projected_fields: dict[str, FieldSpec] = {}
            if slice_field_name in fields_by_name:
                projected_fields[slice_field_name] = fields_by_name[slice_field_name]
            projected_fields[source_field_name] = FieldSpec(source_field_name, str)
            rows_by_slice: dict[int, dict[str, object]] = {}

            plane_projection = self.plane_projection
            for source_row in source_rows.iter_row_mappings():
                slice_index = int(source_row[slice_field_name])
                source_image_name = (
                    measurement_source_image_name_for_unstacked_slice(
                        self.source_metadata,
                        slice_index,
                    )
                    if plane_projection is None
                    else measurement_source_image_name_for_projected_slice(
                        self.source_metadata,
                        plane_projection,
                        slice_index,
                    )
                )
                projected_row = rows_by_slice.setdefault(
                    slice_index,
                    {
                        slice_field_name: slice_index,
                        source_field_name: source_image_name,
                    },
                )
                if projected_row[source_field_name] != source_image_name:
                    raise ValueError(
                        "MeasureImageQuality runtime slice has conflicting source "
                        f"identity: {projected_row[source_field_name]!r} != "
                        f"{source_image_name!r}."
                    )
                scale = source_row.get(scale_field_name)
                qualifiers = (source_image_name, scale)
                for field in source_rows.fields:
                    if field.name in MeasurementRowAxisField.field_names():
                        continue
                    if field.name in MeasurementRowValueField.field_names():
                        continue
                    value = source_row.get(field.name)
                    if value is None:
                        continue
                    projected_name = self.module_type.measurement_feature_name(
                        field.name,
                        *qualifiers,
                    )
                    if projected_name in projected_row:
                        raise ValueError(
                            "MeasureImageQuality emitted duplicate feature "
                            f"{projected_name!r} for runtime slice {slice_index}."
                        )
                    projected_row[projected_name] = value
                    projected_fields.setdefault(
                        projected_name,
                        FieldSpec(projected_name, field.dtype, required=False),
                    )

                feature_name = source_row.get(feature_field_name)
                if feature_name is None:
                    continue
                projected_name = self.module_type.measurement_feature_name(
                    str(feature_name),
                    *qualifiers,
                )
                if projected_name in projected_row:
                    raise ValueError(
                        "MeasureImageQuality emitted duplicate threshold feature "
                        f"{projected_name!r} for runtime slice {slice_index}."
                    )
                projected_row[projected_name] = source_row[value_field_name]
                value_field = fields_by_name[value_field_name]
                projected_fields.setdefault(
                    projected_name,
                    FieldSpec(projected_name, value_field.dtype, required=False),
                )

            return MeasurementSparseColumnarRows.from_rows(
                tuple(rows_by_slice.values()),
                fields=tuple(projected_fields.values()),
            )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is not None:
            selection = optional_setting_value(module, cls.image_selection_setting)
            if (
                selection == cls.selected_images_selection
                and not cls._selected_image_names(module)
            ):
                raise ValueError(
                    f"Module {module.name}({module.module_num}) selects explicit "
                    "images but declares no image artifact identities."
                )
            if selection not in (
                None,
                cls.all_loaded_images_selection,
                cls.selected_images_selection,
            ):
                raise ValueError(
                    "Unsupported MeasureImageQuality image-selection mode "
                    f"{selection!r} in module "
                    f"{module.name}({module.module_num})."
                )
        return bindings

    @classmethod
    def artifact_inputs_for_binding(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve the all-loaded image role from its typed main-flow domain."""

        if (
            binding is not cls.image_measurement_binding
            or optional_setting_value(module, cls.image_selection_setting)
            != cls.all_loaded_images_selection
        ):
            return super().artifact_inputs_for_binding(
                module,
                binding=binding,
                invocation_key=invocation_key,
                step_context=step_context,
            )
        return tuple(
            cls.require_available_artifact_input(
                module,
                binding=binding,
                name=spec.name,
                invocation_key=invocation_key,
                step_context=step_context,
            )
            for spec in step_context.main_flow_artifacts.of_artifact_type(
                ImageArtifactType
            )
        )

    @classmethod
    def invocation_module_blocks(cls, module: ModuleBlock) -> tuple[ModuleBlock, ...]:
        """Expose each serialized image-settings group as one public invocation."""
        image_count_value = optional_setting_value(module, cls.image_count_setting)
        if image_count_value is None:
            return (module,)
        image_count = parse_cellprofiler_int(image_count_value)
        if image_count <= 1:
            return (module,)
        groups = cls._image_setting_group_records(module, image_count=image_count)
        return tuple(cls._image_setting_group_module(module, group) for group in groups)

    @classmethod
    def _image_setting_group_records(
        cls,
        module: ModuleBlock,
        *,
        image_count: int,
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        records = module.iter_settings()
        header_count = 2 + 2 * image_count
        if len(records) < header_count:
            raise ValueError(
                f"MeasureImageQuality({module.module_num}) declares {image_count} "
                "image setting groups but has an incomplete count header."
            )
        expected_header = (
            cls.image_selection_setting,
            cls.image_count_setting,
            *(
                setting_name
                for _group_index in range(image_count)
                for setting_name in (
                    cls.scale_count_setting,
                    cls.threshold_count_setting,
                )
            ),
        )
        actual_header = tuple(record.name for record in records[:header_count])
        if actual_header != expected_header:
            raise ValueError(
                f"MeasureImageQuality({module.module_num}) setting header does not "
                f"match revision-{module.variable_revision_number} schema: "
                f"{actual_header!r}."
            )

        scale_counts = tuple(
            parse_cellprofiler_int(records[2 + group_index * 2].value)
            for group_index in range(image_count)
        )
        threshold_counts = tuple(
            parse_cellprofiler_int(records[3 + group_index * 2].value)
            for group_index in range(image_count)
        )
        groups: list[tuple[ModuleSetting, ...]] = []
        cursor = header_count
        for group_index, (scale_count, threshold_count) in enumerate(
            zip(scale_counts, threshold_counts, strict=True)
        ):
            group_size = 7 + scale_count + threshold_count * 5
            group = records[cursor : cursor + group_size]
            if len(group) != group_size:
                raise ValueError(
                    f"MeasureImageQuality({module.module_num}) image setting group "
                    f"{group_index + 1} is incomplete."
                )
            expected_names = (
                cls.selected_images_setting,
                cls.include_scaling_setting,
                cls.calculate_blur_setting,
                *((cls.blur_scale_setting,) * scale_count),
                cls.calculate_saturation_setting,
                cls.calculate_intensity_setting,
                cls.calculate_threshold_setting,
                cls.use_all_threshold_methods_setting,
                *(
                    setting_name
                    for _threshold_index in range(threshold_count)
                    for setting_name in (
                        cls.threshold_method_setting,
                        cls.object_fraction_setting,
                        cls.otsu_class_count_setting,
                        cls.otsu_objective_setting,
                        cls.otsu_assignment_setting,
                    )
                ),
            )
            actual_names = tuple(record.name for record in group)
            if actual_names != expected_names:
                raise ValueError(
                    f"MeasureImageQuality({module.module_num}) image setting group "
                    f"{group_index + 1} does not match revision-"
                    f"{module.variable_revision_number} schema: {actual_names!r}."
                )
            groups.append(group)
            cursor += group_size
        if cursor != len(records):
            raise ValueError(
                f"MeasureImageQuality({module.module_num}) has unconsumed setting "
                f"rows after its {image_count} declared image groups."
            )
        return tuple(groups)

    @classmethod
    def _image_setting_group_module(
        cls,
        module: ModuleBlock,
        group: tuple[ModuleSetting, ...],
    ) -> ModuleBlock:
        scale_count = sum(record.name == cls.blur_scale_setting for record in group)
        threshold_count = sum(
            record.name == cls.threshold_method_setting for record in group
        )
        records = (
            ModuleSetting(cls.image_selection_setting, cls.selected_images_selection),
            ModuleSetting(cls.image_count_setting, "1"),
            ModuleSetting(cls.scale_count_setting, str(scale_count)),
            ModuleSetting(cls.threshold_count_setting, str(threshold_count)),
            *group,
        )
        return replace(
            module,
            setting_records=list(records),
        )

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        selected_images = cls._selected_image_names(module)
        parameter_name = cls.image_measurement_binding.require_parameter_name()
        if selected_images:
            kwargs[parameter_name] = selected_images
        else:
            kwargs.pop(parameter_name, None)
        blur_scales = tuple(
            parse_cellprofiler_int(value)
            for value in setting_values(module, cls.blur_scale_setting)
        )
        if blur_scales:
            kwargs["blur_scales"] = blur_scales
        return BoundModuleSettings(
            kwargs,
            bound.unmapped_kwargs,
            bound.setting_coverage,
        )

    @classmethod
    def _selected_image_names(cls, module: ModuleBlock) -> tuple[str, ...]:
        return tuple(
            image_name
            for value in setting_values(
                module,
                cls.image_measurement_binding.setting_name,
            )
            for image_name in split_symbol_names(value)
        )


logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


class ImageQualityMeasurementRecord(MeasurementFeatureRecord):
    """Producer-owned image-quality feature record."""


@dataclass
class ImageQualityIntensityMetrics(ImageQualityMeasurementRecord):
    """Intensity feature family emitted only when intensity metrics are enabled."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    total_area: float = 0.0
    total_intensity: float = 0.0
    mean_intensity: float = 0.0
    median_intensity: float = 0.0
    std_intensity: float = 0.0
    mad_intensity: float = 0.0
    min_intensity: float = 0.0
    max_intensity: float = 0.0


@dataclass
class ImageQualityBlurSummaryMetrics(ImageQualityMeasurementRecord):
    """Blur features without an indexed native descriptor."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    focus_score: float = 0.0
    power_log_log_slope: float = 0.0


@dataclass
class ImageQualitySaturationMetrics(ImageQualityMeasurementRecord):
    """Saturation feature family emitted only when explicitly enabled."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    percent_maximal: float = 0.0
    percent_minimal: float = 0.0


@dataclass
class ImageQualityScalingMetrics(ImageQualityMeasurementRecord):
    """Source intensity scale emitted only when explicitly enabled."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    scaling: float = float("nan")


@dataclass
class ImageQualityBlurMetrics(ImageQualityMeasurementRecord):
    """Blur features qualified by their native spatial scale."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    scale: Annotated[str | None, MeasurementRowAxisField.SCALE] = "20"
    local_focus_score: float = 0.0
    correlation: float = 0.0


@dataclass
class ImageQualityThresholdMetrics(ImageQualityMeasurementRecord):
    """One threshold feature with its method-owned native descriptor."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    feature_name: Annotated[str, MeasurementRowAxisField.FEATURE_NAME]
    scale: Annotated[str | None, MeasurementRowAxisField.SCALE]
    result_value: float = 0.0


def image_quality_saturation(pixel_data: np.ndarray) -> tuple[float, float]:
    """Calculate percent of pixels at max and min values."""
    if pixel_data.size == 0:
        return (0.0, 0.0)
    pixel_count = pixel_data.size
    max_val = np.max(pixel_data)
    min_val = np.min(pixel_data)
    num_maximal = np.sum(pixel_data == max_val)
    num_minimal = np.sum(pixel_data == min_val)
    return (
        100.0 * float(num_maximal) / float(pixel_count),
        100.0 * float(num_minimal) / float(pixel_count),
    )


def image_quality_intensity_metrics(
    pixel_data: np.ndarray,
) -> ImageQualityIntensityMetrics:
    """Calculate intensity-based image quality metrics."""
    if pixel_data.size == 0:
        return ImageQualityIntensityMetrics(
            total_area=0.0,
            total_intensity=0.0,
            mean_intensity=0.0,
            median_intensity=0.0,
            std_intensity=0.0,
            mad_intensity=0.0,
            min_intensity=0.0,
            max_intensity=0.0,
        )
    pixel_median = np.median(pixel_data)
    return ImageQualityIntensityMetrics(
        total_area=float(pixel_data.size),
        total_intensity=float(np.sum(pixel_data)),
        mean_intensity=float(np.mean(pixel_data)),
        median_intensity=float(pixel_median),
        std_intensity=float(np.std(pixel_data)),
        mad_intensity=float(np.median(np.abs(pixel_data - pixel_median))),
        min_intensity=float(np.min(pixel_data)),
        max_intensity=float(np.max(pixel_data)),
    )


def _finite_scalar(value: object) -> float:
    array = np.asarray(value, dtype=float)
    if array.size != 1:
        return 0.0
    scalar = float(array.ravel()[0])
    return scalar if np.isfinite(scalar) else 0.0


@numpy(contract=Pure2DContract)
def measure_image_quality(
    image: ImagePayload,
    include_scaling: bool = True,
    calculate_blur: bool = True,
    calculate_saturation: bool = True,
    calculate_intensity: bool = True,
    calculate_threshold: bool = True,
    object_fraction: float = 0.1,
    blur_scales: tuple[int, ...] = (20,),
    threshold_method: ImageQualityThresholdMethod = ImageQualityThresholdMethod.OTSU,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    otsu_objective: ImageQualityOtsuObjective = (
        ImageQualityOtsuObjective.WEIGHTED_VARIANCE
    ),
    assign_middle_to_foreground: CellProfilerThresholdAssignment = (
        CellProfilerThresholdAssignment.FOREGROUND
    ),
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, ColumnarRows]:
    """Measure CellProfiler-compatible image-quality metrics."""
    total_started_at = time.perf_counter()
    records: list[ImageQualityMeasurementRecord] = []
    phase_started_at = time.perf_counter()
    intensity_scale = image.intensity_scale()
    pixel_data = np.asarray(image, dtype=np.float32)
    runtime_profiler.log(
        "miq_prepare_image",
        time.perf_counter() - phase_started_at,
        function="measure_image_quality",
    )
    if include_scaling:
        records.append(
            ImageQualityScalingMetrics(
                slice_index=0,
                scaling=(
                    float(intensity_scale)
                    if intensity_scale is not None
                    else float("nan")
                ),
            )
        )
    if calculate_blur:
        blur_summary = ImageQualityBlurSummaryMetrics(slice_index=0)
        phase_started_at = time.perf_counter()
        blur_summary.focus_score = image_quality_focus_score(pixel_data)
        runtime_profiler.log(
            "miq_focus_score",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        for blur_scale in blur_scales:
            blur_metrics = ImageQualityBlurMetrics(
                slice_index=0,
                scale=str(int(blur_scale)),
            )
            phase_started_at = time.perf_counter()
            blur_metrics.local_focus_score = image_quality_local_focus_score(
                pixel_data, blur_scale
            )
            runtime_profiler.log(
                "miq_local_focus_score",
                time.perf_counter() - phase_started_at,
                function="measure_image_quality",
                scale=int(blur_scale),
            )
            phase_started_at = time.perf_counter()
            blur_metrics.correlation = image_quality_haralick_correlation(
                pixel_data, blur_scale, backend_provider=backend_provider
            )
            runtime_profiler.log(
                "miq_correlation",
                time.perf_counter() - phase_started_at,
                function="measure_image_quality",
                scale=int(blur_scale),
            )
            records.append(blur_metrics)
        phase_started_at = time.perf_counter()
        blur_summary.power_log_log_slope = image_quality_power_spectrum_slope(
            pixel_data, backend_provider=backend_provider
        )
        runtime_profiler.log(
            "miq_power_log_log_slope",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        records.insert(0, blur_summary)
    if calculate_saturation:
        saturation_metrics = ImageQualitySaturationMetrics(slice_index=0)
        phase_started_at = time.perf_counter()
        (
            saturation_metrics.percent_maximal,
            saturation_metrics.percent_minimal,
        ) = image_quality_saturation(pixel_data)
        runtime_profiler.log(
            "miq_saturation",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        records.append(saturation_metrics)
    if calculate_intensity:
        phase_started_at = time.perf_counter()
        intensity_metrics = image_quality_intensity_metrics(pixel_data)
        runtime_profiler.log(
            "miq_intensity",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
        )
        records.append(intensity_metrics)
    if calculate_threshold:
        phase_started_at = time.perf_counter()
        threshold_metrics = ImageQualityThresholdMetrics(
            slice_index=0,
            feature_name=threshold_method.feature_field_name,
            scale=threshold_method.descriptor_scale(
                otsu_class_count=otsu_class_count,
                otsu_objective=otsu_objective,
                assign_middle_to_foreground=assign_middle_to_foreground,
            ),
        )
        threshold_metrics.result_value = image_quality_threshold(
            pixel_data,
            threshold_method,
            object_fraction=object_fraction,
            otsu_class_count=otsu_class_count,
            otsu_objective=otsu_objective,
            assign_middle_to_foreground=assign_middle_to_foreground,
        )
        runtime_profiler.log(
            "miq_threshold",
            time.perf_counter() - phase_started_at,
            function="measure_image_quality",
            method=threshold_method.value,
        )
        records.append(threshold_metrics)
    runtime_profiler.log(
        "miq_total",
        time.perf_counter() - total_started_at,
        function="measure_image_quality",
    )
    return (
        image,
        ConcatenatedColumnarRows(
            tuple(
                DataclassMeasurementColumnarRows((record,), row_type=type(record))
                for record in records
            )
        ),
    )


def _prepare_measure_image_quality() -> None:
    sample = (
        (np.arange(64 * 64, dtype=np.uint16) % 256).astype(np.float32).reshape((64, 64))
    )
    measure_image_quality.__wrapped__(sample)


measure_image_quality.__openhcs_prepare__ = _prepare_measure_image_quality

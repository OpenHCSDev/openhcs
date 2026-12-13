from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Annotated, ClassVar

import numpy as np
from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
    MeasurementProjectedColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.memory import numpy as numpy_decorator
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.pipeline.function_contracts import special_inputs

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    BlankObjectGateIgnoredSettingsModule,
    ImageMeasurementInputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedMeasurementFeatureModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    MeanStdIntensityFieldsMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import ModuleOwnedResultMeasurementRows
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    is_blank_symbol_name,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)


def _parse_image_intensity_percentiles(value: str) -> tuple[int, ...]:
    """Parse CellProfiler's comma-delimited percentile setting."""

    return tuple(
        int(percentile.strip()) for percentile in value.split(",") if percentile.strip()
    )


class MeasureImageIntensityModule(
    BlankObjectGateIgnoredSettingsModule,
    PerObjectMeasurementExecutionModule,
    FieldDerivedMeasurementFeatureModule,
    SourceQualifiedMeasurementFeatureModule,
    ImageMeasurementInputModule,
    ObjectArtifactInputModule,
):
    module_name = "MeasureImageIntensity"
    function_name = "measure_image_intensity"
    function_variants = ("measure_image_intensity_objects",)
    measurement_category_prefixes = (("intensity",),)
    measurement_feature_family = "Intensity"
    object_gate_setting = SettingNameFamily(
        "Select the input objects",
        aliases=("Select input objects", "Select input object sets", "Objects"),
    )
    object_measurement_setting = object_gate_setting
    object_gate_binding = SettingToKeywordBinding.input(
        object_gate_setting, ObjectLabelsArtifactType, runtime_parameter_name="labels"
    )
    calculate_percentiles_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate custom percentiles"
    )
    percentiles_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Specify percentiles to measure"
    )
    setting_bindings = (
        object_gate_binding,
        SettingToKeywordBinding(
            calculate_percentiles_setting,
            "calculate_percentiles",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            percentiles_setting,
            "percentiles",
            _parse_image_intensity_percentiles,
        ),
    )
    ignored_settings = ("Measure the intensity only from areas enclosed by objects?",)

    @dataclass(frozen=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project image-intensity records into exact CellProfiler features."""

        measurement_name: str

        @classmethod
        def for_request(cls, module_type, request):
            source_image_name = request.source.source_image_name
            if source_image_name is None:
                raise ValueError(
                    "MeasureImageIntensity requires exact source-image ownership."
                )
            object_inputs = ArtifactSpecCollection(
                request.callable_contract.artifact_inputs.specs
            ).of_artifact_type(ObjectLabelsArtifactType)
            if len(object_inputs) > 1:
                raise ValueError(
                    "MeasureImageIntensity accepts at most one object-label input "
                    f"per invocation, got {[spec.name for spec in object_inputs]!r}."
                )
            measurement_name = (
                source_image_name
                if not object_inputs
                else f"{source_image_name}_{object_inputs[0].name}"
            )
            return cls(
                request.output_value,
                module_type=module_type,
                measurement_name=measurement_name,
            )

        def rows(self) -> MeasurementProjectedColumnarRows:
            source_rows = self.results
            slice_field = self.source_field(MeasurementRowAxisField.SLICE_INDEX)
            percentile_field = self.source_field("percentile_values")
            feature_fields = tuple(
                field_spec
                for field_spec in source_rows.fields
                if field_spec.name not in (slice_field.name, percentile_field.name)
            )
            slice_indices: list[object] = []
            feature_names: list[str] = []
            values: list[object] = []
            for source_record in source_rows.iter_row_mappings():
                slice_index = source_record[slice_field.name]
                for field_spec in feature_fields:
                    slice_indices.append(slice_index)
                    feature_names.append(
                        self.module_type.measurement_feature_name(
                            field_spec.name,
                            self.measurement_name,
                        )
                    )
                    values.append(source_record[field_spec.name])
                percentile_values = source_record[percentile_field.name]
                if not isinstance(percentile_values, Mapping):
                    raise TypeError(
                        "MeasureImageIntensity percentile_values must be a mapping, "
                        f"got {type(percentile_values).__name__}."
                    )
                for percentile, value in percentile_values.items():
                    slice_indices.append(slice_index)
                    feature_names.append(
                        self.module_type.measurement_feature_name(
                            "percentile",
                            percentile,
                            self.measurement_name,
                        )
                    )
                    values.append(value)
            value_field_name = ImageIntensityMeasurement.measurement_value_field.value
            return MeasurementProjectedColumnarRows(
                MappingProxyType(
                    {
                        slice_field.name: tuple(slice_indices),
                        MeasurementRowAxisField.FEATURE_NAME.value: tuple(
                            feature_names
                        ),
                        value_field_name: tuple(values),
                    }
                ),
                fields=(
                    slice_field,
                    FieldSpec(MeasurementRowAxisField.FEATURE_NAME.value, str),
                    FieldSpec(value_field_name),
                ),
            )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Declare masked-image topology only when an object set is selected."""


        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        value = cls.setting_value(module, cls.object_gate_setting, include_blank=True)
        active = (
            value is not None
            and bool(value.strip())
            and not is_blank_symbol_name(value)
        )
        return tuple(
            binding
            for binding in bindings
            if active or binding is not cls.object_gate_binding
        )


@dataclass(frozen=True)
class ImageIntensityPercentileSpec:
    """Percentile calculation policy for image-intensity rows."""

    enabled: bool = False
    percentiles: tuple[int, ...] = (10, 90)

    @classmethod
    def from_options(
        cls,
        *,
        calculate_percentiles: bool = False,
        percentiles: tuple[int, ...] = (10, 90),
    ) -> ImageIntensityPercentileSpec:
        return cls(enabled=calculate_percentiles, percentiles=percentiles)

    def __post_init__(self) -> None:
        if any(
            isinstance(percentile, bool)
            or not isinstance(percentile, int)
            or not 0 <= percentile <= 100
            for percentile in self.percentiles
        ):
            raise ValueError(
                "Image intensity percentiles must be integers from 0 to 100."
            )

    @property
    def values(self) -> tuple[int, ...]:
        return tuple(sorted(set(self.percentiles)))

    def measurements_for(self, pixels: np.ndarray) -> dict[int, float]:
        if not self.enabled:
            return {}
        parsed_percentiles = self.values
        if pixels.size == 0:
            return {percentile: 0.0 for percentile in parsed_percentiles}
        if not parsed_percentiles:
            return {}
        percentile_results = np.percentile(pixels, parsed_percentiles)
        return {
            percentile: float(value)
            for percentile, value in zip(parsed_percentiles, percentile_results)
        }


@dataclass(frozen=True)
class ImageIntensityMeasurement(
    MeanStdIntensityFieldsMixin,
    MeasurementFeatureRecord,
):
    """CellProfiler-compatible intensity measurements for one image region."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    total_intensity: float
    median_intensity: float
    mad_intensity: float
    min_intensity: float
    max_intensity: float
    total_area: int
    percent_maximal: float
    lower_quartile_intensity: float
    upper_quartile_intensity: float
    percentile_values: dict[int, float]

    @classmethod
    def from_pixels(
        cls, pixels: np.ndarray, *, percentile_spec: ImageIntensityPercentileSpec
    ) -> ImageIntensityMeasurement:
        """Build the authoritative image-intensity measurement row."""
        pixels = pixels[np.isfinite(pixels)]
        pixel_count = pixels.size
        percentile_dict = percentile_spec.measurements_for(pixels)
        if pixel_count == 0:
            pixel_sum = 0.0
            pixel_mean = 0.0
            pixel_std = 0.0
            pixel_mad = 0.0
            pixel_median = 0.0
            pixel_min = 0.0
            pixel_max = 0.0
            pixel_pct_max = 0.0
            pixel_lower_qrt = 0.0
            pixel_upper_qrt = 0.0
        else:
            pixel_sum = float(np.sum(pixels))
            pixel_mean = pixel_sum / float(pixel_count)
            pixel_std = float(np.std(pixels))
            pixel_median = float(np.median(pixels))
            pixel_mad = float(np.median(np.abs(pixels - pixel_median)))
            pixel_min = float(np.min(pixels))
            pixel_max = float(np.max(pixels))
            pixel_pct_max = (
                100.0 * float(np.sum(pixels == pixel_max)) / float(pixel_count)
            )
            quartiles = np.percentile(pixels, [25, 75])
            pixel_lower_qrt = float(quartiles[0])
            pixel_upper_qrt = float(quartiles[1])
        return cls(
            slice_index=0,
            total_intensity=pixel_sum,
            mean_intensity=pixel_mean,
            median_intensity=pixel_median,
            std_intensity=pixel_std,
            mad_intensity=pixel_mad,
            min_intensity=pixel_min,
            max_intensity=pixel_max,
            total_area=int(pixel_count),
            percent_maximal=pixel_pct_max,
            lower_quartile_intensity=pixel_lower_qrt,
            upper_quartile_intensity=pixel_upper_qrt,
            percentile_values=percentile_dict,
        )


@numpy_decorator(contract=Pure2DContract)
def measure_image_intensity(
    image: np.ndarray,
    calculate_percentiles: bool = False,
    percentiles: tuple[int, ...] = (10, 90),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Measure intensity across the declared image."""
    image_array = np.asarray(image)
    measurements = ImageIntensityMeasurement.from_pixels(
        image_array.flatten(),
        percentile_spec=ImageIntensityPercentileSpec.from_options(
            calculate_percentiles=calculate_percentiles,
            percentiles=percentiles,
        ),
    )
    return (
        image_array,
        DataclassMeasurementColumnarRows(
            (measurements,),
            row_type=ImageIntensityMeasurement,
        ),
    )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def measure_image_intensity_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    calculate_percentiles: bool = False,
    percentiles: tuple[int, ...] = (10, 90),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Measure image intensity within one declared object set.

    Args:
        labels: Object-label plane whose positive pixels select the image pixels
            included in the aggregate intensity measurement.
    """
    image_array = np.asarray(image)
    label_array = object_label_dense_array(labels, dtype=np.int32)
    if image_array.ndim != 2 or label_array.ndim != 2:
        raise ValueError(
            "MeasureImageIntensity object labels must already be projected "
            f"to one 2-D image plane; got image {image_array.shape!r} and "
            f"labels {label_array.shape!r}."
        )
    if image_array.shape != label_array.shape:
        raise ValueError(
            "MeasureImageIntensity image and projected object labels must "
            f"share a shape; got image {image_array.shape!r} and labels "
            f"{label_array.shape!r}."
        )
    measurements = ImageIntensityMeasurement.from_pixels(
        image_array[label_array > 0].flatten(),
        percentile_spec=ImageIntensityPercentileSpec.from_options(
            calculate_percentiles=calculate_percentiles,
            percentiles=percentiles,
        ),
    )
    return (
        image_array,
        DataclassMeasurementColumnarRows(
            (measurements,),
            row_type=ImageIntensityMeasurement,
        ),
    )

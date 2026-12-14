"""Executable CellProfiler-compatible SaveImages declaration."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from pathlib import PurePosixPath
from typing import Annotated
from urllib.parse import quote

from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.callable.processing_contracts import Pure3DContract
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementRowValueField
from arraypipe.memory import numpy
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    runtime_context_parameter,
    special_inputs,
)
from python_introspect import set_signature_analysis_target

from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.io_and_display.save_images_contracts import (
    SaveImagesContractMixin,
)
from openhcs.processing.backends.cellprofiler.io_and_display.save_images_settings import (
    SaveImagesBitDepth,
    SaveImagesFileFormat,
    SaveImagesFilenameMethod,
    SaveImagesImageKind,
    SaveImagesSeriesAxis,
    SaveImagesWhen,
    _optional_text,
    _parse_output_location_setting,
    _relative_template,
)
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    AnnotatedFeatureSliceRowFieldsMixin,
)


class SaveImagesRecordedMeasurementFeature(str, Enum):
    """CellProfiler image features emitted when file recording is enabled."""

    FILE_NAME = "FileName"
    PATH_NAME = "PathName"
    URL = "URL"

    def feature_name(self, image_name: str) -> str:
        normalized = image_name.strip()
        if not normalized:
            raise ValueError("SaveImages recorded image name cannot be empty.")
        return f"{self.value}_{normalized}"


@dataclass(frozen=True, slots=True)
class SaveImagesRecordedMeasurementRow(AnnotatedFeatureSliceRowFieldsMixin):
    """One image-scoped filename, pathname, or URL measurement row."""

    result_value: Annotated[str, MeasurementRowValueField.RESULT_VALUE]


class SaveImagesModule(SaveImagesContractMixin):
    """Axis-scoped image conversion and generic file materialization."""

    module_name = "SaveImages"
    function_name = "save_images"
    function_variants = ("save_images_with_measurements",)

    filename_source_image_binding = SettingToKeywordBinding.input(
        SaveImagesContractMixin.filename_source_image_setting,
        ImageArtifactType,
        parse=_optional_text,
    )
    selected_image_binding = SettingToKeywordBinding.input(
        SaveImagesContractMixin.source_image_setting,
        ImageArtifactType,
        runtime_parameter_name="image_to_save",
    )
    materialized_image_binding = SettingToKeywordBinding.output(
        SaveImagesContractMixin.materialized_image_setting,
        ImageArtifactType,
        "materialized_image_artifact_name",
    )
    setting_bindings = (
        filename_source_image_binding,
        selected_image_binding,
        materialized_image_binding,
        SettingToKeywordBinding(
            SaveImagesContractMixin.image_kind_setting,
            "image_kind",
            cellprofiler_enum_setting_parser(SaveImagesImageKind),
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.filename_method_setting,
            "filename_method",
            cellprofiler_enum_setting_parser(SaveImagesFilenameMethod),
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.single_file_name_setting,
            "single_file_name",
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.number_of_digits_setting,
            "number_of_digits",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.append_suffix_setting,
            "append_suffix",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.filename_suffix_setting,
            "filename_suffix",
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.file_format_setting,
            "file_format",
            cellprofiler_enum_setting_parser(SaveImagesFileFormat),
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.output_location_setting,
            "output_location",
            _parse_output_location_setting,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.bit_depth_setting,
            "bit_depth",
            cellprofiler_enum_setting_parser(SaveImagesBitDepth),
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.overwrite_setting,
            "overwrite",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.when_to_save_setting,
            "when_to_save",
            cellprofiler_enum_setting_parser(SaveImagesWhen),
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.record_file_setting,
            "record_file_and_path",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.create_subfolders_setting,
            "create_subfolders",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.base_image_folder_setting,
            "base_image_folder",
            _optional_text,
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.series_axis_setting,
            "series_axis",
            cellprofiler_enum_setting_parser(SaveImagesSeriesAxis),
        ),
        SettingToKeywordBinding(
            SaveImagesContractMixin.lossless_compression_setting,
            "lossless_compression",
            parse_cellprofiler_bool,
        ),
    )


def _converted_saved_image(
    image_to_save: RuntimeArrayData,
    *,
    image_kind: SaveImagesImageKind,
    bit_depth: SaveImagesBitDepth,
) -> RuntimeArrayData:
    if image_kind is not SaveImagesImageKind.IMAGE:
        raise ValueError("save_images supports image payloads only.")
    return bit_depth.convert(image_to_save)


def _recorded_save_images_rows(
    filename_source: RuntimeArrayData,
    *,
    slice_index: int,
    saved_image_name: str,
    filename_method: SaveImagesFilenameMethod,
    single_file_name: str,
    number_of_digits: int,
    append_suffix: bool,
    filename_suffix: str,
    file_format: SaveImagesFileFormat,
    output_location: str = "",
    context: ExecutingContext | None = None,
) -> DataclassMeasurementColumnarRows:
    suffix = filename_suffix if append_suffix else ""
    source_path = filename_source.metadata.source_path
    source_stem = (
        PurePosixPath(str(source_path).replace("\\", "/")).stem
        if source_path is not None
        else saved_image_name
    )
    filename = filename_method.recorded_filename(
        source_stem=source_stem,
        single_file_name=single_file_name,
        number_of_digits=number_of_digits,
        suffix=suffix,
        file_format=file_format,
    )
    base_relative_path = PurePosixPath(_relative_template(output_location, filename))
    relative_path = str(
        base_relative_path
        if context is None
        else SaveImagesModule.relative_path_scope.scoped_path(
            base_relative_path,
            context,
        )
    )
    pathname = PurePosixPath(relative_path).parent.as_posix()
    if pathname == ".":
        pathname = ""
    values = {
        SaveImagesRecordedMeasurementFeature.FILE_NAME: filename,
        SaveImagesRecordedMeasurementFeature.PATH_NAME: pathname,
        SaveImagesRecordedMeasurementFeature.URL: f"file:{quote(relative_path)}",
    }
    rows = tuple(
        SaveImagesRecordedMeasurementRow(
            slice_index=slice_index,
            feature_name=feature.feature_name(saved_image_name),
            result_value=values[feature],
        )
        for feature in SaveImagesRecordedMeasurementFeature
    )
    return DataclassMeasurementColumnarRows(
        rows,
        row_type=SaveImagesRecordedMeasurementRow,
    )


@numpy(contract=Pure3DContract)
@special_inputs("image_to_save")
def save_images(
    image: ImagePayload,
    *,
    image_to_save: RuntimeArrayData,
    image_kind: SaveImagesImageKind = SaveImagesImageKind.IMAGE,
    filename_method: SaveImagesFilenameMethod = (
        SaveImagesFilenameMethod.FROM_IMAGE_FILENAME
    ),
    single_file_name: str = "SavedImage",
    number_of_digits: int = 4,
    append_suffix: bool = False,
    filename_suffix: str = "",
    file_format: SaveImagesFileFormat = SaveImagesFileFormat.TIFF,
    output_location: str | None = None,
    bit_depth: SaveImagesBitDepth = SaveImagesBitDepth.NATIVE,
    overwrite: bool = True,
    when_to_save: SaveImagesWhen = SaveImagesWhen.EVERY_CYCLE,
    create_subfolders: bool = False,
    base_image_folder: str | None = None,
    series_axis: SaveImagesSeriesAxis = SaveImagesSeriesAxis.TIME,
    lossless_compression: bool = True,
) -> tuple[RuntimeArrayData, RuntimeArrayData]:
    """Prepare a selected image or object set for saving without replacing the pipeline image.

    Args:
        image_to_save: Image or object labels written by the configured save step.
    """

    del (
        filename_method,
        single_file_name,
        number_of_digits,
        append_suffix,
        filename_suffix,
        file_format,
        output_location,
        overwrite,
        when_to_save,
        create_subfolders,
        base_image_folder,
        series_axis,
        lossless_compression,
    )
    return image, _converted_saved_image(
        image_to_save,
        image_kind=image_kind,
        bit_depth=bit_depth,
    )


@numpy(contract=Pure3DContract)
@special_inputs("image_to_save")
@runtime_bound_parameters(SliceIndexRuntimeParameter)
@runtime_context_parameter("context")
def save_images_with_measurements(
    image: ImagePayload,
    *,
    image_to_save: RuntimeArrayData,
    saved_image_name: str,
    image_kind: SaveImagesImageKind = SaveImagesImageKind.IMAGE,
    filename_method: SaveImagesFilenameMethod = (
        SaveImagesFilenameMethod.FROM_IMAGE_FILENAME
    ),
    single_file_name: str = "SavedImage",
    number_of_digits: int = 4,
    append_suffix: bool = False,
    filename_suffix: str = "",
    file_format: SaveImagesFileFormat = SaveImagesFileFormat.TIFF,
    output_location: str | None = None,
    bit_depth: SaveImagesBitDepth = SaveImagesBitDepth.NATIVE,
    overwrite: bool = True,
    when_to_save: SaveImagesWhen = SaveImagesWhen.EVERY_CYCLE,
    create_subfolders: bool = False,
    base_image_folder: str | None = None,
    series_axis: SaveImagesSeriesAxis = SaveImagesSeriesAxis.TIME,
    lossless_compression: bool = True,
    slice_index: int = 0,
    context: ExecutingContext | None = None,
) -> tuple[RuntimeArrayData, RuntimeArrayData, DataclassMeasurementColumnarRows]:
    """Prepare an image for saving and record its output-file measurements.

    Args:
        saved_image_name: Image name recorded in the saved-file measurement rows.
    """

    del (
        overwrite,
        when_to_save,
        create_subfolders,
        base_image_folder,
        series_axis,
        lossless_compression,
    )
    converted = _converted_saved_image(
        image_to_save,
        image_kind=image_kind,
        bit_depth=bit_depth,
    )
    rows = _recorded_save_images_rows(
        image,
        slice_index=slice_index,
        saved_image_name=saved_image_name,
        filename_method=filename_method,
        single_file_name=single_file_name,
        number_of_digits=number_of_digits,
        append_suffix=append_suffix,
        filename_suffix=filename_suffix,
        file_format=file_format,
        output_location=output_location or "",
        context=context,
    )
    return image, converted, rows


set_signature_analysis_target(save_images_with_measurements, save_images)

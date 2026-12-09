from __future__ import annotations

from enum import Enum
from pathlib import PurePosixPath
from typing import TypeVar

import numpy as np

from openhcs.core.materialization.options import (
    NameByArtifactName,
    NameBySourceIdentity,
)
from openhcs.core.payload.image_uint8_conversion import ImagePayloadUint8Strategy
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)


class SaveImagesImageKind(CellProfilerLiteralEnumMixin, str, Enum):
    """Image payload kind supported by the OpenHCS SaveImages callable."""

    IMAGE = "image"


class SaveImagesFilenameMethod(CellProfilerLiteralEnumMixin, str, Enum):
    """CellProfiler filename construction modes supported by SaveImages."""

    FROM_IMAGE_FILENAME = "from_image_filename"
    SEQUENTIAL_NUMBERS = "sequential_numbers"
    SINGLE_NAME = "single_name"

    @property
    def uses_source_filename(self) -> bool:
        return self is SaveImagesFilenameMethod.FROM_IMAGE_FILENAME

    @property
    def filename_identity(self) -> type[NameBySourceIdentity] | type[NameByArtifactName]:
        return NameBySourceIdentity if self.uses_source_filename else NameByArtifactName

    def recorded_filename(
        self,
        *,
        source_stem: str,
        single_file_name: str,
        number_of_digits: int,
        suffix: str,
        file_format: SaveImagesFileFormat,
    ) -> str:
        if self is SaveImagesFilenameMethod.FROM_IMAGE_FILENAME:
            return f"{source_stem}{suffix}{file_format.value}"
        if self is SaveImagesFilenameMethod.SEQUENTIAL_NUMBERS:
            return f"{single_file_name}{1:0{number_of_digits}d}{suffix}{file_format.value}"
        return f"{single_file_name}{suffix}{file_format.value}"

    def relative_path_template(
        self,
        *,
        directory: str = "",
        single_name: str,
        sequential_prefix: str,
        sequential_digits: int,
        suffix: str,
        file_format: SaveImagesFileFormat,
    ) -> str | None:
        """Return the generic relative template for this naming mode."""

        if self is SaveImagesFilenameMethod.FROM_IMAGE_FILENAME:
            return None
        if self is SaveImagesFilenameMethod.SINGLE_NAME:
            filename = f"{single_name}{suffix}{file_format.value}"
        else:
            filename = (
                f"{sequential_prefix}{{index:0{sequential_digits}d}}"
                f"{suffix}{file_format.value}"
            )
        return _relative_template(directory, filename)


class SaveImagesFileFormat(CellProfilerLiteralEnumMixin, str, Enum):
    """SaveImages file suffixes delegated to generic serialization formats."""

    PNG = ".png"
    TIFF = ".tiff"
    NPY = ".npy"
    JPEG = ".jpeg"
    HDF5 = ".h5"


class SaveImagesBitDepth(CellProfilerLiteralEnumMixin, str, Enum):
    """Pixel conversion performed on the materialized SaveImages copy."""

    NATIVE = "native"
    UINT8 = "uint8"
    UINT16 = "uint16"
    FLOAT32 = "float32"

    def convert(self, payload: RuntimeArrayData) -> RuntimeArrayData:
        """Return a converted payload while retaining image provenance."""

        payload = ImagePayload.of(payload)
        data = np.asarray(payload.data)
        if self is SaveImagesBitDepth.NATIVE:
            converted = data
        elif self is SaveImagesBitDepth.UINT8:
            converted = ImagePayloadUint8Strategy.for_dtype(data.dtype).prepare(data)
        elif self is SaveImagesBitDepth.UINT16:
            converted = _image_payload_as_uint16(data)
        else:
            converted = data.astype(np.float32, copy=False)
        return payload.with_pixels(converted)


class SaveImagesWhen(CellProfilerLiteralEnumMixin, str, Enum):
    """Cycle selection declared by a SaveImages module."""

    EVERY_CYCLE = "every_cycle"
    FIRST_CYCLE = "first_cycle"
    LAST_CYCLE = "last_cycle"


class SaveImagesSeriesAxis(CellProfilerLiteralEnumMixin, str, Enum):
    """CellProfiler movie dimension that numbers sequential SaveImages files."""

    TIME = "time"
    SLICE = "slice"


class SaveImagesOutputLocation(CellProfilerLiteralEnumMixin, str, Enum):
    """Output-directory roots representable by generic materialization."""

    DEFAULT_OUTPUT_FOLDER = "default_output_folder"
    DEFAULT_OUTPUT_SUBFOLDER = "default_output_subfolder"

    def resolve_relative_directory(
        self,
        directory_literal: str,
        raw_value: str,
    ) -> str | None:
        """Validate and extract the relative directory for this output root."""
        directory = _optional_text(directory_literal)
        if self is SaveImagesOutputLocation.DEFAULT_OUTPUT_FOLDER:
            if directory is not None:
                present_directory = directory
                if present_directory == ".":
                    return None
                raise ValueError(
                    "SaveImages default output-folder settings cannot also "
                    f"declare a relative directory: {raw_value!r}."
                )
            return None
        if directory is not None:
            present_directory = directory
            return present_directory
        raise ValueError(
            "SaveImages default output sub-folder requires a relative path."
        )

    @classmethod
    def relative_directory_from_literal(cls, value: str) -> str | None:
        """Lower one CellProfiler output location to a relative directory."""
        if (normalized := _optional_text(value)) is not None:
            if "|" not in normalized:
                return normalized
            location_literal, directory_literal = normalized.split("|", 1)
            location = coerce_cellprofiler_enum(cls, location_literal)
            return location.resolve_relative_directory(directory_literal, value)
        return None


EnumT = TypeVar("EnumT", bound=Enum)


def _enum_setting(
    module: ModuleBlock,
    setting: str | SettingNameFamily,
    enum_type: type[EnumT],
    default: EnumT,
) -> EnumT:
    value = optional_setting_value(module, setting)
    if value is None:
        return default
    return coerce_cellprofiler_enum(enum_type, value)


def _bool_setting(
    module: ModuleBlock,
    setting: str | SettingNameFamily,
    default: bool,
) -> bool:
    value = optional_setting_value(module, setting)
    return default if value is None else parse_cellprofiler_bool(value)


def _int_setting(
    module: ModuleBlock,
    setting: str | SettingNameFamily,
    default: int,
) -> int:
    value = optional_setting_value(module, setting)
    return default if value is None else parse_cellprofiler_int(value)


def _optional_text(value: str) -> str | None:
    normalized = value.strip()
    return None if normalized.lower() in {"", "none"} else normalized


def _parse_output_location_setting(value: str) -> str | None:
    return SaveImagesOutputLocation.relative_directory_from_literal(value)


def _relative_template(directory: str, filename: str) -> str:
    if not filename:
        raise ValueError("SaveImages filename cannot be empty.")
    return filename if not directory else str(PurePosixPath(directory) / filename)


def _image_payload_as_uint16(payload: object) -> np.ndarray:
    array = np.asarray(payload)
    if array.dtype == np.uint16:
        return array
    if array.dtype == np.bool_:
        return array.astype(np.uint16) * np.uint16(65535)
    if np.issubdtype(array.dtype, np.integer):
        minimum = int(array.min(initial=0))
        maximum = int(array.max(initial=0))
        if minimum >= 0 and maximum <= 1:
            converted = array.astype(np.uint16, copy=False)
            converted *= np.uint16(65535)
            return converted
        if minimum >= 0 and maximum <= np.iinfo(np.uint16).max:
            return array.astype(np.uint16, copy=False)
        return np.clip(array, 0, np.iinfo(np.uint16).max).astype(np.uint16)
    values = array.astype(np.float64, copy=False)
    finite = values[np.isfinite(values)]
    if finite.size == 0 or (float(finite.min()) >= 0.0 and float(finite.max()) <= 1.0):
        values = values * 65535.0
    sanitized = np.nan_to_num(values, nan=0.0, posinf=65535.0, neginf=0.0)
    return np.rint(np.clip(sanitized, 0.0, 65535.0)).astype(np.uint16)

"""Typed writer options.

Greenfield design:
- the abstraction boundary is the *output format* (CSV/JSON/ROI_ZIP/TIFF/etc)
- options types are used for dispatch (metaprogramming-friendly)
"""
from __future__ import annotations


import csv
import io
import re
import string
from dataclasses import dataclass, field
from abc import ABC
from pathlib import Path
from typing import Any, Callable, ClassVar, Dict, List, Optional

_NAMED_PATH_BACKREFERENCE = re.compile(r"\\g<(?P<name>[^>]+)>")
_PATH_TEMPLATE_FORMATTER = string.Formatter()

from metaclass_registry import AutoRegisterMeta

from openhcs.core.measurements.runtime_measurements import RuntimeMeasurementFeature
from openhcs.core.materialization.path_scopes import SharedMaterializationRelativePathScope
from openhcs.core.materialization.path_scopes import MaterializationRelativePathScope


class MaterializedFilenameIdentity(ABC, metaclass=AutoRegisterMeta):
    """What a materialized artifact's filename is built from; ``name`` is its spelling."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[MaterializedFilenameIdentity]]] = {}

    name: ClassVar[str | None] = None

    @classmethod
    def handle_image_file_emits_variable_component_planes(cls, options: ImageFileOptions) -> bool:
        """Dispatch behavior for image_file_emits_variable_component_planes."""
        return options.has_variable_component_plane_template()

    @classmethod
    def handle_image_file_uses_filename_source_identity(cls) -> bool:
        """Dispatch behavior for image_file_uses_filename_source_identity."""
        return False

    @classmethod
    def handle_source_identity_base_path(cls, suffix, owner) -> Path | None:
        """Dispatch behavior for source_identity_base_path."""
        return None

    @classmethod
    def handle_uses_source_identity_filename(cls) -> bool:
        """Dispatch behavior for uses_source_identity_filename."""
        return False

    @classmethod
    def handle_write_image_file(cls, options: ImageFileOptions, paths):
        """Dispatch behavior for write_image_file."""
        return paths.source_identity_base_path(options) is not None


class NameBySourceIdentity(MaterializedFilenameIdentity):
    """The source image the artifact was computed from."""

    name = "source_identity"

    @classmethod
    def handle_image_file_emits_variable_component_planes(cls, options: ImageFileOptions) -> bool:
        return True

    @classmethod
    def handle_image_file_uses_filename_source_identity(cls) -> bool:
        return True

    @classmethod
    def handle_source_identity_base_path(cls, suffix, owner) -> Path | None:
        if suffix and owner.base_path.name.endswith(suffix):
            return owner.base_path
        return super().handle_source_identity_base_path(suffix, owner)

    @classmethod
    def handle_uses_source_identity_filename(cls) -> bool:
        return True


class NameByArtifactName(MaterializedFilenameIdentity):
    """The artifact's declared name."""

    name = "artifact_name"

    @classmethod
    def handle_write_image_file(cls, options: ImageFileOptions, paths):
        return True


@dataclass(frozen=True)
class FileOutputOptions:
    """Common filename + strip behavior."""

    filename_suffix: str = ""
    strip_roi_suffix: bool = False
    strip_pkl: bool = True
    filename_identity: type[MaterializedFilenameIdentity] = NameBySourceIdentity

    @property
    def primary_output_suffix(self) -> str:
        """Suffix for this writer's primary materialized output."""
        return self.filename_suffix

    def handle_tabular_field_names_from_options(self):
        """Dispatch behavior for tabular_field_names_from_options."""
        return False


@dataclass(frozen=True)
class SourceOptions:
    """Select a sub-value from the input before writing.

    The selector is a dot-path. For dicts, keys are used. For objects, attributes.
    Example: source="branch_data".
    """

    source: Optional[str] = None


@dataclass(frozen=True)
class TabularExtractionOptions:
    """Generic extraction options for tabular writers."""

    fields: Optional[List[str]] = None
    row_field: Optional[str] = None
    row_columns: Dict[str, str] = field(default_factory=dict)
    row_unpacker: Optional[Callable[[Any], List[Dict[str, Any]]]] = None

    def present_mask_if_included(
        self,
        values: Any,
        *,
        selected: bool,
        present_mask_fn: Any,
        any_fn: Any,
    ) -> Any:
        """Return the column's presence mask if included, else ``None``."""
        if not selected and self.fields is not None:
            return None
        mask = present_mask_fn(values)
        if not selected and bool(any_fn(mask)):
            return None
        return mask

    def has_fields(self) -> bool:
        """Whether at least one column is declared."""
        return bool(self.fields)

    def direct_rows_if_unextracted(self, data: Any) -> Any:
        """Return sequence rows directly when no row unpacker/field extraction applies."""
        if self.row_unpacker is not None or self.row_field is not None:
            return None
        if not isinstance(data, (list, tuple)):
            return None
        return data

    def requests_extraction(self) -> bool:
        """Whether any extraction option is set."""
        return any((self.fields, self.row_field, self.row_unpacker, self.row_columns))

    def handle_tabular_field_names_from_options(self):
        return self.fields


@dataclass(frozen=True)
class TabularFileOutputOptions(
    FileOutputOptions,
    SourceOptions,
    TabularExtractionOptions,
):
    """File output options backed by tabular field extraction."""

    def handle_tabular_field_names_from_options(self):
        return super(FileOutputOptions, self).handle_tabular_field_names_from_options()


@dataclass(frozen=True)
class CsvOptions(TabularFileOutputOptions):
    """CSV writer options."""

    filename_suffix: str = "_details.csv"

    def csv_schema(
        self,
        rows: ColumnarRows,
    ) -> tuple[tuple[str, ...], tuple[tuple[str, ...], ...]]:
        """Declare physical columns and their contextual CSV headers."""
        columns = tuple(field.name for field in rows.fields)
        return columns, (columns,)

    def resolved_fieldnames(
        self,
        rows: Any,
    ) -> tuple[str, ...]:
        """Return declared CSV fields or derive field order from ``rows``."""
        if self.fields is not None:
            return tuple(self.fields)
        fieldnames: list[str] = []
        seen: set[str] = set()
        for row in rows:
            for fieldname in row:
                if fieldname in seen:
                    continue
                seen.add(fieldname)
                fieldnames.append(fieldname)
        return tuple(fieldnames)

    def header_rows(self, rows: ColumnarRows) -> tuple[tuple[str, ...], ...]:
        return self.csv_schema(rows)[1]

    def read_csv(self, text: str):
        """Read formatting-ready lexemes with this writer's dialect."""
        return csv.reader(io.StringIO(text, newline=""))

    def render_parts(
        self,
        data: ColumnarRows,
        *,
        schema: tuple[tuple[str, ...], tuple[tuple[str, ...], ...]] | None = None,
    ) -> tuple[str, str] | None:
        """Optional dialect-owned CSV renderer returning ``(header, full_text)``."""
        del data, schema
        return None

    def render(self, data: object) -> str | None:
        """Optional dialect-owned CSV renderer returning complete CSV text."""
        del data
        return None


@dataclass(frozen=True)
class JsonOptions(TabularFileOutputOptions):
    """JSON writer options."""

    filename_suffix: str = ".json"
    indent: int = 2
    wrap_list: bool = False


@dataclass(frozen=True)
class ROIOptions(FileOutputOptions, SourceOptions):
    """ROI ZIP writer options."""

    min_area: int = 10
    extract_contours: bool = True
    roi_suffix: str = "_rois.roi.zip"
    summary_suffix: str = "_segmentation_summary.txt"

    @property
    def primary_output_suffix(self) -> str:
        return self.roi_suffix


@dataclass(frozen=True, kw_only=True)
class PointROIOptions(FileOutputOptions, SourceOptions):
    """Persist typed 3D object-location measurements as point ROIs."""

    z_feature: RuntimeMeasurementFeature
    y_feature: RuntimeMeasurementFeature
    x_feature: RuntimeMeasurementFeature
    filename_suffix: str = "_points.roi.zip"

    def __post_init__(self) -> None:
        features = (self.z_feature, self.y_feature, self.x_feature)
        if not all(
            True for feature in features
        ):
            raise TypeError(
                "PointROIOptions coordinates require runtime measurement features."
            )
        if len({feature.measurement_row_field_name for feature in features}) != 3:
            raise ValueError("PointROIOptions coordinates require distinct row fields.")


@dataclass(frozen=True)
class SWCOptions(FileOutputOptions, SourceOptions):
    """SWC writer options for a rooted neuronal morphology forest."""

    filename_suffix: str = ".swc"
    root_type: int = 1
    process_type: int = 2

    def __post_init__(self) -> None:
        if self.root_type < 0 or self.process_type < 0:
            raise ValueError("SWC node type codes must be nonnegative integers.")


@dataclass(frozen=True)
class SpatialGraphROIOptions(FileOutputOptions, SourceOptions):
    """Polyline ROI ZIP writer options for spatial graph edges."""

    graph_suffix: str = ".graph.roi.zip"

    @property
    def primary_output_suffix(self) -> str:
        return self.graph_suffix


@dataclass(frozen=True)
class TiffStackOptions(FileOutputOptions, SourceOptions):
    """TIFF stack writer options (per-slice TIFF + summary)."""

    normalize_uint8: bool = False
    slice_pattern: str = "_slice_{index:03d}.tif"
    summary_suffix: str = "_summary.txt"
    empty_summary: str = "No images generated (empty data)\n"

    @property
    def primary_output_suffix(self) -> str:
        return Path(self.slice_pattern.format(index=0)).suffix


@dataclass(frozen=True)
class TextOptions(FileOutputOptions, SourceOptions):
    """Text writer options."""

    filename_suffix: str = ".txt"


@dataclass(frozen=True)
class ImageFileOptions(FileOutputOptions, SourceOptions):
    """One image file written through the registered image format family."""

    relative_path_template: str | None = None
    relative_path_scope: MaterializationRelativePathScope = field(
        default_factory=SharedMaterializationRelativePathScope
    )

    def configured_relative_path_template(self) -> str | None:
        """Return any explicit relative path template declared on these options."""
        return self.relative_path_template

    def has_variable_component_plane_template(self) -> bool:
        """Return whether an explicit relative path template fans out per plane."""
        template = self.relative_path_template
        if template is None:
            return False
        if _NAMED_PATH_BACKREFERENCE.search(template) is not None:
            return True
        return any(
            field_name == "index"
            for _literal, field_name, _format_spec, _conversion in _PATH_TEMPLATE_FORMATTER.parse(
                template
            )
            if field_name is not None
        )



@dataclass(frozen=True)
class FileBundleOptions(FileOutputOptions):
    """A validated mapping of relative output paths to bytes, text or typed outputs."""

    filename_identity: type[MaterializedFilenameIdentity] = NameByArtifactName

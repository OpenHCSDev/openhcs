from __future__ import annotations

import ast
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from enum import Enum
from pathlib import Path

from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.source.imported_metadata_table import (
    ImportedMetadataJoin,
    ImportedMetadataTable,
)
from openhcs.core.source.source_matchers import (
    FromFileName,
    FromFolderName,
    PathIsImage,
    SourceFileName,
)
from openhcs.core.source.source_metadata_filters import (
    MetadataExtractionRule,
    MetadataSource,
    SourceFilterClause,
)
from openhcs.interop.cellprofiler.cellprofiler_literals import decode_cellprofiler_setting_literal
from openhcs.interop.cellprofiler.module_artifact_declarations import SourceSetupCellProfilerModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    block_setting_value_by_prefix,
    repeating_setting_blocks,
)
from openhcs.interop.cellprofiler.settings_binder import parse_cellprofiler_bool
from openhcs.interop.cellprofiler.source_metadata import CellProfilerSourceMetadataField
from openhcs.processing.backends.cellprofiler.shared.source_filter_parsing import _source_filter_clauses


def _images_filters(module: ModuleBlock) -> tuple[SourceFilterClause, ...]:
    filters = list(
        _source_filter_clauses(module.get_setting("Select the rule criteria", ""))
    )
    filtering_mode = module.get_setting("Filter images?", "").strip().casefold()
    if "images" in filtering_mode and not any(
        clause.match_type.handle_images_filters() for clause in filters
    ):
        filters.insert(
            0,
            SourceFilterClause(subject=SourceFileName, match_type=PathIsImage),
        )
    return tuple(dict.fromkeys(filters))


class ImagesModule(SourceSetupCellProfilerModule):
    module_name = "Images"

    @classmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        del cls
        return replace(
            config,
            source_filters=(
                *config.source_filter_declarations,
                *_images_filters(module),
            ),
        )


_LOAD_IMAGES_FILE_PATTERN = SettingNameFamily(
    "Type the regular expression that finds metadata in the file name"
)


_LOAD_IMAGES_FOLDER_PATTERN = SettingNameFamily(
    "Type the regular expression that finds metadata in the subfolder path"
)


class CellProfilerPathMetadataSource(Enum):
    """CellProfiler path-metadata extraction source and its declared setting keys."""

    def __new__(
        cls,
        literal: str,
        source: type[MetadataSource],
        load_images_pattern_prefix: str,
        metadata_setting_name: str,
        legacy_regex_index: int,
    ):
        member = object.__new__(cls)
        member._value_ = literal
        member.source = source
        member.load_images_pattern_prefix = load_images_pattern_prefix
        member.metadata_setting_name = metadata_setting_name
        member.legacy_regex_index = legacy_regex_index
        return member

    FILE_NAME = (
        "File name",
        FromFileName,
        _LOAD_IMAGES_FILE_PATTERN,
        "Regular expression to extract from file name",
        0,
    )
    FOLDER_NAME = (
        "Folder name",
        FromFolderName,
        _LOAD_IMAGES_FOLDER_PATTERN,
        "Regular expression to extract from folder name",
        1,
    )

    def load_images_pattern(self, block: Sequence[ModuleSetting]) -> str:
        pattern = decode_cellprofiler_setting_literal(
            block_setting_value_by_prefix(block, self.load_images_pattern_prefix)
        )
        if not pattern or pattern.strip().casefold() == "none":
            raise ValueError(
                "LoadImages metadata extraction requires a non-empty "
                f"{self.source.name} regular expression."
            )
        return pattern


@dataclass(frozen=True, slots=True)
class CellProfilerMetadataPatternBlock:
    """Typed access to one CellProfiler path-metadata regex block."""

    block: Sequence[ModuleSetting]
    source: CellProfilerPathMetadataSource

    @property
    def pattern(self) -> str:
        value = block_setting_value(
            self.block, self.source.metadata_setting_name
        ) or _legacy_regex_value(
            self.block, index=self.source.legacy_regex_index
        )
        return decode_cellprofiler_setting_literal(value)

    @property
    def required_pattern(self) -> str:
        if not self.pattern:
            raise ValueError(
                "CellProfiler path metadata extraction requires a non-empty "
                f"{self.source.source.name} regular expression."
            )
        return self.pattern


def _legacy_regex_value(
    block: Sequence[ModuleSetting],
    *,
    index: int,
) -> str:
    values = tuple(
        setting.value for setting in block if setting.name == "Regular expression"
    )
    return values[index] if index < len(values) else ""


def _metadata_extraction_enabled(module: ModuleBlock) -> bool:
    value = decode_cellprofiler_setting_literal(module.get_setting("Extract metadata?"))
    if not value:
        raise ValueError(
            "CellProfiler Metadata requires an 'Extract metadata?' setting."
        )
    return parse_cellprofiler_bool(value)


def _metadata_import_table(block: Sequence[ModuleSetting]) -> ImportedMetadataTable:
    location_value = decode_cellprofiler_setting_literal(
        block_setting_value(block, "Metadata file location")
    ).strip()
    if not location_value:
        location = None
    elif "|" not in location_value:
        location = location_value
    else:
        location_kind, location_path = location_value.split("|", 1)
        if location_kind.strip().casefold() != "default input folder":
            raise ValueError(
                "Metadata imported tables require Default Input Folder, got "
                f"{location_kind!r}."
            )
        location = location_path.strip() or None
    file_name = decode_cellprofiler_setting_literal(
        block_setting_value(block, "Metadata file name")
    ).strip()
    if file_name:
        location = file_name if location is None else str(Path(location) / file_name)

    raw_joins = block_setting_value(block, "Match file and image metadata")
    joins: list[ImportedMetadataJoin] = []
    if raw_joins:
        try:
            records = ast.literal_eval(decode_cellprofiler_setting_literal(raw_joins))
        except (SyntaxError, ValueError) as exc:
            raise ValueError(
                "Invalid Metadata 'Match file and image metadata' value: "
                f"{raw_joins!r}."
            ) from exc
        if not isinstance(records, list):
            raise TypeError("Metadata imported-table joins must parse to a list.")
        for record in records:
            if not isinstance(record, Mapping):
                raise TypeError(
                    "Metadata imported-table join records must be mappings."
                )
            image_field = record.get("Image Metadata")
            imported_field = record.get("CSV Metadata")
            if image_field is not None and imported_field is not None:
                joins.append(
                    ImportedMetadataJoin(
                        image_metadata_field=str(image_field),
                        imported_metadata_field=str(imported_field),
                    )
                )
    return ImportedMetadataTable(location=location, joins=tuple(joins))


class MetadataModule(SourceSetupCellProfilerModule):
    module_name = "Metadata"

    class ExtractionMethod(str, Enum):
        def __new__(
            cls,
            literal: str,
            supported_when_enabled: bool,
        ):
            member = str.__new__(cls, literal)
            member._value_ = literal
            member.supported_when_enabled = supported_when_enabled
            return member

        PATH = ("Extract from file/folder names", True)
        IMPORTED = ("Import from file", True)
        IMAGE_FILE_HEADERS = ("Extract from image file headers", False)

        def is_active(self, *, extraction_enabled: bool) -> bool:
            """Return whether this declared block contributes extraction semantics."""

            if not extraction_enabled:
                return False
            if not self.supported_when_enabled:
                raise ValueError(
                    "Unsupported active CellProfiler Metadata extraction method: "
                    f"{self.value!r}."
                )
            return True

    ExtractionSource = CellProfilerPathMetadataSource

    class ExtractionScope(str, Enum):
        ALL_IMAGES = "All images"
        MATCHING_RULES = "Images matching a rule"

    class DataTypeMode(str, Enum):
        TEXT = "Text"
        CHOOSE = "Choose for each"

        @property
        def chooses_per_field(self) -> bool:
            return self is MetadataModule.DataTypeMode.CHOOSE

        @property
        def treats_all_as_text(self) -> bool:
            return self is MetadataModule.DataTypeMode.TEXT

    class FieldDtype(Enum):
        def __new__(
            cls,
            literal: str,
            python_type: type[object] | None,
        ):
            member = object.__new__(cls)
            member._value_ = literal
            member.python_type = python_type
            return member

        TEXT = ("text", str)
        INTEGER = ("integer", int)
        FLOAT = ("float", float)
        NONE = ("none", None)

        def for_declared_metadata_fields(self, fields: list[FieldSpec], field_name) -> None:
            """Handle declared presence for MetadataModule.metadata_fields."""
            if self.python_type is not None:
                fields.append(FieldSpec(field_name, self.python_type, required=False))

    @classmethod
    def metadata_fields(
        cls,
        module: ModuleBlock,
        *,
        rules: Sequence[MetadataExtractionRule],
        tables: Sequence[ImportedMetadataTable],
    ) -> tuple[FieldSpec, ...]:
        """Return the exact metadata schema declared by this setup module."""

        if not _metadata_extraction_enabled(module):
            return (CellProfilerSourceMetadataField.FILE_LOCATION.field_spec(),)

        mode = cls.DataTypeMode(
            decode_cellprofiler_setting_literal(
                module.get_setting("Metadata data type", "Text")
            ).strip()
        )

        declared_types: Mapping[object, object] = {}
        if mode.chooses_per_field:
            raw_types = decode_cellprofiler_setting_literal(
                module.get_setting("Metadata types", "{}")
            )
            try:
                parsed_types = json.loads(raw_types)
            except json.JSONDecodeError as exc:
                raise ValueError(
                    f"Invalid CellProfiler Metadata types declaration: {raw_types!r}."
                ) from exc
            if not isinstance(parsed_types, Mapping):
                raise TypeError("CellProfiler Metadata types must decode to an object.")
            declared_types = parsed_types

        imported_join_fields = {
            join.imported_metadata_field for table in tables for join in table.joins
        }
        field_names = tuple(
            dict.fromkeys(
                (
                    *(field.field_name for field in CellProfilerSourceMetadataField),
                    *(name for rule in rules for name in rule.capture_fields),
                    *(
                        name
                        for name in declared_types
                        if str(name) not in imported_join_fields
                    ),
                )
            )
        )
        reserved_fields = {
            field.field_name: field for field in CellProfilerSourceMetadataField
        }
        fields: list[FieldSpec] = []
        for field_name in field_names:
            if mode.treats_all_as_text:
                fields.append(FieldSpec(field_name, str, required=False))
                continue
            reserved = reserved_fields.get(field_name)
            if reserved is not None:
                fields.append(reserved.field_spec())
                continue
            declared = cls.FieldDtype(
                str(declared_types.get(field_name, "text")).strip().casefold()
            )
            declared.for_declared_metadata_fields(fields, field_name)
        return tuple(fields)

    @classmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        enabled = _metadata_extraction_enabled(module)
        rules = list(config.metadata_rule_declarations)
        tables = list(config.imported_metadata_tables)
        for block in repeating_setting_blocks(
            module.iter_settings(),
            start_name="Metadata extraction method",
        ):
            method = cls.ExtractionMethod(
                block_setting_value(block, "Metadata extraction method").strip()
            )
            if not method.is_active(extraction_enabled=enabled):
                continue
            if method is cls.ExtractionMethod.IMPORTED:
                tables.append(_metadata_import_table(block))
                continue
            path_source = cls.ExtractionSource(
                block_setting_value(block, "Metadata source").strip()
            )
            pattern_block = CellProfilerMetadataPatternBlock(block, path_source)
            extraction_scope = cls.ExtractionScope(
                decode_cellprofiler_setting_literal(
                    block_setting_value(block, "Extract metadata from")
                ).strip()
            )
            rules.append(
                MetadataExtractionRule(
                    source=path_source.source,
                    pattern=pattern_block.required_pattern,
                    filters=(
                        _source_filter_clauses(
                            block_setting_value(
                                block,
                                "Select the filtering criteria",
                            )
                        )
                        if extraction_scope is cls.ExtractionScope.MATCHING_RULES
                        else ()
                    ),
                )
            )
        metadata_fields = FieldSpec.merge_exact(
            (
                config.metadata_fields,
                cls.metadata_fields(module, rules=rules, tables=tables),
            ),
            context="CellProfiler Metadata source fields",
        )
        return replace(
            config,
            metadata_rules=tuple(rules),
            imported_metadata_tables=tuple(tables),
            metadata_fields=metadata_fields,
        )


class GroupsModule(SourceSetupCellProfilerModule):
    module_name = "Groups"

    @classmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        del cls
        if module.get_setting("Do you want to group your images?", "No") != "Yes":
            return config
        return replace(
            config,
            grouping_metadata_fields=tuple(
                setting.value for setting in module.iter_settings("Metadata category")
            ),
        )

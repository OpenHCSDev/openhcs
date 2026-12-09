"""CellProfiler setup-module declarations and source lowering."""

from __future__ import annotations

import ast
import re
from collections.abc import Mapping, Sequence
from dataclasses import replace
from enum import Enum
from typing import Callable, ClassVar

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.axes.axis_declarations import Axis, AxisFamily, ColourAxis, StackAxis
from arraypipe.config.pipeline_config import SourceBindingsConfig
from arraypipe.source.source_binding_plans import (
    PairByOrder,
    SourceBindingMatchDimension,
    SourceBindingMatchField,
    SourceSetPairing,
)
from arraypipe.source.source_binding_roles import (
    BroadcastSource,
    ImagePlaneSource,
    MatchedSource,
    PrimaryPlaneRole,
    SourceArtifactRole,
    SourceProjectionRole,
    SourceSetRole,
)
from arraypipe.source.source_bindings import (
    FromPipelineStart,
    NamedSourceBinding,
    SourceBindingOrigin,
)
from arraypipe.source.source_matchers import (
    SourceFileName,
    TextContains,
    TextContainsRegex,
    TextDoesNotContain,
)
from arraypipe.source.source_matching import source_metadata_component
from arraypipe.source.source_metadata_filters import (
    MetadataExtractionRule,
    SourceFilterClause,
    SourceFilterMatchType,
)
from arraypipe.source.source_selectors import (
    ComponentSelector,
    MetadataSelector,
    SourceSelector,
)
from arraypipe.source.source_spatial_domain import VolumeSourceSpatialDomain
from arraypipe.source.source_voxel_spacing import (
    SourceVoxelSpacing,
    SourceVoxelSpacingUnit,
)


from arraypipe.artifacts.kinds import ArtifactType
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    decode_cellprofiler_setting_literal,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    SourceSetupCellProfilerModule,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    repeating_setting_blocks,
    setting_name_matches,
)
from openhcs.processing.backends.cellprofiler.shared.source_filter_parsing import _source_filter_clauses
from openhcs.processing.backends.cellprofiler.shared.source_metadata_modules import CellProfilerPathMetadataSource

_METADATA_MATCH_PATTERN = re.compile(
    '\\(metadata does (?P<field>[A-Za-z0-9_]+) \\"(?P<value>[^\\"]+)\\"\\)'
)


_NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS = SettingNameFamily(
    "Name to assign these images"
)
_NAMES_AND_TYPES_OBJECT_ALIAS_SETTINGS = SettingNameFamily(
    "Name to assign these objects"
)
_NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS = SettingNameFamily(
    "Name to assign this image"
)


class _NamesAndTypesChannelAllocator:
    """Allocate sequential colour-axis identities for NamesAndTypes primary planes."""

    def __init__(
        self,
        *,
        colour_axis: type[Axis],
        metadata_declares_channel: bool,
    ) -> None:
        self._colour_axis = colour_axis
        self._metadata_declares_channel = metadata_declares_channel
        self._used_channel_values: set[str] = set()
        self._next_channel_index = 1

    def _allocate_next_channel(self) -> ComponentSelector:
        while str(self._next_channel_index) in self._used_channel_values:
            self._next_channel_index += 1
        identity = ComponentSelector(
            component=self._colour_axis,
            value=str(self._next_channel_index),
        )
        self._used_channel_values.add(identity.value)
        self._next_channel_index += 1
        return identity

    def attach_matched(
        self,
        binding: NamedSourceBinding,
        selector: SourceSelector,
    ) -> NamedSourceBinding:
        channel_identity = _selector_component_identity(selector, self._colour_axis)
        if channel_identity is None and not self._metadata_declares_channel:
            channel_identity = self._allocate_next_channel()
        elif channel_identity is not None:
            self._used_channel_values.add(channel_identity.value)
            self._next_channel_index += 1
        if channel_identity is None:
            return binding
        return replace(binding, component_identity=(channel_identity,))

    def attach_single(self, binding: NamedSourceBinding) -> NamedSourceBinding:
        return replace(binding, component_identity=(self._allocate_next_channel(),))


class _NamesAndTypesChannelPolicy:
    """Whether a CellProfiler source image type claims a colour-axis channel slot."""

    @classmethod
    def attach_matched(
        cls,
        binding: NamedSourceBinding,
        allocator: _NamesAndTypesChannelAllocator,
        selector: SourceSelector,
    ) -> NamedSourceBinding:
        del allocator, selector
        return binding

    @classmethod
    def attach_single(
        cls,
        binding: NamedSourceBinding,
        allocator: _NamesAndTypesChannelAllocator,
    ) -> NamedSourceBinding:
        del allocator
        return binding


class _PrimaryPlaneChannelPolicy(_NamesAndTypesChannelPolicy):
    @classmethod
    def attach_matched(
        cls,
        binding: NamedSourceBinding,
        allocator: _NamesAndTypesChannelAllocator,
        selector: SourceSelector,
    ) -> NamedSourceBinding:
        return allocator.attach_matched(binding, selector)

    @classmethod
    def attach_single(
        cls,
        binding: NamedSourceBinding,
        allocator: _NamesAndTypesChannelAllocator,
    ) -> NamedSourceBinding:
        return allocator.attach_single(binding)


class CellProfilerSourceImageType(Enum):
    """CellProfiler source image type lowered to generic binding behavior."""

    def __new__(
        cls,
        literal: str,
        artifact_kind: type[ArtifactType],
        projection_role: type[SourceProjectionRole],
        load_as_monochrome: bool,
        load_as_mask: bool,
        source_channel_axis: int | None,
        source_channel_counts: frozenset[int] | None,
        assignment_alias_settings: SettingNameFamily,
        single_image_alias_settings: SettingNameFamily,
        channel_policy: type[_NamesAndTypesChannelPolicy],
    ):
        member = object.__new__(cls)
        member._value_ = literal
        member.artifact_kind = artifact_kind
        member.projection_role = projection_role
        member.load_as_monochrome = load_as_monochrome
        member.load_as_mask = load_as_mask
        member.source_channel_axis = source_channel_axis
        member.source_channel_counts = source_channel_counts
        member.assignment_alias_settings = assignment_alias_settings
        member.single_image_alias_settings = single_image_alias_settings
        member.channel_policy = channel_policy
        return member

    GRAYSCALE = (
        "grayscale image",
        ImageArtifactType,
        PrimaryPlaneRole,
        True,
        False,
        None,
        None,
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS,
        _PrimaryPlaneChannelPolicy,
    )
    COLOR = (
        "color image",
        ImageArtifactType,
        PrimaryPlaneRole,
        False,
        False,
        -1,
        None,
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS,
        _PrimaryPlaneChannelPolicy,
    )
    BINARY_IMAGE = (
        "binary image",
        ImageArtifactType,
        PrimaryPlaneRole,
        True,
        True,
        None,
        None,
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS,
        _PrimaryPlaneChannelPolicy,
    )
    BINARY_MASK = (
        "binary mask",
        ImageArtifactType,
        PrimaryPlaneRole,
        True,
        True,
        None,
        None,
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS,
        _PrimaryPlaneChannelPolicy,
    )
    MASK = (
        "mask",
        ImageArtifactType,
        PrimaryPlaneRole,
        True,
        True,
        None,
        None,
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS,
        _PrimaryPlaneChannelPolicy,
    )
    ILLUMINATION_FUNCTION = (
        "illumination function",
        ImageArtifactType,
        SourceArtifactRole,
        False,
        False,
        None,
        None,
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS,
        _NamesAndTypesChannelPolicy,
    )
    OBJECTS = (
        "objects",
        ObjectLabelsArtifactType,
        SourceArtifactRole,
        False,
        False,
        None,
        None,
        _NAMES_AND_TYPES_OBJECT_ALIAS_SETTINGS,
        _NAMES_AND_TYPES_OBJECT_ALIAS_SETTINGS,
        _NamesAndTypesChannelPolicy,
    )

    @classmethod
    def from_literal(cls, value: str) -> CellProfilerSourceImageType:
        normalized = value.strip().casefold()
        for member in cls:
            if member.value == normalized:
                return member
        raise ValueError(f"Unsupported CellProfiler source image type {value!r}.")

    def binding(
        self,
        alias: str,
        selector: SourceSelector,
        origin: type[SourceBindingOrigin],
        *,
        source_set_role: type[SourceSetRole],
        explicit_source: ImagePlaneSource | None = None,
    ) -> NamedSourceBinding:
        return NamedSourceBinding(
            alias=alias,
            selector=selector,
            origin=origin,
            artifact_kind=self.artifact_kind,
            source_set_role=source_set_role,
            projection_role=self.projection_role,
            explicit_source=explicit_source,
            load_as_monochrome=self.load_as_monochrome,
            load_as_mask=self.load_as_mask,
            source_channel_axis=self.source_channel_axis,
            source_channel_counts=self.source_channel_counts,
        )


def _selector_from_rule_criteria(rule_criteria: str) -> SourceSelector:
    return SourceSelector(
        metadata=tuple(
            MetadataSelector(match.group("field"), match.group("value"))
            for match in _METADATA_MATCH_PATTERN.finditer(rule_criteria)
        ),
        filters=_source_filter_clauses(rule_criteria),
    )


def _selector_component_identity(
    selector: SourceSelector,
    component: type[Axis],
) -> ComponentSelector | None:
    declared = tuple(
        candidate
        for candidate in selector.components
        if candidate.component is component
    )
    declared += tuple(
        ComponentSelector(component=component, value=metadata.value)
        for metadata in selector.metadata
        if source_metadata_component(metadata.field) is component
    )
    values = tuple(dict.fromkeys(candidate.value for candidate in declared))
    if len(values) > 1:
        raise ValueError(
            f"Source selector declares conflicting {component.name} values "
            f"{values!r}."
        )
    if not values:
        return None
    return ComponentSelector(component=component, value=values[0])


def _metadata_rules_declare_component(
    config: SourceBindingsConfig,
    component: type[Axis],
) -> bool:
    return any(
        source_metadata_component(field) is component
        for rule in config.metadata_rule_declarations
        for field in rule.capture_fields
    )


def _merge_bindings(
    config: SourceBindingsConfig,
    bindings: Sequence[NamedSourceBinding],
) -> SourceBindingsConfig:
    return replace(config, bindings=(*config.binding_declarations, *bindings))


_LOAD_IMAGES_ALIAS = SettingNameFamily(
    "What do you want to call this image in CellProfiler?"
)
_LOAD_IMAGES_MATCH_TEXT = SettingNameFamily(
    "Type the text that these images have in common (case-sensitive)"
)
_LOAD_IMAGES_METADATA_MODE = SettingNameFamily(
    "Do you want to extract metadata from the file name, the subfolder path or both?"
)


def _load_images_match_type(module: ModuleBlock) -> type[SourceFilterMatchType]:
    mode = module.get_setting("How do you want to load these files?", "")
    normalized = mode.strip().casefold()
    if not normalized or "exact" in normalized:
        return TextContains
    if "regular" in normalized or "regex" in normalized:
        return TextContainsRegex
    raise ValueError(f"Unsupported LoadImages matching mode: {mode!r}.")


def _load_images_filters(
    module: ModuleBlock,
    block: Sequence[ModuleSetting],
) -> tuple[SourceFilterClause, ...]:
    filters: list[SourceFilterClause] = []
    match_text = block_setting_value(block, _LOAD_IMAGES_MATCH_TEXT)
    if match_text:
        filters.append(
            SourceFilterClause(
                subject=SourceFileName,
                match_type=_load_images_match_type(module),
                value=decode_cellprofiler_setting_literal(match_text),
            )
        )
    if module.get_setting("Do you want to exclude certain files?", "") == "Yes":
        exclusion = module.get_setting(
            "Type the text that the excluded images have in common",
            "",
        )
        if exclusion:
            filters.append(
                SourceFilterClause(
                    subject=SourceFileName,
                    match_type=TextDoesNotContain,
                    value=decode_cellprofiler_setting_literal(exclusion),
                )
            )
    return tuple(filters)


def _load_images_metadata_sources(
    value: str,
) -> tuple[CellProfilerPathMetadataSource, ...]:
    normalized = value.strip().casefold()
    if not normalized or normalized == "none":
        return ()
    sources: list[CellProfilerPathMetadataSource] = []
    if "file" in normalized or "both" in normalized:
        sources.append(CellProfilerPathMetadataSource.FILE_NAME)
    if any(token in normalized for token in ("folder", "subfolder", "path", "both")):
        sources.append(CellProfilerPathMetadataSource.FOLDER_NAME)
    if not sources:
        raise ValueError(f"Unsupported LoadImages metadata extraction mode: {value!r}.")
    return tuple(dict.fromkeys(sources))


class LoadImagesModule(SourceSetupCellProfilerModule):
    module_name = "LoadImages"

    @classmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        del cls
        file_type = module.get_setting("What type of files are you loading?", "")
        if file_type and "individual" not in file_type.strip().casefold():
            raise ValueError(
                "LoadImages source declarations require individual images, got "
                f"{file_type!r}."
            )

        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=_LOAD_IMAGES_MATCH_TEXT,
        )
        bindings: list[NamedSourceBinding] = []
        metadata_rules = list(config.metadata_rule_declarations)
        for block in blocks:
            alias = block_setting_value(block, _LOAD_IMAGES_ALIAS)
            if not alias:
                continue
            filters = _load_images_filters(module, block)
            selector = SourceSelector(filters=filters)
            source_type = CellProfilerSourceImageType.GRAYSCALE
            bindings.append(
                source_type.binding(
                    alias,
                    selector,
                    FromPipelineStart,
                    source_set_role=MatchedSource,
                )
            )
            for path_source in _load_images_metadata_sources(
                block_setting_value(block, _LOAD_IMAGES_METADATA_MODE)
            ):
                metadata_rules.append(
                    MetadataExtractionRule(
                        source=path_source.source,
                        pattern=path_source.load_images_pattern(block),
                        filters=filters,
                    )
                )

        grouping_fields = config.grouping_metadata_fields
        if (
            module.get_setting("Do you want to group image sets by metadata?", "")
            == "Yes"
        ):
            grouping_fields = tuple(
                field.strip()
                for field in re.split(
                    "[,;]",
                    module.get_setting(
                        "What metadata fields do you want to group by?",
                        "",
                    ),
                )
                if field.strip()
            )
        return replace(
            _merge_bindings(config, bindings),
            metadata_rules=tuple(metadata_rules),
            grouping_metadata_fields=grouping_fields,
        )


def _positive_float_setting(
    module: ModuleBlock,
    name: str,
    default: float,
) -> float:
    value = module.get_setting(name, str(default)).strip()
    try:
        parsed = float(value)
    except ValueError as exc:
        raise ValueError(
            f"{module.name} setting {name!r} must be a float, got {value!r}."
        ) from exc
    if parsed <= 0:
        raise ValueError(
            f"{module.name} setting {name!r} must be positive, got {value!r}."
        )
    return parsed


def _names_and_types_count(
    module: ModuleBlock,
    setting_name: str,
    *,
    default: int | None = None,
) -> int:
    raw_count = module.get_setting(setting_name, "").strip()
    if not raw_count and default is not None:
        return default
    try:
        count = int(raw_count)
    except ValueError as exc:
        raise ValueError(
            f"NamesAndTypes {setting_name!r} must be an integer, got {raw_count!r}."
        ) from exc
    if count < 0:
        raise ValueError(f"NamesAndTypes {setting_name!r} cannot be negative.")
    return count


def _settings_after(
    module: ModuleBlock,
    setting_name: str | SettingNameFamily,
) -> tuple[ModuleSetting, ...]:
    records = tuple(module.iter_settings())
    for index, setting in enumerate(records):
        if setting_name_matches(setting.name, setting_name):
            return records[index + 1 :]
    raise ValueError(
        f"{module.name}({module.module_num}) has no {setting_name!r} setting."
    )


def _required_block_setting(
    module: ModuleBlock,
    block: Sequence[ModuleSetting],
    setting_name: str | SettingNameFamily,
) -> str:
    values = tuple(
        setting.value.strip()
        for setting in block
        if setting_name_matches(setting.name, setting_name)
    )
    if len(values) != 1 or not values[0]:
        raise ValueError(
            f"{module.name}({module.module_num}) repeated block requires "
            f"exactly one non-empty setting {setting_name!r}, got {len(values)}."
        )
    return values[0]


def _declared_semantic_blocks(
    records: Sequence[ModuleSetting],
    count: int,
    *,
    semantic_settings: Sequence[str | SettingNameFamily],
    is_complete: Callable[[Sequence[ModuleSetting]], bool],
) -> tuple[tuple[tuple[ModuleSetting, ...], ...], tuple[ModuleSetting, ...]]:
    """Parse exactly declared repeated blocks independent of field order."""

    if count == 0:
        return (), tuple(records)
    blocks: list[tuple[ModuleSetting, ...]] = []
    current: list[ModuleSetting] = []
    for index, setting in enumerate(records):
        if not current and not any(
            setting_name_matches(setting.name, family) for family in semantic_settings
        ):
            continue
        current.append(setting)
        if not is_complete(current):
            continue
        blocks.append(tuple(current))
        current = []
        if len(blocks) == count:
            return tuple(blocks), tuple(records[index + 1 :])
    if current:
        blocks.append(tuple(current))
    return tuple(blocks), ()


def _setting_count(
    block: Sequence[ModuleSetting],
    setting_name: str | SettingNameFamily,
) -> int:
    return sum(setting_name_matches(setting.name, setting_name) for setting in block)


def _image_plane_source(value: str) -> ImagePlaneSource:
    fields = value.split(" ")
    if len(fields) > 4:
        raise ValueError(
            "NamesAndTypes 'Single image location' must contain URL, series, "
            "index, and channel fields."
        )
    fields.extend("" for _ in range(4 - len(fields)))
    uri, series, index, channel = fields
    if not uri:
        raise ValueError("NamesAndTypes 'Single image location' URL cannot be empty.")
    return ImagePlaneSource(
        uri=uri,
        series=series or None,
        index=index or None,
        colour_sample=channel or None,
    )


def _match_metadata_dimensions(value: str) -> tuple[SourceBindingMatchDimension, ...]:
    try:
        records = ast.literal_eval(decode_cellprofiler_setting_literal(value))
    except (SyntaxError, ValueError) as exc:
        raise ValueError(
            f"Invalid NamesAndTypes 'Match metadata' value: {value!r}."
        ) from exc
    if not isinstance(records, list):
        raise TypeError("NamesAndTypes 'Match metadata' must parse to a list.")
    dimensions: list[SourceBindingMatchDimension] = []
    for record in records:
        if not isinstance(record, Mapping):
            raise TypeError("NamesAndTypes match metadata entries must be mappings.")
        fields = tuple(
            SourceBindingMatchField(alias=str(alias), metadata_field=str(field))
            for alias, field in record.items()
            if field is not None
        )
        if fields:
            dimensions.append(SourceBindingMatchDimension(fields=fields))
    return tuple(dimensions)


def _names_and_types_match_plan(module: ModuleBlock) -> SourceSetPairing:
    """Decode NamesAndTypes' image-set matching method; Order when unset."""

    pairings = tuple(
        dict.fromkeys(
            SourceSetPairing.named(value)
            for value in module.get_setting_values("Image set matching method")
            if value.strip()
        )
    )
    if len(pairings) > 1:
        raise ValueError("NamesAndTypes declared conflicting matching methods.")
    if not pairings:
        return PairByOrder()
    return pairings[0].handle_names_and_types_match_plan(module, _match_metadata_dimensions)


class NamesAndTypesModule(SourceSetupCellProfilerModule):
    module_name = "NamesAndTypes"
    image_alias_settings: ClassVar[SettingNameFamily] = (
        _NAMES_AND_TYPES_IMAGE_ALIAS_SETTINGS
    )
    object_alias_settings: ClassVar[SettingNameFamily] = (
        _NAMES_AND_TYPES_OBJECT_ALIAS_SETTINGS
    )
    single_image_alias_settings: ClassVar[SettingNameFamily] = (
        _NAMES_AND_TYPES_SINGLE_IMAGE_ALIAS_SETTINGS
    )
    single_image_location_settings: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Single image location"
    )
    image_type_settings: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the image type"
    )
    rule_criteria_settings: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the rule criteria",
    )
    match_metadata_settings: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Match metadata"
    )

    @classmethod
    def _assignment_block_is_complete(
        cls,
        block: Sequence[ModuleSetting],
    ) -> bool:
        return (
            _setting_count(block, cls.rule_criteria_settings) == 1
            and _setting_count(block, cls.image_type_settings) == 1
            and (
                _setting_count(block, cls.image_alias_settings) == 1
                or _setting_count(block, cls.object_alias_settings) == 1
            )
        )

    @classmethod
    def _single_block_is_complete(
        cls,
        block: Sequence[ModuleSetting],
    ) -> bool:
        return (
            _setting_count(block, cls.single_image_location_settings) == 1
            and _setting_count(block, cls.image_type_settings) == 1
            and (
                _setting_count(block, cls.single_image_alias_settings) == 1
                or _setting_count(block, cls.object_alias_settings) == 1
            )
        )

    @classmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        assignment_count = _names_and_types_count(module, "Assignments count")
        single_count = _names_and_types_count(
            module,
            "Single images count",
            default=0,
        )
        repeated_records = _settings_after(module, "Assignments count")
        assignment_blocks, single_records = _declared_semantic_blocks(
            repeated_records,
            assignment_count,
            semantic_settings=(
                cls.rule_criteria_settings,
                cls.image_type_settings,
                cls.image_alias_settings,
                cls.object_alias_settings,
            ),
            is_complete=cls._assignment_block_is_complete,
        )
        single_blocks, _trailing_records = _declared_semantic_blocks(
            single_records,
            single_count,
            semantic_settings=(
                cls.single_image_location_settings,
                cls.image_type_settings,
                cls.single_image_alias_settings,
                cls.object_alias_settings,
            ),
            is_complete=cls._single_block_is_complete,
        )
        if len(assignment_blocks) != assignment_count:
            raise ValueError(
                f"NamesAndTypes declared {assignment_count} assignments but "
                f"provided {len(assignment_blocks)} assignment blocks."
            )
        if len(single_blocks) != single_count:
            raise ValueError(
                f"NamesAndTypes declared {single_count} single images but "
                f"provided {len(single_blocks)} single-image blocks."
            )

        bindings: list[NamedSourceBinding] = []
        explicit_sources: list[ImagePlaneSource] = []
        # CellProfiler image names are the colour axis of the active family.
        colour_axis = AxisFamily.active().one(ColourAxis)
        metadata_declares_channel = _metadata_rules_declare_component(
            config,
            colour_axis,
        )
        channel_allocator = _NamesAndTypesChannelAllocator(
            colour_axis=colour_axis,
            metadata_declares_channel=metadata_declares_channel,
        )
        for block in assignment_blocks:
            source_type = CellProfilerSourceImageType.from_literal(
                _required_block_setting(
                    module,
                    block,
                    cls.image_type_settings,
                )
            )
            alias = _required_block_setting(
                module, block, source_type.assignment_alias_settings
            )
            selector = _selector_from_rule_criteria(
                _required_block_setting(
                    module,
                    block,
                    cls.rule_criteria_settings,
                )
            )
            binding = source_type.binding(
                alias,
                selector,
                FromPipelineStart,
                source_set_role=MatchedSource,
            )
            bindings.append(
                source_type.channel_policy.attach_matched(
                    binding, channel_allocator, selector
                )
            )

        for block in single_blocks:
            source_type = CellProfilerSourceImageType.from_literal(
                _required_block_setting(
                    module,
                    block,
                    cls.image_type_settings,
                )
            )
            alias = _required_block_setting(
                module, block, source_type.single_image_alias_settings
            )
            explicit_source = _image_plane_source(
                _required_block_setting(
                    module,
                    block,
                    cls.single_image_location_settings,
                )
            )
            binding = source_type.binding(
                alias,
                SourceSelector(),
                FromPipelineStart,
                source_set_role=BroadcastSource,
                explicit_source=explicit_source,
            )
            bindings.append(
                source_type.channel_policy.attach_single(binding, channel_allocator)
            )
            explicit_sources.append(explicit_source)

        source_stack_components = config.source_stack_components
        source_spatial_domain = config.source_spatial_domain
        if module.get_setting("Process as 3D?", "No").strip().casefold() == "yes":
            source_stack_components = tuple(
                dict.fromkeys(
                    (*source_stack_components, AxisFamily.active().one(StackAxis))
                )
            )
            source_spatial_domain = VolumeSourceSpatialDomain()
        voxel_spacing = relative_voxel_spacing(
            x=_positive_float_setting(
                module,
                "Relative pixel spacing in X",
                1.0,
            ),
            y=_positive_float_setting(
                module,
                "Relative pixel spacing in Y",
                1.0,
            ),
            z=_positive_float_setting(
                module,
                "Relative pixel spacing in Z",
                1.0,
            ),
        )
        return replace(
            _merge_bindings(config, bindings),
            match_plan=_names_and_types_match_plan(module),
            image_plane_sources=tuple(
                dict.fromkeys((*config.image_plane_sources, *explicit_sources))
            ),
            source_stack_components=source_stack_components,
            source_spatial_domain=source_spatial_domain,
            source_voxel_spacing=voxel_spacing,
        )


def relative_voxel_spacing(*, x: float, y: float, z: float) -> SourceVoxelSpacing:
    """Return CellProfiler Image.spacing semantics from NamesAndTypes relative spacing."""
    raw_y = float(y)
    if raw_y <= 0:
        raise ValueError("CellProfiler relative pixel spacing in Y must be positive.")
    return SourceVoxelSpacing(
        (float(z) / raw_y, 1.0, float(x) / raw_y),
        unit=SourceVoxelSpacingUnit.RELATIVE,
    )

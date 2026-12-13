from __future__ import annotations

from dataclasses import replace
from enum import Enum

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.axes.axis_declarations import Axis
from arraypipe.source.source_binding_roles import (
    ImagePlaneSource,
    PrimaryPlaneRole,
    SourceArtifactRole,
    SourceProjectionRole,
    SourceSetRole,
)
from arraypipe.source.source_bindings import NamedSourceBinding, SourceBindingOrigin
from arraypipe.source.source_matching import source_metadata_component
from arraypipe.source.source_selectors import ComponentSelector, SourceSelector

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily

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


class CellProfilerSourceImageType(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler source image type lowered to generic binding behavior."""

    artifact_kind: type[ArtifactType]
    projection_role: type[SourceProjectionRole]
    load_as_monochrome: bool
    load_as_mask: bool
    source_channel_axis: int | None
    source_channel_counts: frozenset[int] | None
    assignment_alias_settings: SettingNameFamily
    single_image_alias_settings: SettingNameFamily
    channel_policy: type[_NamesAndTypesChannelPolicy]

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
        ComponentSelector(component=component, value=str(metadata.value))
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

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, field, fields
from enum import Enum
from typing import Annotated, ClassVar, List, Optional, Union

from arraypipe.axes.axis_declarations import Axis, AxisFamily, AxisRole
from arraypipe.axes.declared_axes import DECLARED_AXES_FIELD, DeclaredAxes, DeclaredAxis
from arraypipe.axes.viewer_display import ViewerSlotFamily
from arraypipe.config.config_sections import GlobalConfigSection
from metaclass_registry import REPLACES_REGISTERED_ATTRIBUTE, AutoRegisterMeta
from objectstate import abbreviation
from objectstate.lazy_factory import (
    LazyDataclass,
    get_inherited_field_names,
    rebuild_with_none_defaults,
)
from polystore.streaming.viewer_transport import ViewerDisplayConfigABC
from python_introspect import (
    AnnotatedDataclassValidationMixin,
    Enableable,
    RegisteredClassChoices,
)
from python_introspect.enableable import EnableableMeta
from zmqruntime.config import NonBlankString, TcpPort, TransportMode
from zmqruntime.transport import get_default_transport_mode
from zmqruntime.viewer_protocol import ViewerWireValue

from openhcs.core.config.streaming_config_declarations import ViewerFamily


def inherit_fields_as_none(cls: type) -> type:
    """Rebuild a section dataclass with inherited fields defaulted to ``None`` once at definition time."""

    inherited_fields = get_inherited_field_names(cls)
    if not inherited_fields:
        return cls
    return rebuild_with_none_defaults(cls, inherited_fields)


class StreamingConfigMeta(EnableableMeta, AutoRegisterMeta):
    """Metaclass for enableable streaming configs registered by viewer family.

    Steps, forms and the compiler hold the lazy form of a streaming config, so
    the lazy form is the registered type for its viewer: it declares that it
    takes the key from the config it was generated from. The lazy form of a
    config that is not registered (the abstract root) replaces nothing.
    """

    def __new__(mcs, name, bases, attrs, **class_kwargs):
        if LazyDataclass in bases:
            generated_from = bases[0]
            registry = getattr(generated_from, "__registry__", {})
            if any(registered is generated_from for registered in dict.values(registry)):
                attrs = {**attrs, REPLACES_REGISTERED_ATTRIBUTE: generated_from}
        return super().__new__(mcs, name, bases, attrs, **class_kwargs)


class PartitionFilterMode(ABC, metaclass=AutoRegisterMeta):
    """Whether a partition filter selects the values to include or to exclude.

    Each mode is a subclass carrying what it does; ``name`` is its spelling in
    forms and on the wire.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[PartitionFilterMode]]] = {}

    name: ClassVar[str | None] = None
    preview_prefix: ClassVar[str]
    """This mode's compact operator in a filter preview."""
    keeps_matches: ClassVar[bool]
    """Matched values are the selection (include), not its complement."""


class IncludePartitions(PartitionFilterMode):
    name = "include"
    preview_prefix = "+"
    keeps_matches = True


class ExcludePartitions(PartitionFilterMode):
    name = "exclude"
    preview_prefix = "-"
    keeps_matches = False


class AxisRoleModeDisplayConfig(ViewerDisplayConfigABC):
    """Viewer display config with one slot field per axis role.

    Each mode field names its role in ``metadata["axis_role"]``. An axis takes
    the slot of the first mode field whose role it carries, else the slot its
    viewer's slot family gives its roles. The config streams the active
    family's axis declarations, so the viewer never consults its own family.
    """

    @classmethod
    def role_mode_fields(cls) -> tuple[tuple[type[AxisRole], str], ...]:
        return tuple(
            (declared.metadata["axis_role"], declared.name)
            for declared in fields(cls)
            if "axis_role" in declared.metadata
        )

    @property
    def COMPONENT_ORDER(self) -> tuple[str, ...]:
        return AxisFamily.active().names()

    def slot_for_axis(self, axis: type[Axis]) -> str:
        for role, field_name in self.role_mode_fields():
            if issubclass(axis, role):
                return getattr(self, field_name).value
        return self.slot_family.slot_for(DeclaredAxis.of(axis)).wire_value

    def component_modes(self) -> dict[str, str]:
        """The slot of every axis of the active family, by axis name."""

        return {axis.name: self.slot_for_axis(axis) for axis in AxisFamily.active().axes}

    def display_payload_extra(self) -> dict[str, ViewerWireValue]:
        """Stream the axis declarations and this viewer's settings."""

        return {
            DECLARED_AXES_FIELD: DeclaredAxes.of(AxisFamily.active().axes).to_wire(),
            **self.settings_wire_mapping(),
        }


def role_slot_field(
    slot_family: type[ViewerSlotFamily],
    slot_choices: type[Enum],
    role: type[AxisRole],
    description: str,
):
    """One per-role slot field whose default is the slot family's slot for the role."""

    return field(
        default=slot_choices(slot_family.slot_for_roles((role,)).wire_value),
        metadata={"axis_role": role, "description": description},
    )


class ShowUnfilteredPreviewMixin:
    """Show the config preview label even when ``partition_filter`` is ``None``."""

    def unfiltered_preview_label(self, label: str) -> str | None:
        return label


@abbreviation("pfc")
@dataclass(frozen=True)
class PartitionFilterConfig(AnnotatedDataclassValidationMixin, GlobalConfigSection):
    """Base execution-domain filter inherited by specialized partition policies.

    At pipeline scope this constrains which partition values compile and execute. Nominal
    subclasses reuse the same selection for their own narrower behavior, such
    as main-flow persistence, step checkpoints, or viewer emission.
    """

    global_config_options: ClassVar[Mapping[str, object]] = {
        "preview_label": "FILT",
        "inherit_as_none": False,
    }

    def unfiltered_preview_label(self, label: str) -> str | None:
        """Return preview text when ``partition_filter`` is ``None``."""
        return None

    @property
    def has_partition_filter(self) -> bool:
        """Whether this config constrains partition values."""
        return self.partition_filter is not None

    partition_filter: Annotated[Optional[Union[List[str], str, int]], abbreviation("")] = (
        None
    )
    """Selection matched against the dataset's ordered partition values.

    Use a list for exact IDs; a string for one ID, comma-separated IDs,
    ``row:A``, ``col:01-06``, or an inclusive ``A01:A12`` range; or a
    non-negative integer for the first N available values. ``None`` bypasses
    filtering. Zero matches no values, so include mode selects none and exclude
    mode selects all.
    """

    partition_filter_mode: Annotated[
        type[PartitionFilterMode],
        abbreviation("filter_mode"),
        RegisteredClassChoices(PartitionFilterMode),
    ] = IncludePartitions
    """Apply ``partition_filter`` as the values to include or the values to exclude.

    Include mode rejects unknown explicit values. Exclude mode ignores unknown
    explicit values and preserves every unmatched available value.
    """

    @classmethod
    def active_fields_on(
        cls,
        step: object,
    ) -> tuple[tuple[str, PartitionFilterConfig], ...]:
        """Return named partition-filter configs on ``step`` that declare a filter."""
        return tuple(
            (field_name, config)
            for field_name, config in vars(step).items()
            if isinstance(config, cls) and config.has_partition_filter
        )

    @classmethod
    def partition_filter_inheritance_branch(cls) -> type[PartitionFilterConfig]:
        """Return the nominal MRO branch that may supply inherited filters."""
        return cls

    @classmethod
    def accepts_partition_filter_provenance(cls, source_type: type) -> bool:
        """Return whether an inherited filter belongs to this policy branch."""
        from objectstate import get_base_type_for_lazy

        config_type = get_base_type_for_lazy(cls) or cls
        source_base = get_base_type_for_lazy(source_type) or source_type
        branch_type = cls.partition_filter_inheritance_branch()
        branch_base = get_base_type_for_lazy(branch_type) or branch_type
        return (
            issubclass(source_base, config_type)
            or source_base in branch_base.mro()
        )


@abbreviation("step_pf")
@inherit_fields_as_none
@dataclass(frozen=True)
class StepPartitionFilterConfig(PartitionFilterConfig):
    """Step-policy filter inheriting the broader pipeline execution domain."""

    global_config_options: ClassVar[Mapping[str, object]] = {
        "always_viewable_fields": ["partition_filter"],
        "inherit_as_none": False,
    }


@abbreviation("stream")
@inherit_fields_as_none
@dataclass(frozen=True)
class StreamingDefaults(Enableable, StepPartitionFilterConfig):
    """Default configuration for streaming to visualizers.

    An unset viewer partition filter inherits the broader scope. A viewer override
    can narrow emission, but it cannot undo loading or processing already chosen
    by the pipeline execution-domain filter.

    The 'persistent' field is conditionally shown in list item previews via
    always_viewable_fields. Since this config is Enableable, the persistent field
    will only appear when enabled=True. This means disabled streaming configs won't
    clutter the preview with persistence info, but enabled ones will show whether
    the viewer persists after pipeline completion.
    """

    global_config_options: ClassVar[Mapping[str, object]] = {
        "always_viewable_fields": ["partition_filter"],
        "inherit_as_none": False,
    }

    persistent: Annotated[bool, abbreviation("persist")] = True
    """Keep the managed viewer open after the pipeline stops sending data."""

    host: Annotated[NonBlankString, abbreviation("host")] = "localhost"
    """Viewer host used by the selected transport.

    Use ``localhost`` for a viewer on this machine. A remote host requires TCP;
    IPC transports remain local regardless of this value.
    """

    listen_host: Annotated[NonBlankString, abbreviation("listen")] = "127.0.0.1"
    """Interface for a locally launched viewer's TCP data and control sockets.

    The default keeps managed viewers local. Set an explicit interface or
    ``*`` to permit remote clients. This does not change the connection host
    above, rebind an externally owned viewer, or affect IPC transport.
    """

    transport_mode: Annotated[TransportMode, abbreviation("transport")] = (
        get_default_transport_mode()
    )
    """Transport used for viewer data and control messages.

    The platform default is TCP on Windows and IPC on Unix-like systems. Choose
    TCP for remote viewers; IPC is local-only.
    """

    enabled: Annotated[bool, abbreviation("enabled")] = False
    """Emit this step's eligible outputs to the configured viewer when enabled."""

    scope_accent_color: Annotated[Optional[str], abbreviation("accent")] = field(
        default=None,
        metadata={"ui_hidden": True},
    )
    """Exact owner-projected scope accent used to frame a managed viewer."""


@abbreviation("stream_cfg")
@inherit_fields_as_none
@dataclass(frozen=True)
class StreamingConfig(
    ShowUnfilteredPreviewMixin,
    StreamingDefaults,
    metaclass=StreamingConfigMeta,
):
    """Abstract base configuration for streaming to visualizers.

    Uses multiple inheritance from StepPartitionFilterConfig and StreamingDefaults.
    Inherited fields (persistent, host, port, transport_mode) are automatically set to None
    by inherit_fields_as_none, enabling polymorphic access without
    type-specific attribute names.
    """

    global_config_options: ClassVar[Mapping[str, object]] = {
        "ui_hidden": True,
        "inherit_as_none": False,
    }

    __registry__: ClassVar[dict[type[ViewerFamily], type[StreamingConfig]]]
    __registry_key__ = "viewer_family"
    viewer_family: ClassVar[type[ViewerFamily]]

    @property
    @abstractmethod
    def port(self) -> TcpPort:
        """Port for streaming communication. Each streamer type has its own default."""


    @classmethod
    @abstractmethod
    def port_from_config(cls, config) -> Optional[int]:
        """Read this streaming config type's port from an ObjectState-backed config."""

    @abstractmethod
    def viewer_surface(self, source):
        """Return viewer transport/display/source surface for this source identity."""

    @abstractmethod
    def streaming_viewer_surface(self, context):
        """Return viewer transport/display/source surface for a processing context."""

    @classmethod
    def supported_config_keys(cls) -> tuple[str, ...]:
        """Registered ObjectState field keys for streaming configs."""
        return tuple(
            ViewerFamily.named(viewer_type).config_key
            for viewer_type in cls.supported_viewer_types()
        )

    @classmethod
    def supported_viewer_types(cls) -> tuple[Enum, ...]:
        """Boundary names of the viewers that have a streaming config."""

        return tuple(
            viewer_type
            for viewer_type in ViewerFamily.viewer_type_enum()
            if ViewerFamily.named(viewer_type) in cls.__registry__
        )

    @classmethod
    def config_type_for_viewer(
        cls,
        viewer_type: Enum,
    ) -> type[StreamingConfig]:
        """Return the registered config declaration for one viewer."""

        return cls.__registry__[ViewerFamily.named(viewer_type)]

    @classmethod
    def config_type_for_key(cls, config_key: str) -> type[StreamingConfig]:
        """Return the registered streaming config type for an ObjectState field key."""
        return cls.__registry__[ViewerFamily.for_config_key(config_key)]

    @classmethod
    def display_name_for_config_key(cls, config_key: str) -> str:
        """Return viewer display text for an ObjectState streaming config field key."""
        return ViewerFamily.for_config_key(config_key).display_name

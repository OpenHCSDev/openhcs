from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar, TypeAlias

from polystore.exceptions import MetadataNotFoundError
from polystore.streaming.viewer_transport import ViewerStreamSourceIdentity

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.registry import KeyedAutoRegistry
from openhcs.runtime.viewer.viewer_component_coordinates import ComponentValue
from openhcs.runtime.viewer.viewer_component_system import ViewerComponentLayout

ComponentDisplayName: TypeAlias = str | int | float | bool | None


StreamComponentDomainMetadataItems: TypeAlias = tuple[dict[str, ComponentValue], ...]


class StreamComponentNameMetadata(dict[str, dict[str, ComponentDisplayName]]):
    """Component value display names keyed by component then raw value."""


class StreamComponentNameMap(StreamComponentNameMetadata):
    """Mutable builder for stream component display-name metadata."""

    def merge_component_values(
        self,
        component: str,
        values: dict[str, ComponentDisplayName],
    ) -> None:
        if not values:
            return
        if component not in self:
            self[component] = {}
        self[component].update(values)

    def include_observed_value(self, component: str, value: ComponentValue) -> None:
        if component not in self:
            self[component] = {}
        wire_value = str(value)
        if wire_value not in self[component]:
            self[component][wire_value] = None


@dataclass(frozen=True)
class StreamMetadataRoot:
    """Metadata root that has a metadata document discoverable by the handler."""

    source: ViewerStreamSourceIdentity
    root: Path

    @classmethod
    def from_candidate(
        cls,
        source: ViewerStreamSourceIdentity,
        root: Path,
    ) -> StreamMetadataRoot:
        source.microscope_handler.metadata_handler.find_metadata_file(root)
        return cls(source=source, root=root)

    def component_display_names(
        self,
        component: str,
    ) -> dict[str, ComponentDisplayName]:
        values = self.source.microscope_handler.metadata_handler.get_component_values(
            self.root,
            component,
        )
        if values is None:
            return {}
        return {str(value): name for value, name in dict(values).items()}

    def component_values(self, component: str) -> tuple[ComponentValue, ...]:
        values = self.source.microscope_handler.metadata_handler.get_component_values(
            self.root,
            component,
        )
        if values is None:
            return ()
        return tuple(str(value) for value in values)


@dataclass(frozen=True)
class StreamMetadataRootAuthority:
    """Resolve unique metadata roots available to stream-output projection."""

    source: ViewerStreamSourceIdentity
    candidate_roots: tuple[Path, ...]

    @classmethod
    def from_context(cls, context: ExecutingContext) -> StreamMetadataRootAuthority:
        roots = []
        for value in (
            context.dataset_root,
            context.input_dir,
        ):
            if value is None:
                continue
            root = Path(value)
            if root not in roots:
                roots.append(root)
        return cls(
            source=ViewerStreamSourceIdentity(
                microscope_handler=context.microscope_handler,
                plate_path=context.dataset_root,
            ),
            candidate_roots=tuple(roots),
        )

    @classmethod
    def from_source_identity(
        cls,
        source: ViewerStreamSourceIdentity,
    ) -> StreamMetadataRootAuthority:
        roots = ()
        if source.plate_path is not None:
            roots = (Path(source.plate_path),)
        return cls(
            source=source,
            candidate_roots=roots,
        )

    def roots(self) -> tuple[StreamMetadataRoot, ...]:
        metadata_roots = []
        for root in self.candidate_roots:
            try:
                metadata_roots.append(
                    StreamMetadataRoot.from_candidate(
                        self.source,
                        root,
                    )
                )
            except (FileNotFoundError, MetadataNotFoundError, NotADirectoryError):
                continue
        return tuple(metadata_roots)


@dataclass(frozen=True)
class StreamComponentDomainProvider(
    KeyedAutoRegistry,
    registry_key="registry_key",
):
    """Nominal provider for declared stream component values and display names."""

    component: str
    metadata_roots: tuple[StreamMetadataRoot, ...]

    @classmethod
    def for_component(
        cls,
        *,
        context: ExecutingContext,
        component: str,
        metadata_roots: tuple[StreamMetadataRoot, ...],
    ) -> StreamComponentDomainProvider:
        for provider_type in cls.__registry__.values():
            if provider_type.supports(component):
                return provider_type.build_for_component(
                    context=context,
                    component=component,
                    metadata_roots=metadata_roots,
                )
        raise LookupError(
            f"No stream component domain provider registered for {component!r}."
        )

    @classmethod
    def build_for_component(
        cls,
        *,
        context: ExecutingContext,
        component: str,
        metadata_roots: tuple[StreamMetadataRoot, ...],
    ) -> StreamComponentDomainProvider:
        del context
        return cls(
            component=component,
            metadata_roots=metadata_roots,
        )

    @classmethod
    @abstractmethod
    def supports(cls, component: str) -> bool:
        """Return whether this provider owns the component's declared domain."""

    @abstractmethod
    def domain_metadata_items(self) -> StreamComponentDomainMetadataItems:
        """Return metadata entries declaring this component's value domain."""

    def include_display_names(self, name_map: StreamComponentNameMap) -> None:
        for metadata_root in self.metadata_roots:
            name_map.merge_component_values(
                self.component,
                metadata_root.component_display_names(self.component),
            )


@dataclass(frozen=True)
class StreamExecutionAxisDomainProvider(StreamComponentDomainProvider):
    """Declared domain provider for the execution multiprocessing axis."""

    registry_key: ClassVar[str] = "execution_axis"
    execution_axis_values: tuple[ComponentValue, ...] = ()

    @classmethod
    def build_for_component(
        cls,
        *,
        context: ExecutingContext,
        component: str,
        metadata_roots: tuple[StreamMetadataRoot, ...],
    ) -> StreamExecutionAxisDomainProvider:
        values = context.require_execution_runtime().execution_axis_values
        if not values:
            raise RuntimeError(
                "Streaming component domain requires at least one execution axis value."
            )
        return cls(
            component=component,
            metadata_roots=metadata_roots,
            execution_axis_values=values,
        )

    @classmethod
    def supports(cls, component: str) -> bool:
        return component == AxisFamily.active().partition_axis().name


    def domain_metadata_items(self) -> StreamComponentDomainMetadataItems:
        return tuple({self.component: value} for value in self.execution_axis_values)


@dataclass(frozen=True)
class StreamMetadataBackedComponentDomainProvider(StreamComponentDomainProvider):
    """Declared domain provider for components described by plate metadata roots."""

    registry_key: ClassVar[str] = "metadata"

    @classmethod
    def supports(cls, component: str) -> bool:
        return True

    def domain_metadata_items(self) -> StreamComponentDomainMetadataItems:
        items: list[dict[str, ComponentValue]] = []
        for metadata_root in self.metadata_roots:
            for value in metadata_root.component_values(self.component):
                items.append({self.component: value})
        return tuple(items)


@dataclass(frozen=True)
class StreamComponentDomainProviders:
    """Ordered domain-provider set for one viewer component layout."""

    values: tuple[StreamComponentDomainProvider, ...]

    @classmethod
    def from_layout(
        cls,
        *,
        context: ExecutingContext,
        layout: ViewerComponentLayout,
        metadata_roots: tuple[StreamMetadataRoot, ...],
    ) -> StreamComponentDomainProviders:
        return cls(
            tuple(
                StreamComponentDomainProvider.for_component(
                    context=context,
                    component=component,
                    metadata_roots=metadata_roots,
                )
                for component in layout.component_order
            )
        )

    def domain_metadata_items(self) -> StreamComponentDomainMetadataItems:
        return tuple(
            item
            for provider in self.values
            for item in provider.domain_metadata_items()
        )

    def include_display_names(self, name_map: StreamComponentNameMap) -> None:
        for provider in self.values:
            provider.include_display_names(name_map)

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)

from openhcs.core.components.parser_metaprogramming import FilenameParseResult
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.materialization.contracts import SourceStemAuthoritySelection
from openhcs.core.materialization.outputs import MaterializationValue
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_image_identity import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from openhcs.core.source.source_path_identity import source_path_identity


@dataclass(frozen=True)
class SourceComponentMetadataStemAuthority:
    """Construct source stems from component metadata through the filename parser."""

    parser: FilenameParser

    def stem(self, metadata: SourceComponentMetadata) -> str:
        return Path(
            self.parser.construct_filename(
                self.parser.bind_component_values(
                    self.component_values(metadata),
                    extension=self.required_extension(metadata),
                )
            )
        ).stem

    @staticmethod
    def required_extension(metadata: SourceComponentMetadata) -> str:
        if "extension" not in metadata:
            raise ValueError(
                "Component-addressed ROI paths require source component metadata "
                "to include an extension."
            )
        return str(metadata["extension"])

    @staticmethod
    def component_values(
        metadata: Mapping[str, MaterializationValue],
    ) -> dict[str, MaterializationValue]:
        return {
            str(key): value
            for key, value in metadata.items()
            if str(key) != "extension"
        }


class SourceStemAuthority(MostDerivedContextStrategyMixin[SourceStemAuthoritySelection]):
    """Resolve the stream/materialization source stem for ROI path ownership."""

    authority_key_axis: ClassVar[str] = "authority_key"
    __registry_key__ = authority_key_axis
    __skip_if_no_key__ = True

    authority_key: ClassVar[str | None] = None
    strategy_key_attr: ClassVar[str] = authority_key_axis

    @classmethod
    def from_processing_context(
        cls,
        context: ExecutingContext | None,
    ) -> SourceStemAuthority:
        return cls.for_context(
            SourceStemAuthoritySelection.from_processing_context(context),
            error_subject="source-stem authority selection",
        )

    @classmethod
    def build_for_context(
        cls,
        selection: SourceStemAuthoritySelection,
    ) -> SourceStemAuthority:
        """Build an authority after context selection."""
        del selection
        return cls()

    def required_source_stem(
        self,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        source_stem = SourceStemResolutionPolicy.for_context(
            metadata,
            error_subject="source-stem metadata resolution",
        ).source_stem(self, metadata, filename_identity)
        if source_stem is None:
            raise ValueError(
                "ROI source-stem path policy requires metadata.source_path or "
                "metadata.source_component_metadata."
            )
        return source_stem

    def source_replacement_suffix(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> str | None:
        for source_stem in self.source_replacement_stems(
            path_name,
            metadata,
            reference_source_stem,
            reference_metadata,
        ):
            if path_name.startswith(source_stem):
                return path_name[len(source_stem) :]
        return None

    def source_replacement_stems(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> tuple[str, ...]:
        del path_name, metadata, reference_metadata
        return (reference_source_stem,)

    @abstractmethod
    def source_component_metadata_stem(
        self,
        metadata: SourceComponentMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        """Return the source stem for component-addressed metadata."""


class SourceStemResolutionPolicy(MostDerivedContextStrategyMixin[ImagePayloadMetadata]):
    """Resolve source-stem inputs through MRO precedence over payload metadata."""

    @abstractmethod
    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str | None:
        """Return this source-stem case's projection."""


class MissingSourceStemResolutionPolicy(
    AlwaysMatchesContextMixin[ImagePayloadMetadata],
    SourceStemResolutionPolicy,
):
    """No addressable source identity is present."""

    strategy_key = "missing"

    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str | None:
        del authority, metadata, filename_identity
        return None


class ComponentMetadataSourceStemResolutionPolicy(MissingSourceStemResolutionPolicy):
    """Component metadata is addressable through the selected source-stem authority."""

    strategy_key = "component_metadata"

    def matches(self, context: ImagePayloadMetadata) -> bool:
        return context.source_provenance.scalar_source_identity.has_component_metadata()

    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str:
        component_metadata = (
            metadata.source_provenance.scalar_source_identity.component_metadata
        )
        if component_metadata is None:
            raise ValueError(
                "Component metadata source-stem policy requires scalar "
                "source_component_metadata."
            )
        return authority.source_component_metadata_stem(
            component_metadata,
            filename_identity,
        )


class SourcePathSourceStemResolutionPolicy(ComponentMetadataSourceStemResolutionPolicy):
    """Source path identity has precedence over component-derived filenames."""

    strategy_key = "source_path"

    def matches(self, context: ImagePayloadMetadata) -> bool:
        return bool(context.source_provenance.scalar_source_identity.path)

    def source_stem(
        self,
        authority: SourceStemAuthority,
        metadata: ImagePayloadMetadata,
        filename_identity: SourceImageIdentity | None,
    ) -> str:
        del authority, filename_identity
        return source_path_identity(
            metadata.source_provenance.scalar_source_identity.path
        ).stem


@dataclass(frozen=True)
class PathOnlySourceStemAuthority(
    AlwaysMatchesContextMixin[SourceStemAuthoritySelection],
    SourceStemAuthority,
):
    """Resolve ROI source stems when no filename parser exists in the context."""

    authority_key = "path_only"

    def source_component_metadata_stem(
        self,
        metadata: SourceComponentMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        del metadata, filename_identity
        raise ValueError(
            "Component-addressed ROI paths require a filename parser in the "
            "materialization context."
        )


@dataclass(frozen=True)
class ParserBackedSourceStemAuthority(PathOnlySourceStemAuthority):
    """Resolve ROI source stems from paths or parser-readable component metadata."""

    authority_key = "parser_backed"
    parser: FilenameParser

    @classmethod
    def matches_context(
        cls,
        context: SourceStemAuthoritySelection,
    ) -> bool:
        return context.has_parser()

    @classmethod
    def build_for_context(
        cls,
        context: SourceStemAuthoritySelection,
    ) -> ParserBackedSourceStemAuthority:
        return cls(parser=context.required_parser())

    def source_replacement_stems(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
        reference_source_stem: str,
        reference_metadata: ImagePayloadMetadata,
    ) -> tuple[str, ...]:
        return (
            *super(ParserBackedSourceStemAuthority, self).source_replacement_stems(
                path_name,
                metadata,
                reference_source_stem,
                reference_metadata,
            ),
            *self.path_component_prefix_stems(path_name, reference_metadata),
        )

    def path_component_prefix_stems(
        self,
        path_name: str,
        metadata: ImagePayloadMetadata,
    ) -> tuple[str, ...]:
        component_metadata = (
            metadata.source_provenance.scalar_source_identity.component_metadata
        )
        if component_metadata is None:
            return ()

        return tuple(
            SourceComponentMetadataStemAuthority(self.parser).stem(
                parsed.wire_mapping()
            )
            for extension in self.path_parse_extensions(metadata)
            for parsed in (self.parser.parse_filename(f"{path_name}{extension}"),)
            if parsed is not None
            and self.parsed_components_match_metadata(parsed, component_metadata)
        )

    def path_parse_extensions(self, metadata: ImagePayloadMetadata) -> tuple[str, ...]:
        source_identity = metadata.source_provenance.scalar_source_identity
        extension = source_identity.filename_extension
        if extension is None:
            extension = source_identity.with_parsed_path_components(
                self.parser
            ).filename_extension
        return () if extension is None else (extension,)

    @staticmethod
    def parsed_components_match_metadata(
        parsed: FilenameParseResult,
        metadata: SourceComponentMetadata,
    ) -> bool:
        return all(
            component.name in metadata
            and ParserBackedSourceStemAuthority.component_values_match(
                parsed_value,
                metadata[component.name],
            )
            for component, parsed_value in parsed.declared_values()
        )

    @staticmethod
    def component_values_match(
        left: MaterializationValue,
        right: MaterializationValue,
    ) -> bool:
        return left == right or str(left) == str(right)

    def source_component_metadata_stem(
        self,
        metadata: SourceComponentMetadata,
        filename_identity: SourceImageIdentity | None = None,
    ) -> str:
        if filename_identity is not None:
            metadata = (
                SourceImageIdentity(
                    component_metadata=metadata,
                )
                .with_missing_from(filename_identity)
                .component_metadata
            )
            if metadata is None:
                raise RuntimeError(
                    "Filename identity resolution lost source component metadata."
                )
        return SourceComponentMetadataStemAuthority(self.parser).stem(
            metadata,
        )

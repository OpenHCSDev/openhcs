"""Python document for one OpenHCS pipeline: its config and steps."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace

import openhcs.serialization.pycodify_formatters
from openhcs.core.config.pipeline_config import PipelineConfig
from openhcs.core.callable.function_step_transport import (
    FunctionStepTransportAuthority,
    PipelineStepsDocument,
)


@dataclass(frozen=True, slots=True, kw_only=True)
class PipelineDocument(PipelineStepsDocument):
    """Normalized public configuration and steps for one pipeline.

    A file that assigns only the steps is a pipeline with the default config.
    """

    pipeline_config: PipelineConfig = field(default_factory=PipelineConfig)
    source_text: str | None = field(default=None, init=False)

    def read_from(self, source_text: str | None) -> PipelineDocument:
        """Return this document carrying the source text it was read from."""

        document = replace(self)
        object.__setattr__(document, "source_text", source_text)
        return document

    def for_document_execution_source(self, owner: type[PipelineDocumentCodec]) -> str:
        """Handle document presence for PipelineDocumentCodec.execution_source."""
        if self.source_text is not None:
            return self.source_text
        return owner.render(self)


class PipelineDocumentCodec:
    """Validate, parse, and render the pipeline Python document."""

    HEADER = "# OpenHCS pipeline"

    @classmethod
    def from_values(
        cls,
        *,
        pipeline_config: PipelineConfig,
        pipeline_steps: Sequence[FunctionStep],
    ) -> PipelineDocument:
        """Build a document from typed values and normalize its steps."""

        if not isinstance(pipeline_config, PipelineConfig):
            raise TypeError(
                "pipeline_config must be a PipelineConfig, "
                f"got {type(pipeline_config).__name__}."
            )
        return PipelineDocument(
            pipeline_config=pipeline_config,
            pipeline_steps=FunctionStepTransportAuthority.normalized_steps(
                list(pipeline_steps)
            ),
        )

    @classmethod
    def from_namespace(
        cls,
        namespace: Mapping[str, object],
    ) -> PipelineDocument:
        """Read the public assignments from an executed namespace."""

        return cls._validated(PipelineDocument.from_namespace(namespace))

    @classmethod
    def from_source(cls, source: str) -> PipelineDocument:
        """Execute Python source and read its pipeline assignments."""

        return cls._validated(PipelineDocument.from_source(source)).read_from(source)

    @classmethod
    def _validated(cls, document: PipelineDocument) -> PipelineDocument:
        if type(document.pipeline_steps) is not list:
            raise TypeError(
                "pipeline_steps must be a list[FunctionStep], "
                f"got {type(document.pipeline_steps).__name__}."
            )
        return cls.from_values(
            pipeline_config=document.pipeline_config,
            pipeline_steps=document.pipeline_steps,
        )

    @classmethod
    def execution_source(cls, document: PipelineDocument) -> str:
        """Return the source it was read from, otherwise freshly rendered source."""

        return document.for_document_execution_source(cls)

    @classmethod
    def render(
        cls,
        document: PipelineDocument,
        *,
        clean_mode: bool = True,
    ) -> str:
        """Render a validated pipeline document as reviewable Python source."""


        return cls.from_values(
            pipeline_config=document.pipeline_config,
            pipeline_steps=document.pipeline_steps,
        ).to_source(header=cls.HEADER, clean_mode=clean_mode)

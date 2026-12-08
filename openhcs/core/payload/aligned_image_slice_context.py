from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, ClassVar

from openhcs.core.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis


@dataclass(frozen=True)
class AlignedImageSliceContext:
    """Declared semantic context for one aligned image output slice."""

    MAIN_FLOW_OUTPUT_KIND: ClassVar[str] = "main"
    ANONYMOUS_MAIN_FLOW_OUTPUT_KEY: ClassVar[str] = "main"

    output_kind: str
    output_key: str
    projection_key: str
    artifact_kind: str | None = None

    @property
    def persisted_source_alias(self) -> str | None:
        """Expose a declared artifact name, preserving anonymous main flow."""
        return self.output_key if self.artifact_kind is not None else None

    @classmethod
    def main_flow(
        cls,
        output_key: str,
        *,
        projection_key: str | None = None,
        artifact_kind: str | None = None,
    ) -> AlignedImageSliceContext:
        """Return declared context for one main-flow output surface."""
        return cls(
            output_kind=cls.MAIN_FLOW_OUTPUT_KIND,
            output_key=output_key,
            projection_key=(
                cls.MAIN_FLOW_OUTPUT_KIND if projection_key is None else projection_key
            ),
            artifact_kind=artifact_kind,
        )

    @classmethod
    def independent_main_flow(
        cls,
        output_key: str,
        *,
        artifact_kind: str | None = None,
    ) -> AlignedImageSliceContext:
        """Return a named output that owns an independent viewer projection."""

        return cls.main_flow(
            output_key,
            projection_key=output_key,
            artifact_kind=artifact_kind,
        )

    @classmethod
    def main_flow_for_artifact_specs(
        cls,
        specs: Sequence[ArtifactSpec],
    ) -> tuple[AlignedImageSliceContext, ...]:
        """Return safe pre-compilation contexts for exact output declarations."""

        declared = tuple(specs)
        return tuple(
            cls.main_flow(
                output_key=spec.name,
                projection_key=(
                    cls.MAIN_FLOW_OUTPUT_KIND if len(declared) == 1 else spec.name
                ),
                artifact_kind=spec.artifact_type.value,
            )
            for spec in declared
        )

    @classmethod
    def main_flow_for_output_plans(
        cls,
        plans: Sequence[ArtifactOutputPlan],
    ) -> tuple[AlignedImageSliceContext, ...]:
        """Project compiled output coordinates into stable producer identities."""

        compiled = tuple(plans)
        if any(False for plan in compiled):
            raise TypeError(
                "Main-flow output projection requires ArtifactOutputPlan values."
            )
        share_projection = len(compiled) == 1 or all(
            left.is_component_coordinate_disjoint_from(right)
            for index, left in enumerate(compiled)
            for right in compiled[index + 1 :]
        )
        return tuple(
            cls.main_flow(
                output_key=plan.name,
                projection_key=(
                    cls.MAIN_FLOW_OUTPUT_KIND if share_projection else plan.name
                ),
                artifact_kind=plan.artifact_type.value,
            )
            for plan in compiled
        )

    @classmethod
    def anonymous_main_flow(cls) -> AlignedImageSliceContext:
        """Return context for ordinary unnamed main-flow output."""
        return cls.main_flow(cls.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY)

    def require_named_context(self, message: str) -> None:
        if (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == self.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY
            and self.artifact_kind is None
        ):
            raise ValueError(message)

    def qualify_output_identity(
        self,
        output_identity: Any,
        passthrough_identity: Any,
    ) -> Any:
        if (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == self.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY
            and self.artifact_kind is None
        ):
            return passthrough_identity
        return output_identity.with_filename_qualifier(self.output_key)

    @classmethod
    def all_anonymous_main_flow_contexts(
        cls, contexts: Sequence[AlignedImageSliceContext]
    ) -> bool:
        return all(
            context
            == cls(
                output_kind=cls.MAIN_FLOW_OUTPUT_KIND,
                output_key=cls.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY,
                projection_key=context.projection_key,
                artifact_kind=None,
            )
            for context in contexts
        )

    def contextualize_image_payload(
        self, payload: RuntimeArrayData
    ) -> RuntimeArrayData:
        """Attach this named main-flow identity to an image payload."""

        if (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == self.ANONYMOUS_MAIN_FLOW_OUTPUT_KEY
            and self.artifact_kind is None
        ):
            return payload
        metadata = payload.metadata
        return metadata.with_source_provenance(
            metadata.source_provenance.with_derived_source_image_names(
                (self.output_key,)
            )
        ).payload_with(
            payload.data,
            payload.mask,
        )

    def matches_artifact_ref(self, artifact_ref: ArtifactSpecRef) -> bool:
        """Return whether this context carries one exact compiled artifact ref."""

        if not isinstance(artifact_ref, ArtifactSpecRef):
            raise TypeError(
                "Aligned image context lookup requires ArtifactSpecRef, got "
                f"{type(artifact_ref).__name__}."
            )
        return (
            self.output_kind == self.MAIN_FLOW_OUTPUT_KIND
            and self.output_key == artifact_ref.name
            and self.artifact_kind == artifact_ref.artifact_type.value
        )

    def __post_init__(self) -> None:
        if not self.output_kind:
            raise ValueError("AlignedImageSliceContext.output_kind cannot be empty.")
        if not self.output_key:
            raise ValueError("AlignedImageSliceContext.output_key cannot be empty.")
        if not self.projection_key:
            raise ValueError("AlignedImageSliceContext.projection_key cannot be empty.")


@dataclass(kw_only=True)
class PlaneSliceStackFields:
    """Shared plane-split slice bundle fields (slices, plane_axis, memory_type)."""

    slices: tuple[Any, ...]
    plane_axis: type[RuntimePlaneAxis]
    memory_type: str

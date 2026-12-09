"""Typed CellProfiler invocation records and execution-mode utilities."""

from __future__ import annotations
from openhcs.core.callable.runtime_adapter_request import RuntimeAdapterRequest
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis

from dataclasses import dataclass
from typing import ClassVar


from openhcs.core.axes.alias_property import AliasProperty
from openhcs.core.equivalence.keys import RuntimeMeasurementSourcePair
from openhcs.core.callable.function_patterns import InvocationArtifactInputEdgePlan
from openhcs.core.callable.runtime_adapters import RuntimeImageExecutionContext
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.common_runtime_value import CommonRuntimeValue
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.core.payload.runtime_image_values import as_runtime_value


class CellProfilerSourceIdentityMixin(RuntimeImageExecutionContext):
    """Shared source-image identity behavior for CellProfiler runtime records."""

    SOURCE_ALIASES_FIELD_NAME: ClassVar[str]

    source_aliases: tuple[str, ...]
    payload: RuntimeCallableArgument

    @property
    def has_source_identity(self) -> bool:
        """Return whether this record names a CellProfiler source-image surface."""
        return self.source_image_name is not None or bool(self.source_aliases)

    def source_image_pairs(self) -> tuple[CellProfilerSourceImagePair, ...]:
        """Return ordered pairwise source invocations for composed image payloads."""
        return tuple(
            CellProfilerSourceImagePair.from_parts(
                first_index=first_index,
                second_index=second_index,
                first_name=first_name,
                second_name=second_name,
            )
            for first_index, first_name in enumerate(self.source_aliases)
            for second_index, second_name in enumerate(self.source_aliases)
            if first_index < second_index
        )

    @property
    def source_surface_count(self) -> int:
        """Return how many CellProfiler source-image surfaces this record names."""
        if len(self.source_aliases) > 1:
            return len(self.source_aliases)
        if self.source_image_name is not None or self.source_aliases:
            return 1
        return 0

    def validate_source_identity(self) -> None:
        """Validate source alias declarations without module-level helper escape."""
        if not isinstance(self.source_aliases, tuple):
            raise TypeError(
                f"{self.SOURCE_ALIASES_FIELD_NAME} must be a tuple, "
                f"got {type(self.source_aliases).__name__}."
            )
        invalid = tuple(
            type(alias).__name__
            for alias in self.source_aliases
            if not isinstance(alias, str)
        )
        if invalid:
            raise TypeError(
                f"{self.SOURCE_ALIASES_FIELD_NAME} must contain str values, "
                f"got {invalid!r}."
            )

    def consumed_input_value(
        self,
        edge: InvocationArtifactInputEdgePlan,
        request: RuntimeAdapterRequest,
    ) -> RuntimeCallableArgument | None:
        """Return an actual callable input when this record owns its binding."""

        return None

    @classmethod
    def shared_source_image_name(
        cls,
        sources: tuple[CellProfilerSourceIdentityMixin, ...],
    ) -> str | None:
        """Return table-level source identity only when all sources share one."""
        return CommonRuntimeValue.from_values(
            source.source_image_name for source in sources
        ).single

    @classmethod
    def shared_source_payload(
        cls,
        sources: tuple[CellProfilerSourceIdentityMixin, ...],
    ) -> RuntimeCallableArgument | None:
        """Return a table-level source payload only for one shared provenance."""
        if not sources:
            return None
        provenances = tuple(
            source.payload.metadata.source_provenance.equality_identity
            for source in sources
        )
        return CommonRuntimeValue.from_values(provenances).for_from_values_provenances_shared_source_payload(sources)

    @classmethod
    def composed_source_metadata(
        cls,
        sources: tuple[CellProfilerSourceIdentityMixin, ...],
        *,
        mode: type[RuntimePlaneAxis] | None = None,
    ) -> ImagePayloadMetadata | None:
        """Return source metadata composed in runtime source order."""
        if not sources:
            return None
        if mode is None:
            mode = cls.source_metadata_composition_mode(sources)
        scalar_sources = tuple(
            provenance
            for source in sources
            for provenance in cls.source_provenances(source.payload)
        )
        if not scalar_sources:
            raise ValueError("Image metadata composition payloads cannot be empty.")
        provenances = tuple(
            (
                provenance.for_source_plane(0)
                if provenance.source_plane_count == 1
                else provenance
            )
            for provenance in scalar_sources
        )
        if not any(provenance.has_values for provenance in provenances):
            return ImagePayloadMetadata(plane_axis=mode)
        provenance = mode.compose_provenance(
            provenances, scalar_sources=scalar_sources
        )
        return cls.metadata_for_source_provenance(provenance, mode=mode)

    @staticmethod
    def metadata_for_source_provenance(
        provenance: SourceImageProvenance,
        *,
        mode: type[RuntimePlaneAxis],
    ) -> ImagePayloadMetadata:
        """Carry a composed source axis without projecting its image pixels."""
        return ImagePayloadMetadata(
            source_provenance=provenance,
            plane_axis=mode,
        )

    @classmethod
    def aligned_source_metadata(
        cls,
        sources: tuple[CellProfilerSourceIdentityMixin, ...],
    ) -> ImagePayloadMetadata:
        """Compose measured images as contributors on their shared slice axis.

        Source aliases distinguish images, not runtime slices. Each image's
        nominal source roster supplies one entry per local slice; composition
        retains all images at that slice instead of appending image axes.
        """
        if not sources:
            raise ValueError("Aligned measurement metadata requires source images.")
        source_axes = tuple(cls.source_provenances(source.payload) for source in sources)
        planes = tuple(
            SourceImageProvenance.bundle(
                tuple(source.with_runtime_planes_as_contributors() for source in plane)
            ).with_runtime_planes_as_contributors()
            for plane in zip(*source_axes, strict=True)
        )
        if not planes:
            raise ValueError("Aligned measurement source axes cannot be empty.")
        provenance = (
            SourceImageProvenance.stack(planes)
            if any(plane.has_values for plane in planes)
            else SourceImageProvenance()
        )
        return cls.metadata_for_source_provenance(
            provenance,
            mode=RuntimeSlicePlaneAxis,
        )

    @classmethod
    def source_provenances(
        cls, payload: RuntimeCallableArgument
    ) -> tuple[SourceImageProvenance, ...]:
        """Read the declared runtime source roster without projecting image pixels."""
        return as_runtime_value(payload).slice_source_provenances()

    @classmethod
    def source_metadata_composition_mode(
        cls,
        sources: tuple[CellProfilerSourceIdentityMixin, ...],
    ) -> type[RuntimePlaneAxis]:
        """Return the source-axis topology owned by this source class."""
        del sources
        return RuntimeSlicePlaneAxis


@dataclass(frozen=True, slots=True)
class CellProfilerSourceImageEndpoint:
    """One source image endpoint inside an ordered CellProfiler source pair."""

    index: int
    display_name: str

    name = AliasProperty("display_name")


@dataclass(frozen=True, slots=True)
class CellProfilerSourceImagePair:
    """Ordered pair of source-image endpoints inside a composed CP payload."""

    first: CellProfilerSourceImageEndpoint
    second: CellProfilerSourceImageEndpoint
    runtime_pair: RuntimeMeasurementSourcePair

    @classmethod
    def from_source_identity(
        cls,
        source_image_name: str | None,
        source_aliases: tuple[str, ...],
    ) -> CellProfilerSourceImagePair | None:
        """Return the primary source pair implied by source identity fields."""
        del source_image_name
        match source_aliases:
            case (first_name, second_name):
                return cls.from_parts(
                    first_index=0,
                    second_index=1,
                    first_name=first_name,
                    second_name=second_name,
                )
            case _:
                return None

    @classmethod
    def from_parts(
        cls,
        *,
        first_index: int,
        second_index: int,
        first_name: str,
        second_name: str,
    ) -> CellProfilerSourceImagePair:
        """Build a source pair from endpoint indexes and display names."""
        return cls(
            first=CellProfilerSourceImageEndpoint(first_index, first_name),
            second=CellProfilerSourceImageEndpoint(second_index, second_name),
            runtime_pair=RuntimeMeasurementSourcePair(first_name, second_name),
        )

    @property
    def source_image_name(self) -> str:
        """Return CellProfiler's table-level source identity for this pair."""
        return RuntimeMeasurementSourcePair.source_pair_name(
            self.first.display_name,
            self.second.display_name,
        )

    def invocation_kwargs(
        self,
        *,
        first_channel_kwarg: str,
        second_channel_kwarg: str,
    ) -> dict[str, int]:
        """Lower this source-pair invocation to CellProfiler channel kwargs."""
        return {
            first_channel_kwarg: self.first.index,
            second_channel_kwarg: self.second.index,
        }

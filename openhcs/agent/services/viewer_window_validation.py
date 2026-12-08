from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from itertools import product
from typing import ClassVar, Generic, TypeVar

from metaclass_registry import AutoRegisterMeta
from python_introspect import JsonObject, JsonValue

from formbridge.contracts import AgentError, AgentWarning
from openhcs.agent.dto.common import SCHEMA_VERSION
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.agent.dto.viewer import (
    ViewerWindowLayerState,
    ViewerWindowLayerValidationSummary,
    ViewerWindowStateResult,
    ViewerWindowValidationCounters,
    ViewerWindowValidationErrorContext,
    ViewerWindowValidationPolicy,
    ViewerWindowValidationRequest,
    ViewerWindowValidationSummaryResult,
)
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentValueParser,
)
from openhcs.runtime.viewer.viewer_component_system import (
    ComponentValues,
    ViewerLayerAxisProjection,
)
from openhcs.runtime.viewer.viewer_protocol import ViewerPayloadSummary

ValidationWarningContextT = TypeVar("ValidationWarningContextT")


ComponentIndex = tuple[int, ...]


ComponentIndexSet = set[ComponentIndex]


@dataclass(frozen=True, slots=True)
class ViewerPayloadComponentProjection:
    """Viewer payload component values prepared for axis-coordinate projection."""

    components: Mapping[str, ComponentValue]
    aggregate_values: Mapping[str, tuple[ComponentValue, ...]]

    @classmethod
    def from_summary(
        cls,
        payload_summary: ViewerPayloadSummary,
    ) -> ViewerPayloadComponentProjection:
        return cls(
            components=payload_summary.coordinate_components(),
            aggregate_values=payload_summary.aggregate_values,
        )

    def projected_values(self, component: str) -> tuple[ComponentValue, ...]:
        if component in self.aggregate_values:
            return self.aggregate_values[component]
        if component not in self.components:
            raise ValueError(
                f"Viewer payload summary missing stack component {component!r}."
            )
        return (self.components[component],)

    def coordinate_components(
        self,
        *,
        projected_axis_components: Sequence[str],
        coordinate_values: Sequence[ComponentValue],
    ) -> dict[str, ComponentValue]:
        return {
            **self.components,
            **dict(
                zip(
                    projected_axis_components,
                    coordinate_values,
                    strict=True,
                )
            ),
        }


@dataclass(frozen=True, slots=True)
class ViewerLayerPayloadCoordinateSet:
    """Payload coordinates projected through the shared viewer-axis projection."""

    indices: tuple[ComponentIndex, ...]
    invalid_payload_count: int

    @property
    def unique_indices(self) -> ComponentIndexSet:
        return set(self.indices)

    @property
    def duplicate_count(self) -> int:
        return len(self.indices) - len(self.unique_indices)

    @classmethod
    def from_layer_projection(
        cls,
        *,
        projection: ViewerLayerAxisProjection,
        payload_summaries: Sequence[ViewerPayloadSummary],
    ) -> ViewerLayerPayloadCoordinateSet:
        indices: list[ComponentIndex] = []
        invalid_payload_count = 0
        for payload_summary in payload_summaries:
            try:
                indices.extend(cls._payload_indices(projection, payload_summary))
            except (TypeError, ValueError):
                invalid_payload_count += 1
        return cls(
            indices=tuple(indices),
            invalid_payload_count=invalid_payload_count,
        )

    @classmethod
    def _payload_indices(
        cls,
        projection: ViewerLayerAxisProjection,
        payload_summary: JsonObject,
    ) -> tuple[ComponentIndex, ...]:
        payload_projection = ViewerPayloadComponentProjection.from_summary(
            payload_summary
        )
        return tuple(
            projection.coordinate_index(
                payload_projection.coordinate_components(
                    projected_axis_components=projection.projected_axis_components,
                    coordinate_values=coordinate_values,
                ),
                context="viewer payload summary",
            )
            for coordinate_values in cls._payload_coordinates(
                projection.projected_axis_components,
                payload_projection,
            )
        )

    @staticmethod
    def _payload_coordinates(
        projected_axis_components: Sequence[str],
        payload_projection: ViewerPayloadComponentProjection,
    ) -> tuple[tuple[ComponentValue, ...], ...]:
        projected_values = tuple(
            payload_projection.projected_values(component)
            for component in projected_axis_components
        )
        return tuple(product(*projected_values))


@dataclass(frozen=True, slots=True)
class ViewerLayerValidationProjection:
    """Viewer-state layer axes converted into the common projection contract."""

    projection: ViewerLayerAxisProjection

    @property
    def viewer_coordinate_count(self) -> int:
        if not self.projection.projected_axis_components:
            return 1
        count = 1
        for axis_size in self.projection.axis_shape():
            count *= axis_size
        return count

    @property
    def expected_indices(self) -> ComponentIndexSet:
        return self.projection.expected_indices()

    @classmethod
    def from_layer(
        cls,
        layer: ViewerWindowLayerState,
    ) -> ViewerLayerValidationProjection:
        return cls(
            projection=ViewerLayerAxisProjection(
                projected_axis_components=layer.stack_axes,
                component_values=cls._component_values(
                    layer.axis_component_values,
                    layer.stack_axes,
                    context="viewer layer axis domains",
                ),
                routed_component_values=cls._component_values(
                    layer.routed_component_values,
                    layer.stack_axes,
                    context="viewer layer routed domains",
                ),
                routed_component_coordinates=layer.routed_component_coordinates,
                axis_offsets=layer.axis_offsets,
            )
        )

    @staticmethod
    def _component_values(
        payload: Mapping[str, JsonValue],
        components: Sequence[str],
        *,
        context: str,
    ) -> ComponentValues:
        component_values: ComponentValues = {}
        for component in components:
            if component not in payload:
                raise ValueError(f"{context} missing component {component!r}.")
            values = payload[component]
            if isinstance(values, str) or not isinstance(values, Sequence):
                raise TypeError(
                    f"{context} component {component!r} must be a sequence."
                )
            if not values:
                raise ValueError(f"{context} component {component!r} is empty.")
            component_values[component] = [
                ViewerComponentValueParser.parse(
                    value,
                    context=f"{context} component {component!r}",
                )
                for value in values
            ]
        return component_values


@dataclass(frozen=True, slots=True)
class ViewerLayerCoordinateCoverage:
    """Concrete stack-coordinate coverage for one viewer layer."""

    viewer_coordinate_count: int
    expected_coordinate_count: int
    payload_coordinate_count: int
    missing_payload_coordinate_count: int
    duplicate_payload_coordinate_count: int
    payload_without_coordinate_count: int

    @property
    def coordinate_gap_count(self) -> int:
        if self.viewer_coordinate_count <= self.expected_coordinate_count:
            return 0
        return self.viewer_coordinate_count - self.expected_coordinate_count

    @property
    def valid(self) -> bool:
        return (
            self.missing_payload_coordinate_count == 0
            and self.duplicate_payload_coordinate_count == 0
            and self.payload_without_coordinate_count == 0
        )

    @classmethod
    def from_layer(
        cls,
        layer: ViewerWindowLayerState,
    ) -> ViewerLayerCoordinateCoverage:
        projection = ViewerLayerValidationProjection.from_layer(layer)
        expected_indices = projection.expected_indices
        payload_coordinates = ViewerLayerPayloadCoordinateSet.from_layer_projection(
            projection=projection.projection,
            payload_summaries=layer.payload_summaries,
        )
        return cls(
            viewer_coordinate_count=projection.viewer_coordinate_count,
            expected_coordinate_count=len(expected_indices),
            payload_coordinate_count=len(payload_coordinates.unique_indices),
            missing_payload_coordinate_count=len(
                expected_indices - payload_coordinates.unique_indices
            ),
            duplicate_payload_coordinate_count=payload_coordinates.duplicate_count,
            payload_without_coordinate_count=(
                payload_coordinates.invalid_payload_count
            ),
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowValidationTotals(ViewerWindowValidationCounters):
    """Aggregate validation counters for a viewer state."""

    mounted_layer_count: int = 0
    pending_update_count: int = 0

    @classmethod
    def from_state_and_layers(
        cls,
        *,
        state: ViewerWindowStateResult,
        layer_summaries: Sequence[ViewerWindowLayerValidationSummary],
    ) -> ViewerWindowValidationTotals:
        return cls(
            mounted_layer_count=sum(1 for layer in state.layers if layer.mounted),
            pending_update_count=sum(
                1 for layer in state.layers if layer.pending_update
            ),
            payload_count=sum(layer.payload_count for layer in layer_summaries),
            nonzero_payload_count=sum(
                layer.nonzero_payload_count for layer in layer_summaries
            ),
            zero_payload_count=sum(
                layer.zero_payload_count for layer in layer_summaries
            ),
            missing_nonzero_count=sum(
                layer.missing_nonzero_count for layer in layer_summaries
            ),
            missing_payload_coordinate_count=sum(
                layer.missing_payload_coordinate_count for layer in layer_summaries
            ),
            duplicate_payload_coordinate_count=sum(
                layer.duplicate_payload_coordinate_count for layer in layer_summaries
            ),
            payload_without_coordinate_count=sum(
                layer.payload_without_coordinate_count for layer in layer_summaries
            ),
        )


class ViewerWindowValidationAuthority:
    """Build validation DTOs from observed viewer state."""

    @classmethod
    def validation_summary(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        request: ViewerWindowValidationRequest,
        state: ViewerWindowStateResult,
    ) -> ViewerWindowValidationSummaryResult:
        if not state.observed:
            if state.errors:
                error = state.errors[0]
            else:
                error = AgentError(
                    code="viewer_window_state_unobserved",
                    message="Viewer window state was not observed.",
                )
            return ViewerWindowValidationSummaryResult.from_error_context(
                ViewerWindowValidationErrorContext(
                    connection=connection,
                    error=error,
                    validation_policy=request.validation_policy,
                )
            )

        validation_context = ViewerWindowValidationWarningContext(
            validation_policy=request.validation_policy,
            observed_layer_count=state.layer_count,
            active_dimension_label_route=state.active_dimension_label_route,
            layer_route_keys=tuple(layer.route_key for layer in state.layers),
        )
        layer_summaries = tuple(
            cls.layer_validation_summary(
                layer,
                validation_context=validation_context,
            )
            for layer in state.layers
        )
        totals = ViewerWindowValidationTotals.from_state_and_layers(
            state=state,
            layer_summaries=layer_summaries,
        )
        layer_count_matches = (
            request.for_request_validation_summary(state)
        )
        return ViewerWindowValidationSummaryResult(
            schema_version=SCHEMA_VERSION,
            connection=connection,
            valid=(
                layer_count_matches
                and validation_context.active_dimension_label_route_valid
                and all(layer.valid for layer in layer_summaries)
            ),
            warnings=cls.validation_warnings(
                validation_context=validation_context,
                layer_summaries=layer_summaries,
            ),
            observed=True,
            viewer=state.viewer,
            layer_count=state.layer_count,
            mounted_layer_count=totals.mounted_layer_count,
            pending_update_count=totals.pending_update_count,
            active_dimension_label_route=state.active_dimension_label_route,
            active_dimension_label_route_valid=(
                validation_context.active_dimension_label_route_valid
            ),
            payload_count=totals.payload_count,
            nonzero_payload_count=totals.nonzero_payload_count,
            zero_payload_count=totals.zero_payload_count,
            missing_nonzero_count=totals.missing_nonzero_count,
            missing_payload_coordinate_count=(totals.missing_payload_coordinate_count),
            duplicate_payload_coordinate_count=(
                totals.duplicate_payload_coordinate_count
            ),
            payload_without_coordinate_count=totals.payload_without_coordinate_count,
            validation_policy=request.validation_policy,
            layer_summaries=layer_summaries,
            state=state if request.include_state else None,
        )

    @classmethod
    def validation_warnings(
        cls,
        *,
        validation_context: ViewerWindowValidationWarningContext,
        layer_summaries: Sequence[ViewerWindowLayerValidationSummary],
    ) -> tuple[AgentWarning, ...]:
        warnings: list[AgentWarning] = []
        warnings.extend(ViewerWindowValidationWarningRule.warnings(validation_context))
        for layer in layer_summaries:
            warnings.extend(
                cls.layer_validation_warnings(
                    layer=layer,
                    validation_context=validation_context,
                )
            )
        return tuple(warnings)

    @classmethod
    def layer_validation_warnings(
        cls,
        *,
        layer: ViewerWindowLayerValidationSummary,
        validation_context: ViewerValidationPolicyCarrier,
    ) -> tuple[AgentWarning, ...]:
        return ViewerLayerValidationWarningRule.warnings(
            ViewerLayerValidationWarningContext(
                validation_policy=validation_context.validation_policy,
                layer=layer,
            )
        )

    @classmethod
    def layer_validation_summary(
        cls,
        layer: ViewerWindowLayerState,
        *,
        validation_context: ViewerValidationPolicyCarrier,
    ) -> ViewerWindowLayerValidationSummary:
        validation_policy = validation_context.validation_policy
        payload_count = len(layer.payload_summaries)
        nonzero_payload_count = 0
        zero_payload_count = 0
        missing_nonzero_count = 0
        for payload_summary in layer.payload_summaries:
            nonzero_count = payload_summary.known_nonzero_count
            if nonzero_count is None:
                missing_nonzero_count += 1
            elif nonzero_count > 0:
                nonzero_payload_count += 1
            else:
                zero_payload_count += 1

        missing_required_axis_labels = tuple(
            axis_label
            for axis_label in validation_policy.required_axis_labels
            if axis_label not in layer.axis_labels
        )
        component_labels = cls.component_labels(layer)
        missing_required_component_labels = tuple(
            component_label
            for component_label in validation_policy.required_component_labels
            if component_label not in component_labels
        )
        axis_labels_present_as_components = tuple(
            axis_label
            for axis_label in missing_required_axis_labels
            if axis_label in component_labels
        )
        coordinate_coverage = ViewerLayerCoordinateCoverage.from_layer(layer)
        nonzero_valid = not validation_policy.require_nonzero_payloads or (
            payload_count > 0 and zero_payload_count == 0 and missing_nonzero_count == 0
        )
        valid = (
            layer.mounted
            and not layer.pending_update
            and not missing_required_axis_labels
            and not missing_required_component_labels
            and nonzero_valid
            and coordinate_coverage.valid
        )
        return ViewerWindowLayerValidationSummary(
            route_key=layer.route_key,
            title=layer.title,
            mounted=layer.mounted,
            item_count=layer.item_count,
            payload_count=payload_count,
            nonzero_payload_count=nonzero_payload_count,
            zero_payload_count=zero_payload_count,
            missing_nonzero_count=missing_nonzero_count,
            coordinate_gap_count=coordinate_coverage.coordinate_gap_count,
            expected_coordinate_count=coordinate_coverage.expected_coordinate_count,
            routed_coordinate_count=coordinate_coverage.expected_coordinate_count,
            payload_coordinate_count=coordinate_coverage.payload_coordinate_count,
            missing_payload_coordinate_count=(
                coordinate_coverage.missing_payload_coordinate_count
            ),
            duplicate_payload_coordinate_count=(
                coordinate_coverage.duplicate_payload_coordinate_count
            ),
            payload_without_coordinate_count=(
                coordinate_coverage.payload_without_coordinate_count
            ),
            axis_labels=layer.axis_labels,
            stack_axes=layer.stack_axes,
            missing_required_axis_labels=missing_required_axis_labels,
            component_labels=component_labels,
            missing_required_component_labels=missing_required_component_labels,
            axis_labels_present_as_components=axis_labels_present_as_components,
            pending_update=layer.pending_update,
            valid=valid,
        )

    @staticmethod
    def component_labels(layer: ViewerWindowLayerState) -> tuple[str, ...]:
        component_labels: set[str] = set(layer.axis_component_values.keys())
        component_labels.update(layer.routed_component_values.keys())
        for component_values in layer.component_values:
            component_labels.update(
                str(component) for component in component_values.keys()
            )
        for payload_summary in layer.payload_summaries:
            component_labels.update(payload_summary.component_labels)
            component_labels.update(payload_summary.aggregate_values)
        return tuple(sorted(component_labels))


class ViewerValidationWarningCode:
    """Warning codes emitted by viewer state validation."""

    LAYER_COUNT_MISMATCH = "viewer_layer_count_mismatch"
    ACTIVE_DIMENSION_LABEL_ROUTE_MISSING = "viewer_active_dimension_label_route_missing"
    LAYER_UNMOUNTED = "viewer_layer_unmounted"
    LAYER_PENDING_UPDATE = "viewer_layer_pending_update"
    REQUIRED_AXIS_LABELS_MISSING = "viewer_required_axis_labels_missing"
    REQUIRED_COMPONENT_LABELS_MISSING = "viewer_required_component_labels_missing"
    PAYLOAD_NONZERO_METADATA_MISSING = "viewer_payload_nonzero_metadata_missing"
    PAYLOADS_ZERO = "viewer_payloads_zero"
    COORDINATE_GAPS = "viewer_layer_coordinate_gaps"
    PAYLOAD_COORDINATES_MISSING = "viewer_payload_coordinates_missing"
    PAYLOAD_COORDINATES_DUPLICATE = "viewer_payload_coordinates_duplicate"
    PAYLOADS_WITHOUT_COORDINATES = "viewer_payloads_without_coordinates"


@dataclass(frozen=True, kw_only=True)
class ViewerValidationPolicyCarrier:
    """Shared validation policy carrier for viewer validation projections."""

    validation_policy: ViewerWindowValidationPolicy


@dataclass(frozen=True, slots=True)
class ViewerExpectedLayerCountEvidence:
    """Expected/observed layer-count comparison owned by one nominal record."""

    expected_layer_count: int | None
    observed_layer_count: int

    @classmethod
    def from_context(
        cls,
        context: ViewerWindowValidationWarningContext,
    ) -> ViewerExpectedLayerCountEvidence:
        return cls.classified(
            expected_layer_count=context.validation_policy.expected_layer_count,
            observed_layer_count=context.observed_layer_count,
        )

    @property
    def matches(self) -> bool:
        return False

    @classmethod
    def classified(cls, expected_layer_count: int | None, observed_layer_count: int) -> ViewerExpectedLayerCountEvidence:
        return (
            MatchesViewerExpectedLayerCountEvidence(expected_layer_count=expected_layer_count, observed_layer_count=observed_layer_count)
            if expected_layer_count is None or expected_layer_count == observed_layer_count
            else cls(expected_layer_count=expected_layer_count, observed_layer_count=observed_layer_count)
        )

    def when_matches(self, owner: ViewerLayerCountMismatchWarningRule) -> AgentWarning | None:
        """Handle matches branch on ViewerExpectedLayerCountEvidence."""
        return AgentWarning(code=owner.warning_code, message=f'Viewer layer count did not match the expected layer count: expected {self.expected_layer_count}, observed {self.observed_layer_count}.')


@dataclass(frozen=True, slots=True)
class MatchesViewerExpectedLayerCountEvidence(ViewerExpectedLayerCountEvidence):
    """ViewerExpectedLayerCountEvidence subtype where matches holds."""

    @property
    def matches(self) -> bool:
        return True

    def when_matches(self, owner: ViewerLayerCountMismatchWarningRule) -> AgentWarning | None:
        return None


@dataclass(frozen=True, slots=True)
class ViewerWindowValidationWarningContext(ViewerValidationPolicyCarrier):
    """Validation warning facts that apply to the whole viewer window."""

    observed_layer_count: int
    active_dimension_label_route: str | None
    layer_route_keys: tuple[str, ...]

    @property
    def active_dimension_label_route_valid(self) -> bool:
        return (
            self.active_dimension_label_route is None
            or self.active_dimension_label_route in self.layer_route_keys
        )

    def active_dimension_label_warning(
        self, warning_code: str
    ) -> AgentWarning | None:
        if (
            self.active_dimension_label_route is None
            or self.active_dimension_label_route in self.layer_route_keys
        ):
            return None
        return AgentWarning(
            code=warning_code,
            message=(
                "Viewer active dimension-label route "
                f"{self.active_dimension_label_route!r} did not name an "
                "observed layer route."
            ),
        )


@dataclass(frozen=True, slots=True)
class ViewerLayerValidationWarningContext(ViewerValidationPolicyCarrier):
    """Validation warning facts that apply to one projected viewer layer."""

    layer: ViewerWindowLayerValidationSummary

    @property
    def layer_name(self) -> str:
        if self.layer.title is not None:
            return self.layer.title
        return self.layer.route_key


class ViewerValidationWarningRuleBase(ABC, Generic[ValidationWarningContextT]):
    """Shared registry projection for nominal validation warning rules."""

    @classmethod
    def warnings(
        cls: type[ViewerValidationWarningRuleBase[ValidationWarningContextT]],
        context: ValidationWarningContextT,
    ) -> tuple[AgentWarning, ...]:
        warnings: list[AgentWarning] = []
        for rule_type in cls.__registry__.values():
            warning = rule_type().warning(context)
            if warning is not None:
                warnings.append(warning)
        return tuple(warnings)

    @abstractmethod
    def warning(
        self,
        context: ValidationWarningContextT,
    ) -> AgentWarning | None:
        """Return one warning when this rule applies."""


class ViewerWarningCodeBase(ABC):
    """Shared registry-key declaration for viewer validation warning families."""

    __registry_key__ = "warning_code"
    __skip_if_no_key__ = True
    warning_code: ClassVar[str | None] = None


class ViewerWindowValidationWarningRule(
    ViewerWarningCodeBase,
    ViewerValidationWarningRuleBase[ViewerWindowValidationWarningContext],
    metaclass=AutoRegisterMeta,
):
    """Nominal warning rule family for whole-window validation facts."""


class ViewerLayerValidationWarningRule(
    ViewerWarningCodeBase,
    ViewerValidationWarningRuleBase[ViewerLayerValidationWarningContext],
    metaclass=AutoRegisterMeta,
):
    """Nominal warning rule family for per-layer validation facts."""


class ViewerLayerCountMismatchWarningRule(ViewerWindowValidationWarningRule):
    """Warn when the observed layer count violates the requested policy."""

    warning_code = ViewerValidationWarningCode.LAYER_COUNT_MISMATCH

    def warning(
        self,
        context: ViewerWindowValidationWarningContext,
    ) -> AgentWarning | None:
        evidence = ViewerExpectedLayerCountEvidence.from_context(context)
        return evidence.when_matches(self)


class ViewerActiveDimensionLabelRouteMissingWarningRule(
    ViewerWindowValidationWarningRule
):
    """Warn when a declared active dimension-label route is not observed."""

    warning_code = ViewerValidationWarningCode.ACTIVE_DIMENSION_LABEL_ROUTE_MISSING

    def warning(
        self,
        context: ViewerWindowValidationWarningContext,
    ) -> AgentWarning | None:
        return context.active_dimension_label_warning(self.warning_code)


class ViewerLayerUnmountedWarningRule(ViewerLayerValidationWarningRule):
    """Warn when a layer route has no mounted viewer layer."""

    warning_code = ViewerValidationWarningCode.LAYER_UNMOUNTED

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if context.layer.mounted:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=f"Viewer layer {context.layer_name!r} is not mounted.",
        )


class ViewerLayerPendingUpdateWarningRule(ViewerLayerValidationWarningRule):
    """Warn when a layer still has unapplied viewer updates."""

    warning_code = ViewerValidationWarningCode.LAYER_PENDING_UPDATE

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.pending_update:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=f"Viewer layer {context.layer_name!r} still has a pending update.",
        )


class ViewerRequiredAxisLabelsMissingWarningRule(ViewerLayerValidationWarningRule):
    """Warn when a layer is missing policy-required axis labels."""

    warning_code = ViewerValidationWarningCode.REQUIRED_AXIS_LABELS_MISSING

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.missing_required_axis_labels:
            return None
        missing = ", ".join(context.layer.missing_required_axis_labels)
        component_present = ", ".join(context.layer.axis_labels_present_as_components)
        hint = None
        if component_present:
            hint = (
                "These labels are present as component metadata rather than "
                f"mounted axes: {component_present}. Use required_component_labels "
                "when singleton biological components are acceptable."
            )
        return AgentWarning(
            code=self.warning_code,
            message=(
                f"Viewer layer {context.layer_name!r} is missing required axis "
                f"labels: {missing}."
            ),
            hint=hint,
        )


class ViewerRequiredComponentLabelsMissingWarningRule(ViewerLayerValidationWarningRule):
    """Warn when a layer is missing policy-required component labels."""

    warning_code = ViewerValidationWarningCode.REQUIRED_COMPONENT_LABELS_MISSING

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.missing_required_component_labels:
            return None
        missing = ", ".join(context.layer.missing_required_component_labels)
        return AgentWarning(
            code=self.warning_code,
            message=(
                f"Viewer layer {context.layer_name!r} is missing required "
                f"component labels: {missing}."
            ),
        )


class ViewerPayloadCountWarningRule(ViewerLayerValidationWarningRule):
    """Template for nonzero-payload validation warnings driven by layer counts."""

    payload_count_description: ClassVar[str]

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.validation_policy.require_nonzero_payloads:
            return None
        count = self.count(context.layer)
        if not count:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=self.message(context, count),
        )

    @abstractmethod
    def count(self, layer: ViewerWindowLayerValidationSummary) -> int:
        """Return the count that activates this warning."""

    @abstractmethod
    def message(
        self,
        context: ViewerLayerValidationWarningContext,
        count: int,
    ) -> str:
        return (
            f"Viewer layer {context.layer_name!r} has "
            f"{count} {self.payload_count_description}."
        )


class ViewerPayloadNonzeroMetadataMissingWarningRule(ViewerPayloadCountWarningRule):
    """Warn when nonzero validation is enabled but metadata is absent."""

    warning_code = ViewerValidationWarningCode.PAYLOAD_NONZERO_METADATA_MISSING
    payload_count_description = "payload summaries without nonzero_count metadata"

    def count(self, layer: ViewerWindowLayerValidationSummary) -> int:
        return layer.missing_nonzero_count


class ViewerPayloadsZeroWarningRule(ViewerPayloadCountWarningRule):
    """Warn when nonzero validation is enabled and payload summaries are empty."""

    warning_code = ViewerValidationWarningCode.PAYLOADS_ZERO
    payload_count_description = "empty payload summaries"

    def count(self, layer: ViewerWindowLayerValidationSummary) -> int:
        return layer.zero_payload_count


class ViewerCoordinateGapsWarningRule(ViewerLayerValidationWarningRule):
    """Warn when the viewer coordinate domain has unrouted positions."""

    warning_code = ViewerValidationWarningCode.COORDINATE_GAPS

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.coordinate_gap_count:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=(
                f"Viewer layer {context.layer_name!r} has "
                f"{context.layer.coordinate_gap_count} viewer coordinate "
                "position(s) with no routed payload."
            ),
        )


class ViewerPayloadCoordinatesMissingWarningRule(ViewerLayerValidationWarningRule):
    """Warn when routed payload coordinates are absent from a layer."""

    warning_code = ViewerValidationWarningCode.PAYLOAD_COORDINATES_MISSING

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.missing_payload_coordinate_count:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=(
                f"Viewer layer {context.layer_name!r} is missing "
                f"{context.layer.missing_payload_coordinate_count} routed "
                "payload coordinate(s)."
            ),
        )


class ViewerPayloadCoordinatesDuplicateWarningRule(ViewerLayerValidationWarningRule):
    """Warn when multiple payloads claim the same routed coordinate."""

    warning_code = ViewerValidationWarningCode.PAYLOAD_COORDINATES_DUPLICATE

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.duplicate_payload_coordinate_count:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=(
                f"Viewer layer {context.layer_name!r} has "
                f"{context.layer.duplicate_payload_coordinate_count} duplicate "
                "payload coordinate(s)."
            ),
        )


class ViewerPayloadsWithoutCoordinatesWarningRule(ViewerLayerValidationWarningRule):
    """Warn when payload records cannot be projected into viewer coordinates."""

    warning_code = ViewerValidationWarningCode.PAYLOADS_WITHOUT_COORDINATES

    def warning(
        self,
        context: ViewerLayerValidationWarningContext,
    ) -> AgentWarning | None:
        if not context.layer.payload_without_coordinate_count:
            return None
        return AgentWarning(
            code=self.warning_code,
            message=(
                f"Viewer layer {context.layer_name!r} has "
                f"{context.layer.payload_without_coordinate_count} payload(s) "
                "without a valid routed coordinate."
            ),
        )

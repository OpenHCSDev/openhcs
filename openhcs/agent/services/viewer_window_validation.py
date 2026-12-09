from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass


from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.dto.execution import ExecutionConnectionSpec
from formbridge.contracts import AgentError, AgentWarning
from openhcs.agent.dto.viewer import (
    ViewerWindowLayerState,
    ViewerWindowStateResult,
)
from openhcs.agent.dto.viewer_validation_dto import (
    ViewerWindowLayerValidationSummary,
    ViewerWindowValidationCounters,
    ViewerWindowValidationErrorContext,
    ViewerWindowValidationRequest,
    ViewerWindowValidationSummaryResult,
)
from openhcs.agent.services.viewer_layer_coordinate_coverage import ViewerLayerCoordinateCoverage
from openhcs.agent.services.viewer_layer_validation_rules import (
    ViewerLayerValidationWarningContext,
    ViewerLayerValidationWarningRule,
)
from openhcs.agent.services.viewer_window_validation_rules import (
    ViewerValidationPolicyCarrier,
    ViewerWindowValidationWarningContext,
    ViewerWindowValidationWarningRule,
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

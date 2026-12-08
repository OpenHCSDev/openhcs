from __future__ import annotations

from dataclasses import dataclass, field
from typing import Self

from python_introspect import JsonValue

from formbridge.contracts import AgentResultEnvelope
from openhcs.agent.dto.common import SCHEMA_VERSION
from openhcs.agent.dto.execution_connection import (
    ExecutionConnectionFields,
    ExecutionConnectionSpec,
)
from openhcs.agent.dto.viewer import (
    ViewerWindowErrorContext,
    ViewerWindowLayerDescriptor,
    ViewerWindowObservedLayersMixin,
    ViewerWindowStateResult,
)
from openhcs.agent.dto.viewer_window_control_request import (
    VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
    ViewerWindowControlRequest,
)
from openhcs.core.config.streaming_config_declarations import ViewerType
from openhcs.runtime.viewer.viewer_control_options import ViewerStateControlOptions


@dataclass(frozen=True, slots=True)
class ViewerWindowValidationPolicy:
    """Validation contract applied to a viewer state observation."""

    expected_layer_count: int | None = None
    required_axis_labels: tuple[str, ...] = ()
    required_component_labels: tuple[str, ...] = ()
    require_nonzero_payloads: bool = True


class ExpectedLayerCountRequiredAxisLabelsMixin:
    """Shared expected_layer_count, required_axis_labels, required_component_labels declarations."""

    __slots__ = ()

    @property
    def expected_layer_count(self) -> int | None:
        return self.validation_policy.expected_layer_count

    @property
    def required_axis_labels(self) -> tuple[str, ...]:
        return self.validation_policy.required_axis_labels

    @property
    def required_component_labels(self) -> tuple[str, ...]:
        return self.validation_policy.required_component_labels

    @property
    def require_nonzero_payloads(self) -> bool:
        return self.validation_policy.require_nonzero_payloads


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowValidationRequest(
    ExpectedLayerCountRequiredAxisLabelsMixin,
    ViewerWindowControlRequest,
):
    validation_policy: ViewerWindowValidationPolicy = field(
        default_factory=ViewerWindowValidationPolicy
    )
    state_controls: ViewerStateControlOptions = field(
        default_factory=ViewerStateControlOptions
    )
    include_state: bool = False

    @classmethod
    def from_fields(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        timeout_ms: int = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT,
        route_key: str | None = None,
        expected_layer_count: int | None = None,
        required_axis_labels: tuple[str, ...] | list[str] = (),
        required_component_labels: tuple[str, ...] | list[str] = (),
        require_nonzero_payloads: bool = True,
        include_state: bool = False,
    ) -> Self:
        return cls(
            connection=connection,
            timeout_ms=timeout_ms,
            validation_policy=ViewerWindowValidationPolicy(
                expected_layer_count=expected_layer_count,
                required_axis_labels=cls.labels_from_fields(required_axis_labels),
                required_component_labels=cls.labels_from_fields(
                    required_component_labels
                ),
                require_nonzero_payloads=require_nonzero_payloads,
            ),
            state_controls=ViewerStateControlOptions.from_overrides(
                route_key=route_key,
                include_component_values=False,
                include_payload_summaries=True,
            ),
            include_state=include_state,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload = self.connection_tool_arguments()
        payload.update(
            {
                "route_key": self.state_controls.route_key,
                "expected_layer_count": self.expected_layer_count,
                "required_axis_labels": list(self.required_axis_labels),
                "required_component_labels": list(self.required_component_labels),
                "require_nonzero_payloads": self.require_nonzero_payloads,
                "include_state": self.include_state,
            }
        )
        return payload

    def for_request_validation_summary(self, state: ViewerWindowStateResult) -> bool:
        """Handle request presence for ViewerWindowValidationAuthority.validation_summary."""
        return self.expected_layer_count is None or state.layer_count == self.expected_layer_count


class ViewerWindowValidationErrorResultMixin:
    """Error constructor for viewer validation result DTOs."""

    @classmethod
    def from_error_context(
        cls: type[Self],
        context: ViewerWindowValidationErrorContext,
    ) -> Self:
        return cls(
            schema_version=SCHEMA_VERSION,
            connection=context.connection,
            valid=False,
            errors=(context.error,),
            validation_policy=context.validation_policy,
        )


@dataclass(frozen=True, kw_only=True)
class ViewerWindowValidationCounters:
    """Shared validation counters for per-layer and whole-window summaries."""

    payload_count: int = 0
    nonzero_payload_count: int = 0
    zero_payload_count: int = 0
    missing_nonzero_count: int = 0
    missing_payload_coordinate_count: int = 0
    duplicate_payload_coordinate_count: int = 0
    payload_without_coordinate_count: int = 0
    valid: bool = False


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowLayerValidationSummary(
    ViewerWindowValidationCounters,
    ViewerWindowLayerDescriptor,
):
    coordinate_gap_count: int = 0
    expected_coordinate_count: int = 0
    routed_coordinate_count: int = 0
    payload_coordinate_count: int = 0
    missing_required_axis_labels: tuple[str, ...] = ()
    component_labels: tuple[str, ...] = ()
    missing_required_component_labels: tuple[str, ...] = ()
    axis_labels_present_as_components: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class ViewerWindowValidationSummaryResult(
    ExpectedLayerCountRequiredAxisLabelsMixin,
    ViewerWindowObservedLayersMixin,
    ViewerWindowValidationErrorResultMixin,
    ViewerWindowValidationCounters,
    AgentResultEnvelope,
    ExecutionConnectionFields,
):
    mounted_layer_count: int = 0
    pending_update_count: int = 0
    active_dimension_label_route: str | None = None
    active_dimension_label_route_valid: bool = False
    validation_policy: ViewerWindowValidationPolicy = field(
        default_factory=ViewerWindowValidationPolicy
    )
    layer_summaries: tuple[ViewerWindowLayerValidationSummary, ...] = ()
    state: ViewerWindowStateResult | None = None

    def for_viewer_payload_run_installed_demo(self):
        """Handle viewer_payload presence for run_installed_demo."""
        return None if self.viewer is None else self.viewer.viewer_type.value

    def passes_live_viewer_validation(self, expected_viewer_type: ViewerType) -> bool:
        """Whether this summary confirms an observed, valid viewer with nonzero layers."""
        return (
            self.observed
            and self.valid
            and self.mounted_layer_count >= 1
            and self.nonzero_payload_count >= 1
            and self.viewer is not None
            and self.viewer.viewer_type is expected_viewer_type
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerWindowValidationErrorContext(ViewerWindowErrorContext):
    """Viewer validation error context plus the applied validation policy."""

    validation_policy: ViewerWindowValidationPolicy

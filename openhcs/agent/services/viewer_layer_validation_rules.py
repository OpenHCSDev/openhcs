from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta

from formbridge.contracts import AgentWarning
from openhcs.agent.dto.viewer_validation_dto import ViewerWindowLayerValidationSummary
from openhcs.agent.services.viewer_window_validation_rules import (
    ViewerValidationPolicyCarrier,
    ViewerValidationWarningCode,
    ViewerValidationWarningRuleBase,
    ViewerWarningCodeBase,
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


class ViewerLayerValidationWarningRule(
    ViewerWarningCodeBase,
    ViewerValidationWarningRuleBase[ViewerLayerValidationWarningContext],
    metaclass=AutoRegisterMeta,
):
    """Nominal warning rule family for per-layer validation facts."""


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

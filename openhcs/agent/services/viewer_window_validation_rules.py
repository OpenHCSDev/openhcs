from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import ClassVar, Generic, TypeVar

from metaclass_registry import AutoRegisterMeta

from formbridge.contracts import AgentWarning
from openhcs.agent.dto.viewer_validation_dto import ViewerWindowValidationPolicy

ValidationWarningContextT = TypeVar("ValidationWarningContextT")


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
        expected_layer_count = context.validation_policy.expected_layer_count
        observed_layer_count = context.observed_layer_count
        if expected_layer_count is None or expected_layer_count == observed_layer_count:
            return MatchesViewerExpectedLayerCountEvidence(
                expected_layer_count=expected_layer_count,
                observed_layer_count=observed_layer_count,
            )
        return cls(
            expected_layer_count=expected_layer_count,
            observed_layer_count=observed_layer_count,
        )

    @property
    def matches(self) -> bool:
        return False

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

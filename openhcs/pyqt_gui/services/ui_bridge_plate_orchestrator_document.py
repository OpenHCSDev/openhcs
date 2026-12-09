from __future__ import annotations

import hashlib

from arraypipe.agent.dto.common import SCHEMA_VERSION
from objectstate.object_state import ObjectStateRegistry

from formbridge.bridge.contracts import (
    APPLY_TIME_TRAVEL_OPT_IN_GUARD,
    CONFIRMATION_REQUIRED_GUARD,
    STALE_CODE_DOCUMENT_REVISION_ERROR,
    SnapshotBackedUiCodeDocumentProviderABC,
    UiBridgeGuardPolicy,
    UiBridgeSnapshotProviderABC,
    UiCodeDocumentProviderIdentity,
)
from formbridge.bridge.dto import (
    UiCodeDocument,
    UiCodeDocumentApplyRequest,
    UiCodeDocumentApplyResult,
    UiCodeDocumentRequest,
    UiCodeDocumentSummary,
    UiCodeDocumentValidationRequest,
    UiCodeDocumentValidationResult,
    UiMutationReceipt,
)
from formbridge.bridge.in_process import (
    UiCodeDocumentApplyLabel,
    UiCodeDocumentValidationError,
)
from formbridge.contracts import AgentError
from formbridge.selection import AllItems, SelectedItems, SelectionScope
from openhcs.agent.ui_bridge_identities import DatasetListCodeDocumentIdentity
from openhcs.authoring.session.dataset_document import (
    AllDatasetDocumentScope,
    DatasetDocumentScope,
)
from openhcs.pyqt_gui.services.ui_agent_bridge import UiCodeDocumentExecutionService

_UI_DOCUMENT_ERRORS: tuple[type[Exception], ...] = (
    OSError,
    LookupError,
    ValueError,
    TypeError,
    RuntimeError,
    SyntaxError,
)


ORCHESTRATOR_DOCUMENT_TITLE = "Plate manager orchestrator config"


PYTHON_MIME_TYPE = "text/x-python"


PLATE_MANAGER_ORCHESTRATOR_IDENTITY = UiCodeDocumentProviderIdentity.from_declaration(
    DatasetListCodeDocumentIdentity,
    title=ORCHESTRATOR_DOCUMENT_TITLE,
)


PLATE_MANAGER_CODE_DOCUMENT_ID = (
    DatasetListCodeDocumentIdentity.require_value()
)


def bind_snapshot_backed_provider(
    provider,
    manager,
    *,
    snapshot_provider: UiBridgeSnapshotProviderABC,
) -> None:
    """Bind shared state for providers that publish snapshot-backed data."""
    provider._manager = manager
    provider._snapshot_provider = snapshot_provider


class PlateManagerOrchestratorCodeDocumentProvider(
    SnapshotBackedUiCodeDocumentProviderABC,
):
    """Plate-manager orchestrator config provider backed by code mode."""

    identity = PLATE_MANAGER_ORCHESTRATOR_IDENTITY

    def __init__(
        self,
        manager,
        *,
        snapshot_provider: UiBridgeSnapshotProviderABC,
        execution_service: UiCodeDocumentExecutionService | None = None,
    ) -> None:
        bind_snapshot_backed_provider(
            self,
            manager,
            snapshot_provider=snapshot_provider,
        )
        self._execution_service = execution_service or UiCodeDocumentExecutionService()

    def summary(self) -> UiCodeDocumentSummary:
        selected_count = len(self._manager.get_selected_items())
        total_count = len(self._manager.plates)
        return UiCodeDocumentSummary(
            schema_version=SCHEMA_VERSION,
            identity=self.identity.as_document_identity(),
            title=self.identity.title,
            widget_id=self.identity.widget_id,
            readable=True,
            writable=True,
            supported_selection_modes=("selected", "all"),
            current_selection_count=selected_count,
            total_scope_count=total_count,
        )

    def read(self, request: UiCodeDocumentRequest) -> UiCodeDocument:
        selection_mode = request.resolved_selection_mode(
            SelectedItems
        )
        if (
            selection_mode == SelectedItems.name
            and not self._manager.get_selected_items()
        ):
            return self._document_error(
                request,
                (
                    AgentError(
                        code="no_selection",
                        message="No PlateManager rows are selected.",
                        hint=(
                            "Select a plate in the UI or request "
                            "selection_mode='all' explicitly."
                        ),
                    ),
                ),
            )
        try:
            context = self._manager.dataset_document(
                SelectionScope.named(selection_mode)
            )
        except _UI_DOCUMENT_ERRORS as exc:
            return self._document_error(
                request,
                (AgentError.from_exception("ui_code_document_read_failed", exc),),
            )

        source_bytes = context.source.encode("utf-8")
        return UiCodeDocument(
            schema_version=SCHEMA_VERSION,
            summary=self.summary(),
            source=context.source,
            mime_type=PYTHON_MIME_TYPE,
            size_bytes=len(source_bytes),
            sha256=hashlib.sha256(source_bytes).hexdigest(),
            current_revision_token=self._snapshot_provider.revision_token(
                self.identity.revision_key
            ),
            current_snapshot=self._snapshot_provider.current_snapshot(),
            selection_mode=selection_mode,
            selected_scope_ids=context.selected_scope_ids,
        )

    def validate(
        self,
        request: UiCodeDocumentValidationRequest,
    ) -> UiCodeDocumentValidationResult:
        try:
            result = self._execution_service.validate_source(
                request.source,
                self._manager.code_document_operations(AllDatasetDocumentScope()),
            )
        except UiCodeDocumentValidationError as exc:
            return UiCodeDocumentValidationResult(
                schema_version=SCHEMA_VERSION,
                document_id=request.document_id,
                valid=False,
                errors=exc.errors,
            )
        except _UI_DOCUMENT_ERRORS as exc:
            return UiCodeDocumentValidationResult(
                schema_version=SCHEMA_VERSION,
                document_id=request.document_id,
                valid=False,
                errors=(
                    AgentError.from_exception(
                        "ui_code_document_validation_failed", exc
                    ),
                ),
            )

        return UiCodeDocumentValidationResult(
            schema_version=SCHEMA_VERSION,
            document_id=request.document_id,
            valid=True,
            normalized_scope_ids=result.plate_paths,
        )

    def apply(self, request: UiCodeDocumentApplyRequest) -> UiCodeDocumentApplyResult:
        guard_error = self._apply_guard_policy(request).first_error()
        if guard_error is not None:
            return self._apply_error(request, guard_error)

        current_revision = self._snapshot_provider.revision_token(
            self.identity.revision_key
        )
        if request.base_revision_token != current_revision:
            return self._apply_error(
                request,
                STALE_CODE_DOCUMENT_REVISION_ERROR,
            )

        try:
            operations = self._manager.code_document_operations(
                DatasetDocumentScope.from_carrier(
                    request,
                    default=AllItems,
                )
            )
            result = self._execution_service.validate_source(request.source, operations)
            operations.pre_code_execution()
            ObjectStateRegistry.ensure_baseline_snapshot()
            pre_snapshot = self._snapshot_provider.current_snapshot()
            pre_head_id = self._snapshot_provider.current_branch_head_snapshot_id()
            label = UiCodeDocumentApplyLabel.resolve(request, self.identity).value
            with ObjectStateRegistry.atomic_success(label, result.mutation_scope):
                if not operations.apply_code_namespace(result.apply_namespace()):
                    raise ValueError("Code document payload was not applied.")
            operations.post_code_execution()
            post_head_id = self._snapshot_provider.current_branch_head_snapshot_id()
            if post_head_id == pre_head_id:
                return self._apply_error(
                    request,
                    AgentError(
                        code="snapshot_not_recorded",
                        message=(
                            "Applying the UI document did not record a new "
                            "ObjectState snapshot."
                        ),
                    ),
                )
            post_snapshot = self._snapshot_provider.current_snapshot()
            new_revision_token = self._snapshot_provider.revision_token(
                self.identity.revision_key
            )
            return UiCodeDocumentApplyResult(
                schema_version=SCHEMA_VERSION,
                document_id=request.document_id,
                applied=True,
                base_revision_token=request.base_revision_token,
                receipt=UiMutationReceipt.accepted_for(request.request_token),
                outcome="applied",
                new_revision_token=new_revision_token,
                current_revision_token=new_revision_token,
                current_snapshot=post_snapshot,
                undo_snapshot=pre_snapshot,
                pre_apply_snapshot=pre_snapshot,
                post_apply_snapshot=post_snapshot,
            )
        except UiCodeDocumentValidationError as exc:
            return self._apply_errors(request, exc.errors)
        except _UI_DOCUMENT_ERRORS as exc:
            return self._apply_error(
                request,
                AgentError.from_exception("ui_code_document_apply_failed", exc),
            )

    def _document_error(
        self,
        request: UiCodeDocumentRequest,
        errors: tuple[AgentError, ...],
    ) -> UiCodeDocument:
        selection_mode = request.resolved_selection_mode(
            SelectedItems
        )
        return UiCodeDocument(
            schema_version=SCHEMA_VERSION,
            summary=self.summary(),
            source="",
            mime_type=PYTHON_MIME_TYPE,
            size_bytes=0,
            sha256=hashlib.sha256(b"").hexdigest(),
            current_revision_token=self._snapshot_provider.revision_token(
                self.identity.revision_key
            ),
            current_snapshot=self._snapshot_provider.current_snapshot(),
            selection_mode=selection_mode,
            selected_scope_ids=(),
            errors=errors,
        )

    @staticmethod
    def _apply_guard_policy(
        request: UiCodeDocumentApplyRequest,
    ) -> UiBridgeGuardPolicy:
        return UiBridgeGuardPolicy(
            rules=(
                CONFIRMATION_REQUIRED_GUARD.bind(
                    lambda: request.confirmation_is_required(),
                ),
                APPLY_TIME_TRAVEL_OPT_IN_GUARD.bind(
                    lambda: (
                        ObjectStateRegistry.is_time_traveling()
                        and not request.apply_if_time_traveling
                    ),
                ),
            )
        )

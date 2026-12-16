from __future__ import annotations

import logging
from collections.abc import Callable, Mapping
from concurrent.futures import Future, InvalidStateError
from dataclasses import dataclass, field
from typing import ClassVar

from arraypipe.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from arraypipe.runtime.viewer.viewer_control_actions import ViewerControlAction
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerControlReplyHeader,
    ViewerControlReplyPayload,
    ViewerControlResponseField,
)
from arraypipe.runtime.viewer.viewer_snapshot import ViewerWindowSnapshotFailureReply
from zmqruntime.messages import ControlRequestHeader
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.viewer_protocol import ViewerProtocolStatus


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class NapariAcceptedControlRequest:
    """One accepted request owns its eventual reply, including deferred errors."""

    message: Mapping[str, object]
    response: Future[bytes] = field(default_factory=Future)
    observation_deadline: OperationDeadline = field(kw_only=True)

    @classmethod
    def from_wire_mapping(cls, message: Mapping[str, object]) -> NapariAcceptedControlRequest:
        """Admit one host-local budget; Qt never decodes or restarts it."""
        from zmqruntime.messages import MessageFields

        deadline = ControlRequestHeader.admit_observation(message)
        accepted = dict(message)
        del accepted[MessageFields.OBSERVATION_BUDGET_SECONDS]
        del accepted[MessageFields.OBSERVATION_OPERATION]
        if ViewerControlResponseField.PAYLOAD.value in accepted:
            accepted[ViewerControlResponseField.PAYLOAD.value] = (
                ViewerWindowControlRequest.admit_wire_payload(
                    accepted[ViewerControlResponseField.PAYLOAD.value],
                    deadline,
                )
            )
        return cls(accepted, observation_deadline=deadline)

    def observe(self, server, stop_event) -> bytes:
        """Release reply ownership on expiry, without cancelling native ownership."""
        deadline = self.observation_deadline
        while True:
            if self.response.done():
                return self.response.result()
            try:
                return self.response.result(timeout=min(0.05, deadline.remaining_seconds()))
            except TimeoutError:
                if deadline.expired():
                    logger.warning(
                        "Napari control observation expired on port %s: action=%s "
                        "budget=%sms; accepted Qt work retained, mutation outcome UNKNOWN",
                        server.control_port,
                        self.message[ViewerControlResponseField.TYPE.value],
                        deadline.timeout_ms,
                    )
                    self.complete_from(server, server.control_error_response, deadline.timeout_error())
                elif stop_event.is_set() or not server.is_running():
                    self.complete_from(
                        server, server.control_error_response,
                        RuntimeError("Napari viewer stopped before completing its Qt-bound control request."),
                    )

    def complete_from(self, server, projection, *args) -> None:
        """Project and serialize inside the same reply failure boundary."""
        try:
            payload = server.serialize_control_response(projection(*args))
        except Exception as error:
            payload = server.serialize_control_response(server.control_error_response(error))
        try:
            self.response.set_result(payload)
        except InvalidStateError:
            # A deferred callback may arrive after the original observation
            # deadline. Never block Qt or replace the already delivered result.
            logger.debug("Ignoring late completion of an accepted control request")

    def fail_observation(self, server, failure) -> None:
        self.complete_from(
            server,
            ViewerWindowSnapshotFailureReply.from_control_error,
            server.control_error_response(failure.error),
            failure,
        )

    def dispatch_to(self, server) -> None:
        """Keep action selection and synchronous acceptance in reply ownership."""
        try:
            message_type = self.message.get(ViewerControlResponseField.TYPE.value)
            action = NapariControlAction.for_message_type(
                message_type if isinstance(message_type, str) else None
            )
            action.dispatch(server, self)
        except Exception as error:
            self.complete_from(server, server.control_error_response, error)

    def dispatch_on_native_frame(
        self, server, callback: Callable[[], None], *, include_hidden: bool = False,
    ) -> None:
        """Keep accepted work alive until Qt has applied its native slice.

        The response observation may expire independently; it must not cancel
        this continuation or reinterpret requested Dims as applied geometry.
        """
        def applied(frame: Future[None]) -> None:
            try:
                frame.result()
                callback()
            except Exception as error:
                self.complete_from(server, server.control_error_response, error)

        server.display_pipeline.native_frame_completion(
            include_hidden=include_hidden,
        ).add_done_callback(applied)


class NapariControlAction(ViewerControlAction, family_root=True):
    """Napari control actions: completed on the Qt thread unless they answer
    on the transport thread."""

    __registry__: ClassVar[dict[str, type[ViewerControlAction]]] = {}

    def dispatch(self, server, request: NapariAcceptedControlRequest) -> None:
        """Recovery and lifecycle actions do not depend on slice completion."""
        request.complete_from(server, self.handle, server, request.message)

    def validate_request(self, request: NapariAcceptedControlRequest) -> None:
        """Fail a request whose observation deadline already passed."""
        request.observation_deadline.remaining_seconds()

    @staticmethod
    def _require_payload(
        message: Mapping[str, object],
        expected_type: type,
        error_message: str,
    ):
        payload = message.get(ViewerControlResponseField.PAYLOAD.value)
        if not isinstance(payload, expected_type):
            raise TypeError(error_message)
        return payload

    @staticmethod
    def _error_reply(response_type: str, message: str) -> dict[str, object]:
        return ViewerControlReplyPayload(
            ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type=response_type,
                message=message,
            )
        ).to_wire_mapping()

    @classmethod
    def _handle_viewer_projection(
        cls,
        server,
        message: Mapping[str, object],
        *,
        response_type: str,
        request_type: type,
        type_error: str,
        projection_cls: type,
    ) -> dict[str, object]:
        try:
            viewer = server.require_viewer()
        except RuntimeError as exc:
            return cls._error_reply(response_type, str(exc))
        request = cls._require_payload(message, request_type, type_error)
        return projection_cls(server=server, viewer=viewer, request=request).to_wire_mapping()

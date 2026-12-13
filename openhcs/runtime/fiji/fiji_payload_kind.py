from __future__ import annotations

from enum import Enum

from polystore.streaming_constants import StreamingDataType


class FijiPayloadKind(Enum):
    """Payload strings sent to the Fiji viewer process."""

    IMAGE = ("image", StreamingDataType.IMAGE, True)
    ROIS = ("rois", StreamingDataType.ROIS, False)

    def __init__(
        self,
        wire_value: str,
        streaming_data_type: StreamingDataType,
        uses_shared_memory: bool,
    ) -> None:
        self.wire_value = wire_value
        self.streaming_data_type = streaming_data_type
        self.uses_shared_memory = uses_shared_memory

    @classmethod
    def from_payload(cls, payload: str) -> FijiPayloadKind | None:
        wire_value = str(payload)
        for kind in cls:
            if kind.wire_value == wire_value:
                return kind
        return None

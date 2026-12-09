"""OpenCV native thread-pool hook registered into ArrayPipe's native threading registry."""

from __future__ import annotations

from arraypipe.execution.native_threading import NativeThreadConfigurer


class OpenCVNativeThreadConfigurer(NativeThreadConfigurer):
    """Apply process native thread limits to OpenCV."""

    name = "opencv"

    @classmethod
    def apply_thread_count(cls, thread_count: int) -> None:
        import cv2

        cv2.setNumThreads(thread_count)

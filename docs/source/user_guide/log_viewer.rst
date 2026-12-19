Log viewer
==========

Use the desktop Log Viewer to inspect application, compiler, worker, ZMQ, and
viewer messages without leaving the active workflow. Choose a log in the
selector and use ``Ctrl+F`` to search for a level, logger name, or message text.
**Show only running processes** filters the log selector, not individual log
lines. Keep the relevant execution identifier when reporting a failure.

.. openhcs-gallery:: execution-log-viewer

For compilation failures, start at the earliest error tied to the plate and
step. Later worker or UI messages are often consequences. For runtime failures,
record the execution axis, step name, worker process, and the typed plan field or
artifact named in the error.

Detached viewers and subprocesses may also write dedicated log files. Their
paths are reported by the launching process. Do not infer success solely from a
viewer window appearing; readiness and acknowledgments are recorded separately.

While the Log Viewer is visible, its selector refreshes live server discovery
without overlapping scans. A server that finishes starting after the window was
created appears with its own process status. Select its entry to open the log;
discovery preserves the current selection instead of automatically switching
away from it.

Developer diagnosis is covered in
:doc:`../development/pipeline_debugging_guide`.

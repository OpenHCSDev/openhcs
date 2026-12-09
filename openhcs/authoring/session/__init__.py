"""OpenHCS's authoring session: :class:`OpenHCSSession`, its views and its operations.

The Qt GUI, headless MCP and any other client render :class:`SessionView`
states and call :meth:`Session.invoke` with :class:`SessionOperation` classes.
The session itself is the kernel's :mod:`arraypipe.session`.
"""

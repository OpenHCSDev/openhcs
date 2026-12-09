"""Execution endpoints whose launched code root is the active application's."""

from __future__ import annotations

from arraypipe.application import Application
from arraypipe.util.import_authority import ImportRootEndpoint


class ApplicationImportRootEndpoint(ImportRootEndpoint):
    """A ZMQ client or server sharing the active application's import authority."""

    authority_cls = Application.active().import_authority()

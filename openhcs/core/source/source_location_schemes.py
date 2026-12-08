from __future__ import annotations

import hashlib
import os
import tempfile
import urllib.request
from abc import ABC, abstractmethod
from pathlib import Path, PureWindowsPath
from typing import Any, ClassVar
from urllib.parse import unquote, urlsplit

from openhcs.core.util.xdg_paths import get_openhcs_cache_dir


class SourceLocationScheme(ABC):
    """Nominal URI scheme family for declared source locations."""

    schemes: ClassVar[tuple[str, ...]] = ()

    @classmethod
    def _all_subclasses(cls) -> tuple[type[SourceLocationScheme], ...]:
        found: list[type[SourceLocationScheme]] = []
        for sub in cls.__subclasses__():
            found.append(sub)
            found.extend(sub._all_subclasses())
        return tuple(found)

    @classmethod
    def from_location(cls, location: str) -> tuple[type[SourceLocationScheme], Any]:
        """Decode ``location`` once into its scheme owner and parsed URL parts."""
        parsed = urlsplit(location)
        if parsed.scheme == "" or PureWindowsPath(location).is_absolute():
            return LocalPathSourceScheme, parsed
        for scheme_cls in cls._all_subclasses():
            if parsed.scheme in scheme_cls.schemes:
                return scheme_cls, parsed
        return UnsupportedSourceScheme, parsed

    @classmethod
    def local_path(cls, location: str, parsed: Any) -> Path | None:
        """Return the local filesystem path if this scheme targets local storage."""
        del location, parsed
        return None

    @classmethod
    @abstractmethod
    def resolve(cls, location: str, parsed: Any, source_root: Path) -> Path:
        """Resolve ``location`` into one verified local file path."""


class LocalPathSourceScheme(SourceLocationScheme):
    """Plain filesystem path (POSIX or Windows drive-rooted)."""

    @classmethod
    def local_path(cls, location: str, parsed: Any) -> Path | None:
        del parsed
        return Path(location)

    @classmethod
    def resolve(cls, location: str, parsed: Any, source_root: Path) -> Path:
        path = cls.local_path(location, parsed)
        assert path is not None
        resolved = path if path.is_absolute() else Path(source_root) / path
        resolved = resolved.resolve()
        if not resolved.is_file():
            raise FileNotFoundError(f"Declared source file does not exist: {resolved}")
        return resolved


class FileUriSourceScheme(LocalPathSourceScheme):
    """Local ``file://`` URI."""

    schemes = ("file",)

    @classmethod
    def local_path(cls, location: str, parsed: Any) -> Path | None:
        if parsed.netloc not in ("", "localhost"):
            raise ValueError(
                f"Unsupported non-local file URI authority in {location!r}."
            )
        return Path(unquote(parsed.path))


class HttpSourceScheme(SourceLocationScheme):
    """HTTP/HTTPS source materialized into local storage."""

    schemes = ("http", "https")

    @classmethod
    def resolve(cls, location: str, parsed: Any, source_root: Path) -> Path:
        del source_root
        return _materialized_http_source(location, parsed.path)


class UnsupportedSourceScheme(SourceLocationScheme):
    """Unknown URI scheme rejected on resolution."""

    @classmethod
    def resolve(cls, location: str, parsed: Any, source_root: Path) -> Path:
        del source_root
        raise ValueError(
            f"Unsupported source URI scheme {parsed.scheme!r} in {location!r}."
        )


def resolve_source_file(location: str, source_root: Path) -> Path:
    """Resolve a declared local or HTTP source into one verified local path."""

    scheme, parsed = SourceLocationScheme.from_location(location)
    return scheme.resolve(location, parsed, source_root)


def _declared_local_source_path(location: str) -> Path | None:
    """Distinguish filesystem paths, including Windows drives, from URI schemes."""

    scheme, parsed = SourceLocationScheme.from_location(location)
    return scheme.local_path(location, parsed)


def _materialized_http_source(uri: str, uri_path: str) -> Path:
    """Materialize one HTTP source atomically in its deterministic XDG cache."""

    cache_dir = (
        get_openhcs_cache_dir()
        / "source_imports"
        / hashlib.sha256(uri.encode("utf-8")).hexdigest()
    )
    suffix = Path(unquote(uri_path)).suffix
    if cache_dir.is_dir():
        cached = tuple(
            path
            for path in cache_dir.iterdir()
            if path.is_file() and path.suffix == suffix and len(path.stem) == 64
        )
        if len(cached) == 1:
            return cached[0]

    request = urllib.request.Request(uri, headers={"User-Agent": "OpenHCS"})
    with urllib.request.urlopen(request, timeout=60) as response:
        payload = response.read()
    content_digest = hashlib.sha256(payload).hexdigest()
    target = cache_dir / f"{content_digest}{suffix}"
    if target.is_file():
        return target

    cache_dir.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(dir=cache_dir)
    temporary_path = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(payload)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temporary_path, target)
    finally:
        temporary_path.unlink(missing_ok=True)
    return target

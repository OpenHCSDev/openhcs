"""Dependency-free schema of OpenHCS's CellProfiler comparison manifests.

The release build loads this file by path, so it imports only the standard
library.
"""

from __future__ import annotations

import json
import os
import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path

CELLPROFILER_RECIPE_PROJECTION = "cellprofiler_recipe"
"""The knowledge projection a CellProfiler recipe manifest document declares."""


_PORTABLE_CASE_NAME = re.compile(r"[A-Za-z0-9_](?:[A-Za-z0-9_ .-]*[A-Za-z0-9_])?")


_DEFAULT_CACHE_SUBDIRS: dict[str, str] = {
    "cellprofiler_examples": ".cache/openhcs/cellprofiler_examples",
    "benchmark_dataset_cache": ".cache/openhcs/benchmark_datasets",
}


@dataclass(frozen=True)
class _ManifestRootPathSpec:
    env: str | None = None
    path: str | None = None
    default_kind: str | None = None
    default: object = None

    @classmethod
    def from_mapping(cls, raw: Mapping[object, object]) -> _ManifestRootPathSpec:
        env_value = raw.get("env")
        path_value = raw.get("path")
        return cls(
            env=env_value if isinstance(env_value, str) else None,
            path=path_value if isinstance(path_value, str) else None,
            default_kind=kind if isinstance(kind := raw.get("default_kind"), str) else None,
            default=raw.get("default"),
        )

    def resolve_raw_path(self, name: str) -> str:
        env_path = os.environ.get(self.env) if self.env is not None else None
        if env_path is not None:
            return env_path
        if self.path is not None:
            return self.path
        cache_subdir = (
            None if self.default_kind is None else _DEFAULT_CACHE_SUBDIRS.get(self.default_kind)
        )
        if cache_subdir is not None:
            return str(Path.home() / cache_subdir)
        if isinstance(self.default, str):
            return self.default
        raise ValueError(f"Comparison manifest root {name!r} has no path.")


@dataclass(frozen=True, slots=True)
class ComparisonManifestPathResolver:
    """Read-only portable paths anchored to the owning knowledge source root."""

    roots: Mapping[str, Path]
    source_root: Path

    @classmethod
    def from_payload(
        cls, payload: Mapping[str, object], *, source_root: Path
    ) -> ComparisonManifestPathResolver:
        raw_roots = payload.get("path_roots", {})
        if not isinstance(raw_roots, Mapping):
            raise ValueError("Comparison manifest path_roots must be an object.")
        return cls(
            roots={
                str(name): cls._root_path(str(name), value, source_root)
                for name, value in raw_roots.items()
            },
            source_root=source_root.resolve(),
        )

    @staticmethod
    def _resolve_under_root(raw_path: str, root: Path) -> Path:
        path = Path(os.path.expandvars(raw_path)).expanduser()
        return (path if path.is_absolute() else root / path).resolve()

    @classmethod
    def _root_path(cls, name: str, value: object, source_root: Path) -> Path:
        if isinstance(value, str):
            raw_path = value
        elif isinstance(value, Mapping):
            raw_path = _ManifestRootPathSpec.from_mapping(value).resolve_raw_path(name)
        else:
            raise ValueError(f"Comparison manifest root {name!r} is invalid.")
        return cls._resolve_under_root(raw_path, source_root)

    def relative_path_under_root(
        self, case: Mapping[str, object], path_key: str
    ) -> Path:
        """Return the declared root-relative path without resolving local symlinks."""
        raw_path = case.get(path_key)
        if raw_path is None or raw_path == "":
            raise ValueError(f"Comparison manifest case missing path {path_key!r}.")
        rel_path = Path(str(raw_path))
        if rel_path.is_absolute() or ".." in rel_path.parts:
            raise ValueError(
                f"Comparison manifest path {path_key!r} must be relative: {raw_path!r}."
            )
        return rel_path

    def resolve(self, case: Mapping[str, object], path_key: str) -> Path:
        raw_path = case.get(path_key)
        if not isinstance(raw_path, str) or not raw_path:
            raise ValueError(f"Comparison manifest case missing path {path_key!r}.")
        root_key = case.get(f"{path_key}_root")
        root = self.source_root if root_key is None else self.roots[str(root_key)]
        return self._resolve_under_root(raw_path, root)


@dataclass(frozen=True, slots=True)
class ComparisonManifestSnapshot:
    """The existing recipe source owner, shared by readers and package projection.

    Only native .cppipe sources form the resource closure. Dataset paths and
    reference outputs remain external manifest declarations, never resources.
    """

    path: Path
    source_root: Path
    payload: Mapping[str, object]
    path_resolver: ComparisonManifestPathResolver
    cases: tuple[Mapping[str, object], ...]

    @classmethod
    def from_text(
        cls, text: str, *, path: Path, source_root: Path
    ) -> ComparisonManifestSnapshot | None:
        try:
            payload = json.loads(text)
        except json.JSONDecodeError:
            return None
        if not isinstance(payload, Mapping) or not isinstance(
            payload.get("cases"), list
        ):
            return None
        cases = []
        names = set()
        for case in payload["cases"]:
            if not isinstance(case, Mapping):
                raise ValueError("Official30 manifest cases must be objects.")
            name = case.get("name")
            if not isinstance(name, str) or not name or name.strip() != name:
                raise ValueError(
                    "Official30 manifest cases require a nonempty, trimmed string name."
                )
            if name in names:
                raise ValueError(
                    f"Official30 manifest case name {name!r} is duplicated."
                )
            names.add(name)
            cases.append(case)
        return cls(
            path=path.resolve(),
            source_root=source_root.resolve(),
            payload=payload,
            path_resolver=ComparisonManifestPathResolver.from_payload(
                payload, source_root=source_root
            ),
            cases=tuple(cases),
        )

    @classmethod
    def load(cls, path: Path, *, source_root: Path) -> ComparisonManifestSnapshot:
        manifest = cls.from_text(
            path.read_text(encoding="utf-8"), path=path, source_root=source_root
        )
        if manifest is None:
            raise ValueError("Comparison manifest must declare cases.")
        return manifest

    def native_source_relative_path(self, case: Mapping[str, object]) -> Path:
        """Place one native recipe by its manifest-unique case name.

        Upstream root/path layouts are deep; keying by case name keeps every
        installed resource within ``PACKAGED_KNOWLEDGE_PATH_BUDGET``.
        """
        path = Path(str(case["cppipe_path"]))
        name = str(case.get("name"))
        if path.is_absolute() or ".." in path.parts or path.suffix != ".cppipe":
            raise ValueError("Native knowledge source must be a relative .cppipe path.")
        if not _PORTABLE_CASE_NAME.fullmatch(name):
            raise ValueError(
                f"Native knowledge case name {name!r} is not a portable file name."
            )
        return self.path.relative_to(self.source_root).with_suffix(".sources") / (
            f"{name}.cppipe"
        )

    def native_source_path(self, case: Mapping[str, object]) -> Path:
        return self.path_resolver.resolve(case, "cppipe_path")

    def native_source_projections(self) -> dict[Path, Path]:
        """Resource-relative placement -> original source, with no corpus roster."""
        return {
            self.native_source_relative_path(case): self.native_source_path(case)
            for case in self.cases
        }


class PackagedComparisonManifestSnapshot(ComparisonManifestSnapshot):
    """Installed native sources belong to the resource projection, not caches."""

    def native_source_path(self, case: Mapping[str, object]) -> Path:
        return self.source_root / self.native_source_relative_path(case)



def recipe_source_closures(
    recipe_type: type[ComparisonManifestSnapshot], source_root: Path
) -> dict[str, Callable[[Path], Mapping[Path, Path]]]:
    """The native .cppipe sources each declared recipe manifest brings."""
    return {
        CELLPROFILER_RECIPE_PROJECTION: lambda path: recipe_type.load(
            path, source_root=source_root
        ).native_source_projections()
    }

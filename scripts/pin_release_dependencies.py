#!/usr/bin/env python3
"""Pin OpenHCS's first-party dependencies exactly for one release.

The development ``pyproject.toml`` keeps lower bounds on the extracted packages
(``external/*``), so main tracks their latest releases. A published OpenHCS
release must not: an installer run weeks later would otherwise resolve
first-party releases made after the tag, against which this release was never
built or tested (v0.8.7 met polystore 0.6.6 that way).

CI installs the first-party packages from the submodules at the commit
(``install_ci_candidate --dependency-source submodules``), and
``validate_local_release_floors`` fails a release whose submodule differs from
that package's ``v{version}`` tag. So the set that passed CI is exactly the
versions the submodules declare at the release commit: the release pins those,
and pinned and tested are the same set by construction. Every job that builds
the package applies the same pins, so the sdist, every wheel and every
installer carry one set.

    python -m scripts.pin_release_dependencies resolve > pins.json
    python -m scripts.pin_release_dependencies apply pins.json
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from packaging.requirements import Requirement
from packaging.utils import NormalizedName, canonicalize_name
from packaging.version import Version

from scripts.validate_local_release_floors import REPO_ROOT, discover_local_projects


@dataclass(frozen=True)
class FirstPartyRequirement:
    """One OpenHCS dependency on an extracted first-party package, as declared."""

    declared: str

    @property
    def requirement(self) -> Requirement:
        return Requirement(self.declared)

    @property
    def name(self) -> NormalizedName:
        return canonicalize_name(self.requirement.name)

    def pinned(self, version: str) -> str:
        """The declaration with its version specifier replaced by ``==version``."""
        requirement = self.requirement
        extras = f"[{','.join(sorted(requirement.extras))}]" if requirement.extras else ""
        marker = f"; {requirement.marker}" if requirement.marker is not None else ""
        return f"{requirement.name}{extras}=={version}{marker}"


@dataclass(frozen=True)
class ReleaseProject:
    """OpenHCS's own ``pyproject.toml`` and its first-party requirements."""

    path: Path

    def first_party(self) -> tuple[FirstPartyRequirement, ...]:
        local = {project.canonical_name for project in discover_local_projects(self.path.parent)}
        dependencies = tomllib.loads(self.path.read_text(encoding="utf-8"))["project"]["dependencies"]
        return tuple(
            FirstPartyRequirement(declared)
            for declared in dependencies
            if canonicalize_name(Requirement(declared).name) in local
        )

    def resolve(self) -> dict[str, str]:
        """The version each first-party submodule declares at this commit: the version CI tested."""
        tested: dict[NormalizedName, Version] = {
            project.canonical_name: project.version
            for project in discover_local_projects(self.path.parent)
        }
        pins: dict[str, str] = {}
        for dependency in self.first_party():
            version = tested[dependency.name]
            if not dependency.requirement.specifier.contains(version, prereleases=True):
                raise ValueError(
                    f"{dependency.declared!r} does not admit {dependency.name}=={version}, "
                    "the version its submodule declares at this commit."
                )
            pins[str(dependency.name)] = str(version)
        return pins

    def apply(self, pins: Mapping[str, str]) -> None:
        text = self.path.read_text(encoding="utf-8")
        first_party = self.first_party()
        unpinned = sorted({str(dependency.name) for dependency in first_party} - set(pins))
        if unpinned:
            raise KeyError(f"No release pin for first-party dependencies: {unpinned}")
        for dependency in first_party:
            declared = f'"{dependency.declared}"'
            if text.count(declared) != 1:
                raise ValueError(f"{declared} must appear exactly once in {self.path}.")
            text = text.replace(declared, f'"{dependency.pinned(pins[str(dependency.name)])}"')
        self.path.write_text(text, encoding="utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--pyproject", type=Path, default=REPO_ROOT / "pyproject.toml")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("resolve", help="Print the exact first-party pins as JSON.")
    apply = commands.add_parser("apply", help="Rewrite pyproject.toml with the given pins.")
    apply.add_argument("pins", type=Path, help="JSON file written by `resolve`.")
    args = parser.parse_args(argv)
    project = ReleaseProject(args.pyproject)
    if args.command == "resolve":
        json.dump(project.resolve(), sys.stdout, indent=2, sort_keys=True)
        sys.stdout.write("\n")
    else:
        project.apply(json.loads(args.pins.read_text(encoding="utf-8")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

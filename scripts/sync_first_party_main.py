#!/usr/bin/env python3
"""Topologically pull origin/main across first-party submodules and publish dirty releases.

Eliminates manual submodule gitlink choreography and hand-cut version bumps while
preserving OpenHCS's ``pinned == tested`` invariant:

1. ``plan`` fetches ``origin/main`` + tags across ``external/*``, orders the
   first-party DAG from ``pyproject.toml`` metadata, and determines which
   submodules have unpublished ``pyproject.toml``/``src`` changes relative to
   their ``v{version}`` tag.
2. ``sync`` fast-forwards ``external/*`` checkouts to ``origin/main`` so CI or a
   developer can test the live ``origin/main`` tuple before cutting PyPI tags.
3. ``release`` walks the DAG in topological order, updates upstream first-party
   ``>=`` floors on releasing packages, bumps patch versions where published
   inputs changed, pushes ``main`` + annotated ``v{version}`` tags, waits for
   PyPI availability, advances ``OpenHCS/pyproject.toml`` floors, and proves
   ``validate_local_release_floors.validate()`` clean.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import subprocess
import tomllib
from abc import ABC, abstractmethod
from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path

from packaging.requirements import Requirement
from packaging.specifiers import SpecifierSet
from packaging.utils import NormalizedName, canonicalize_name
from packaging.version import Version

from scripts.validate_local_release_floors import (
    REPO_ROOT,
    CandidateRequirementCompatibility,
    ReleaseCandidate,
    discover_local_projects,
    read_project,
    read_release_candidate,
    validate,
)
from scripts.wait_for_pypi_release import (
    PyPIReleaseProbe,
    positive_number,
    wait_for_release,
)

PUBLISHED_INPUT_PATHS = ("pyproject.toml", "src")
PYTHON_RELEASE_PROBES = ("3.10.0", "3.11.0", "3.12.0", "3.13.0", "3.14.0")
DUNDER_VERSION_PATTERN = re.compile(
    r'^(?P<prefix>__version__\s*(?::\s*str\s*)?=\s*)(?P<quote>["\'])[^"\']+(?P=quote)',
    re.MULTILINE,
)
REQUIRES_PYTHON_PATTERN = re.compile(
    r'^\s*requires-python\s*=\s*["\']([^"\']+)["\']',
    re.MULTILINE,
)
QUOTED_LITERAL_PATTERN = re.compile(r'(?P<quote>["\'])(?P<value>[^"\\\n]+)(?P=quote)')

SubmoduleSyncError = RuntimeError


def _run_git(repo_path: Path, *arguments: str) -> str:
    result = subprocess.run(
        ("git", "-C", str(repo_path), *arguments),
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        detail = (result.stderr or result.stdout or "git command failed").strip()
        raise RuntimeError(f"git -C {repo_path} {' '.join(arguments)} failed: {detail}")
    return result.stdout.strip()


def _tag_exists(repo_path: Path, tag_name: str) -> bool:
    probe = subprocess.run(
        (
            "git",
            "-C",
            str(repo_path),
            "rev-parse",
            "--verify",
            "--quiet",
            f"refs/tags/{tag_name}",
        ),
        capture_output=True,
        text=True,
        check=False,
    )
    return probe.returncode == 0


def _published_inputs_changed_since_tag(
    repo_path: Path,
    tag_name: str,
    target_ref: str,
) -> tuple[str, ...]:
    diff = subprocess.run(
        (
            "git",
            "-C",
            str(repo_path),
            "diff",
            "--name-only",
            tag_name,
            target_ref,
            "--",
            *PUBLISHED_INPUT_PATHS,
        ),
        capture_output=True,
        text=True,
        check=False,
    )
    if diff.returncode != 0:
        detail = (diff.stderr or diff.stdout or "git diff failed").strip()
        raise RuntimeError(
            f"Could not diff {repo_path} between {tag_name} and {target_ref}: {detail}"
        )
    return tuple(line for line in diff.stdout.splitlines() if line)


def _read_requires_python(pyproject_path: Path) -> SpecifierSet:
    match = REQUIRES_PYTHON_PATTERN.search(pyproject_path.read_text(encoding="utf-8"))
    return SpecifierSet(match.group(1).strip()) if match else SpecifierSet("")


def validate_requires_python_compatibility(
    repo_root: Path = REPO_ROOT,
) -> tuple[str, ...]:
    """Ensure no dependency narrows requires-python past any downstream consumer's declared support."""

    candidates = discover_local_projects(repo_root)
    specs_by_name: dict[NormalizedName, tuple[str, SpecifierSet]] = {
        candidate.canonical_name: (
            candidate.name,
            _read_requires_python(candidate.path),
        )
        for candidate in candidates
    }
    errors: list[str] = []

    def _check_consumer(
        consumer_label: str,
        consumer_spec: SpecifierSet,
        dependencies: Sequence[Requirement],
    ) -> None:
        for requirement in dependencies:
            dep_key = canonicalize_name(requirement.name)
            if dep_key not in specs_by_name:
                continue
            dep_label, dep_spec = specs_by_name[dep_key]
            unsupported = [
                probe
                for probe in PYTHON_RELEASE_PROBES
                if consumer_spec.contains(probe) and not dep_spec.contains(probe)
            ]
            if unsupported:
                errors.append(
                    f"{consumer_label} (requires-python '{consumer_spec}') supports Python "
                    f"{', '.join(unsupported)}, which {dep_label} (requires-python '{dep_spec}') rejects."
                )

    for candidate in candidates:
        _, spec = specs_by_name[candidate.canonical_name]
        _check_consumer(candidate.name, spec, candidate.dependencies)

    root_pyproject = repo_root / "pyproject.toml"
    root_meta = read_project(root_pyproject)
    _check_consumer(
        root_meta.name,
        _read_requires_python(root_pyproject),
        root_meta.dependencies,
    )
    return tuple(errors)


def _refresh_tracked_uv_lock_if_present(repo_path: Path) -> None:
    lock_path = repo_path / "uv.lock"
    exists = lock_path.is_file()
    if not exists:
        return
    tracked = subprocess.run(
        ("git", "-C", str(repo_path), "ls-files", "--error-unmatch", "uv.lock"),
        capture_output=True,
        text=True,
        check=False,
    )
    if tracked.returncode != 0:
        return
    lock_run = subprocess.run(
        ("uv", "lock", "--no-python-downloads"),
        cwd=str(repo_path),
        capture_output=True,
        text=True,
        check=False,
    )
    if lock_run.returncode != 0:
        detail = (lock_run.stderr or lock_run.stdout or "uv lock failed").strip()
        raise RuntimeError(f"uv lock refresh failed in {repo_path}: {detail}")


def next_patch_version(version: Version) -> Version:
    """Return the next stable patch version in the same major.minor series."""

    return Version(f"{version.major}.{version.minor}.{version.micro + 1}")


def rewrite_requirement_floor(
    declared_requirement: str,
    target_versions: Mapping[NormalizedName, Version],
    *,
    tighten_existing_compatible: bool,
) -> str:
    """Raise a first-party requirement's lower bound while preserving caps, extras, and markers."""

    requirement = Requirement(declared_requirement)
    dep_key = canonicalize_name(requirement.name)
    if dep_key not in target_versions:
        return declared_requirement
    target_version = target_versions[dep_key]

    candidate = ReleaseCandidate(
        name=requirement.name,
        version=target_version,
        dependencies=(),
        path=Path("pyproject.toml"),
    )
    compatibility = CandidateRequirementCompatibility(requirement, candidate)
    if tighten_existing_compatible:
        if compatibility.accepts_candidate and compatibility.requires_candidate_floor:
            return declared_requirement
    elif compatibility.accepts_candidate:
        return declared_requirement

    zero_probe = Version("0.0.0dev0")
    infinity_probe = Version("999999.0.0")
    kept_clauses: list[str] = []
    for specifier in requirement.specifier:
        clause_set = SpecifierSet(str(specifier))
        admits_below = clause_set.contains(zero_probe, prereleases=True)
        if not admits_below:
            continue
        admits_above = clause_set.contains(infinity_probe, prereleases=True)
        if admits_above:
            kept_clauses.append(str(specifier))
            continue
        if clause_set.contains(target_version, prereleases=True):
            kept_clauses.append(str(specifier))
        else:
            boundary = compatibility.breaking_release_boundary
            kept_clauses.append(f"<{boundary}")

    all_clauses = [f">={target_version}", *sorted(kept_clauses)]
    extras = f"[{','.join(sorted(requirement.extras))}]" if requirement.extras else ""
    marker = f"; {requirement.marker}" if requirement.marker else ""
    return f"{requirement.name}{extras}{','.join(all_clauses)}{marker}"


def _replace_quoted_literal(
    text: str, old_value: str, new_value: str, path: Path
) -> str:
    for quote in ('"', "'"):
        old_token = f"{quote}{old_value}{quote}"
        if old_token in text:
            return text.replace(old_token, f"{quote}{new_value}{quote}", 1)
    raise RuntimeError(f"Could not locate quoted requirement {old_value!r} in {path}")


def _iter_declared_requirement_literals(
    text: str,
    own_name: NormalizedName,
    target_versions: Mapping[NormalizedName, Version],
) -> tuple[str, ...]:
    literals: list[str] = []
    for match in QUOTED_LITERAL_PATTERN.finditer(text):
        candidate_literal = match.group("value")
        try:
            parsed_req = Requirement(candidate_literal)
        except ValueError:
            continue
        req_name = canonicalize_name(parsed_req.name)
        if req_name == own_name or req_name not in target_versions:
            continue
        if parsed_req.specifier or parsed_req.extras:
            literals.append(candidate_literal)
    return tuple(dict.fromkeys(literals))


def raise_first_party_floors(
    pyproject_path: Path,
    target_versions: Mapping[NormalizedName, Version],
    *,
    tighten_existing_compatible: bool,
) -> bool:
    """Update PEP 621 and build-system first-party dependency floors in place."""

    text = pyproject_path.read_text(encoding="utf-8")
    own_name = read_project(pyproject_path).canonical_name
    updated_text = text

    for entry in _iter_declared_requirement_literals(text, own_name, target_versions):
        rewritten = rewrite_requirement_floor(
            entry,
            target_versions,
            tighten_existing_compatible=tighten_existing_compatible,
        )
        if rewritten != entry:
            updated_text = _replace_quoted_literal(
                updated_text, entry, rewritten, pyproject_path
            )

    if updated_text == text:
        return False
    tomllib.loads(updated_text)
    pyproject_path.write_text(updated_text, encoding="utf-8")
    return True


def _sync_dunder_version_file(path: Path, new_version: Version) -> bool:
    text = path.read_text(encoding="utf-8")
    updated, count = DUNDER_VERSION_PATTERN.subn(
        rf"\g<prefix>\g<quote>{new_version}\g<quote>",
        text,
        count=1,
    )
    if count == 0 or updated == text:
        return False
    ast.parse(updated, filename=str(path))
    path.write_text(updated, encoding="utf-8")
    return True


def write_package_version(
    pyproject_path: Path, new_version: Version
) -> tuple[Path, ...]:
    """Write a package's authoritative PEP 621 or Hatch version and keep __init__.__version__ synced."""

    original_text = pyproject_path.read_text(encoding="utf-8")
    project_meta = read_project(pyproject_path)
    touched: list[Path] = []
    project_root = pyproject_path.parent

    if project_meta.version:
        old_version = str(project_meta.version)
        if old_version != str(new_version):
            version_pattern = re.compile(
                rf'^(?P<prefix>\s*version\s*=\s*)(?P<quote>["\']){re.escape(old_version)}(?P=quote)',
                re.MULTILINE,
            )
            rewritten, count = version_pattern.subn(
                rf"\g<prefix>\g<quote>{new_version}\g<quote>",
                original_text,
                count=1,
            )
            if count != 1:
                raise RuntimeError(
                    f"Could not rewrite [project].version from {old_version} in {pyproject_path}"
                )
            tomllib.loads(rewritten)
            pyproject_path.write_text(rewritten, encoding="utf-8")
            touched.append(pyproject_path)

    for init_file in sorted((project_root / "src").glob("*/__init__.py")):
        if _sync_dunder_version_file(init_file, new_version):
            touched.append(init_file)

    verified = read_release_candidate(pyproject_path)
    if verified.version != new_version:
        raise RuntimeError(
            f"Version write verification failed for {pyproject_path}: "
            f"expected {new_version}, read {verified.version}"
        )
    return tuple(touched)


def topological_candidates(
    candidates: Sequence[ReleaseCandidate],
) -> tuple[ReleaseCandidate, ...]:
    """Order first-party packages so every dependency precedes its dependents."""

    by_name: dict[NormalizedName, ReleaseCandidate] = {
        candidate.canonical_name: candidate for candidate in candidates
    }
    in_degree: dict[NormalizedName, int] = {name: 0 for name in by_name}
    dependents: dict[NormalizedName, list[NormalizedName]] = {
        name: [] for name in by_name
    }

    for candidate in candidates:
        internal_deps = (
            {canonicalize_name(req.name) for req in candidate.dependencies}
            & by_name.keys()
        ) - {candidate.canonical_name}
        for dep_name in internal_deps:
            in_degree[candidate.canonical_name] += 1
            dependents[dep_name].append(candidate.canonical_name)

    ready = sorted(name for name, degree in in_degree.items() if degree == 0)
    ordered: list[ReleaseCandidate] = []
    while ready:
        current = ready.pop(0)
        ordered.append(by_name[current])
        for dependent in sorted(dependents[current]):
            in_degree[dependent] -= 1
            if in_degree[dependent] == 0:
                ready.append(dependent)
                ready.sort()

    if len(ordered) != len(by_name):
        unresolved = sorted(set(by_name) - {item.canonical_name for item in ordered})
        raise RuntimeError(
            f"Cycle detected in first-party dependency graph: {', '.join(unresolved)}"
        )
    return tuple(ordered)


@dataclass(frozen=True)
class ReleaseExecutionOptions:
    """Runtime flags governing tag publication and PyPI verification."""

    fetch: bool
    push: bool
    timeout_seconds: float
    poll_interval_seconds: float
    waiter: Callable[..., PyPIReleaseProbe]


class SubmoduleReleaseDisposition(ABC):
    """Nominal release state for one first-party submodule at origin/main."""

    def target_version(self, declared_version: Version) -> Version:
        """Return the version this submodule will carry after synchronization."""
        return declared_version

    @property
    @abstractmethod
    def status_label(self) -> str:
        """Return a concise machine-stable disposition label."""

    @abstractmethod
    def prepare_release_tree(
        self,
        pyproject_path: Path,
        target_version: Version,
        upstream_versions: Mapping[NormalizedName, Version],
    ) -> bool:
        """Apply any required metadata mutations before committing/tagging."""

    @abstractmethod
    def materialize_release(
        self,
        step: SubmoduleSyncStep,
        resolved_versions: Mapping[NormalizedName, Version],
        options: ReleaseExecutionOptions,
    ) -> str:
        """Materialize any commit/tag mutations and return the resulting submodule SHA."""


@dataclass(frozen=True)
class AlreadyReleasedDisposition(SubmoduleReleaseDisposition):
    """Published inputs match v{declared_version} and dependency ranges admit upstream."""

    @property
    def status_label(self) -> str:
        return "already_released"

    def prepare_release_tree(
        self,
        pyproject_path: Path,
        target_version: Version,
        upstream_versions: Mapping[NormalizedName, Version],
    ) -> bool:
        del pyproject_path, target_version, upstream_versions
        return False

    def materialize_release(
        self,
        step: SubmoduleSyncStep,
        resolved_versions: Mapping[NormalizedName, Version],
        options: ReleaseExecutionOptions,
    ) -> str:
        del resolved_versions, options
        return step.origin_main_sha


class _TagPublishingDisposition(SubmoduleReleaseDisposition):
    """Shared tag-cutting and PyPI publication workflow for dirty or untagged packages."""

    def materialize_release(
        self,
        step: SubmoduleSyncStep,
        resolved_versions: Mapping[NormalizedName, Version],
        options: ReleaseExecutionOptions,
    ) -> str:
        sub_root = step.submodule_path
        pyproject_path = sub_root / "pyproject.toml"
        base_sha = step.origin_main_sha
        if options.fetch:
            _run_git(sub_root, "fetch", "origin", "main", "--tags", "--quiet")
            base_sha = _run_git(sub_root, "rev-parse", "origin/main")
        _run_git(sub_root, "checkout", "-B", "main", base_sha, "--quiet")
        modified = self.prepare_release_tree(
            pyproject_path,
            step.planned_version,
            resolved_versions,
        )
        if modified:
            if options.push:
                _refresh_tracked_uv_lock_if_present(sub_root)
            _run_git(sub_root, "add", "-A")
            _run_git(
                sub_root,
                "commit",
                "-m",
                f"Release {step.name} {step.planned_version}",
            )
        release_sha = _run_git(sub_root, "rev-parse", "HEAD")
        tag_name = f"v{step.planned_version}"
        if not _tag_exists(sub_root, tag_name):
            _run_git(
                sub_root,
                "tag",
                "-a",
                tag_name,
                "-m",
                f"Release {step.name} {step.planned_version}",
            )
        if options.push:
            if modified:
                _run_git(sub_root, "push", "origin", "main")
            _run_git(sub_root, "push", "origin", f"refs/tags/{tag_name}")
            probe = options.waiter(
                step.name,
                str(step.planned_version),
                timeout_seconds=options.timeout_seconds,
                poll_interval_seconds=options.poll_interval_seconds,
            )
            if probe.available:
                return release_sha
            raise RuntimeError(
                f"PyPI publication did not complete for {step.name}=={step.planned_version}: "
                f"{probe.detail}"
            )
        return release_sha


@dataclass(frozen=True)
class UntaggedDeclaredVersionDisposition(_TagPublishingDisposition):
    """origin/main already incremented its declared version ahead of Git tags."""

    @property
    def status_label(self) -> str:
        return "tag_declared_version"

    def prepare_release_tree(
        self,
        pyproject_path: Path,
        target_version: Version,
        upstream_versions: Mapping[NormalizedName, Version],
    ) -> bool:
        del target_version
        return raise_first_party_floors(
            pyproject_path,
            upstream_versions,
            tighten_existing_compatible=True,
        )


@dataclass(frozen=True)
class PatchBumpDisposition(_TagPublishingDisposition):
    """origin/main has new published inputs (or an incompatible floor) past v{declared_version}."""

    changed_paths: tuple[str, ...]

    def target_version(self, declared_version: Version) -> Version:
        return next_patch_version(declared_version)

    @property
    def status_label(self) -> str:
        return "bump_patch_and_tag"

    def prepare_release_tree(
        self,
        pyproject_path: Path,
        target_version: Version,
        upstream_versions: Mapping[NormalizedName, Version],
    ) -> bool:
        floors_changed = raise_first_party_floors(
            pyproject_path,
            upstream_versions,
            tighten_existing_compatible=True,
        )
        touched = write_package_version(pyproject_path, target_version)
        return floors_changed or bool(touched)


@dataclass(frozen=True)
class SubmoduleSyncStep:
    """One topologically ordered submodule synchronization and release decision."""

    name: str
    canonical_name: NormalizedName
    submodule_path: Path
    recorded_sha: str
    origin_main_sha: str
    declared_version: Version
    planned_version: Version
    disposition: SubmoduleReleaseDisposition

    @property
    def gitlink_changed(self) -> bool:
        return self.recorded_sha != self.origin_main_sha

    def with_recorded_sha(self, recorded_sha: str) -> SubmoduleSyncStep:
        return replace(self, recorded_sha=recorded_sha)

    def with_origin_main_sha(self, origin_main_sha: str) -> SubmoduleSyncStep:
        return replace(self, origin_main_sha=origin_main_sha)

    def to_summary_row(self) -> dict[str, object]:
        return {
            "name": self.name,
            "submodule": str(self.submodule_path.name),
            "recorded_sha": self.recorded_sha[:12],
            "origin_main_sha": self.origin_main_sha[:12],
            "gitlink_changed": self.gitlink_changed,
            "declared_version": str(self.declared_version),
            "planned_version": str(self.planned_version),
            "status": self.disposition.status_label,
        }


def _select_disposition(
    candidate: ReleaseCandidate,
    origin_main_sha: str,
    planned_versions: Mapping[NormalizedName, Version],
) -> SubmoduleReleaseDisposition:
    repo_path = candidate.path.parent
    tag_name = f"v{candidate.version}"
    if not _tag_exists(repo_path, tag_name):
        return UntaggedDeclaredVersionDisposition()

    changed_paths = _published_inputs_changed_since_tag(
        repo_path,
        tag_name,
        origin_main_sha,
    )
    if changed_paths:
        return PatchBumpDisposition(changed_paths=changed_paths)

    for requirement in candidate.dependencies:
        dep_key = canonicalize_name(requirement.name)
        if dep_key not in planned_versions:
            continue
        dep_version = planned_versions[dep_key]
        dep_candidate = ReleaseCandidate(
            name=requirement.name,
            version=dep_version,
            dependencies=(),
            path=candidate.path,
        )
        if CandidateRequirementCompatibility(
            requirement, dep_candidate
        ).accepts_candidate:
            continue
        return PatchBumpDisposition(changed_paths=("pyproject.toml",))

    return AlreadyReleasedDisposition()


def _is_selected(
    canonical_name: NormalizedName,
    selected_names: Collection[NormalizedName],
) -> bool:
    return not selected_names or canonical_name in selected_names


def fetch_submodules_origin_main(
    repo_root: Path = REPO_ROOT,
    *,
    selected_names: Collection[NormalizedName] = (),
) -> None:
    """Fetch origin/main and tags for every selected first-party submodule."""

    for pyproject_path in sorted((repo_root / "external").glob("*/pyproject.toml")):
        candidate = read_release_candidate(pyproject_path)
        if not _is_selected(candidate.canonical_name, selected_names):
            continue
        _run_git(pyproject_path.parent, "fetch", "origin", "main", "--tags", "--quiet")


def sync_submodules_to_origin_main(
    repo_root: Path = REPO_ROOT,
    *,
    fetch: bool = True,
    selected_names: Collection[NormalizedName] = (),
) -> tuple[SubmoduleSyncStep, ...]:
    """Detach or fast-forward local submodule checkouts to origin/main and return the plan."""

    if fetch:
        fetch_submodules_origin_main(repo_root, selected_names=selected_names)

    recorded_shas: dict[Path, str] = {}
    for pyproject_path in sorted((repo_root / "external").glob("*/pyproject.toml")):
        candidate = read_release_candidate(pyproject_path)
        sub_root = pyproject_path.parent
        recorded_shas[sub_root] = _run_git(sub_root, "rev-parse", "HEAD")
        if _is_selected(candidate.canonical_name, selected_names):
            _run_git(sub_root, "checkout", "--detach", "origin/main", "--quiet")

    ordered = topological_candidates(discover_local_projects(repo_root))
    planned_versions: dict[NormalizedName, Version] = {}
    steps: list[SubmoduleSyncStep] = []

    for candidate in ordered:
        sub_root = candidate.path.parent
        if not _is_selected(candidate.canonical_name, selected_names):
            origin_sha = recorded_shas[sub_root]
            disposition: SubmoduleReleaseDisposition = AlreadyReleasedDisposition()
        else:
            origin_sha = _run_git(sub_root, "rev-parse", "origin/main")
            disposition = _select_disposition(candidate, origin_sha, planned_versions)

        target_version = disposition.target_version(candidate.version)
        planned_versions[candidate.canonical_name] = target_version
        steps.append(
            SubmoduleSyncStep(
                name=candidate.name,
                canonical_name=candidate.canonical_name,
                submodule_path=sub_root,
                recorded_sha=recorded_shas[sub_root],
                origin_main_sha=origin_sha,
                declared_version=candidate.version,
                planned_version=target_version,
                disposition=disposition,
            )
        )
    return tuple(steps)


def plan_origin_main_sync(
    repo_root: Path = REPO_ROOT,
    *,
    fetch: bool = True,
    selected_names: Collection[NormalizedName] = (),
) -> tuple[SubmoduleSyncStep, ...]:
    """Compute the topological origin/main release plan without leaving submodule HEADs altered."""

    if fetch:
        fetch_submodules_origin_main(repo_root, selected_names=selected_names)

    original_shas = {
        pyproject_path.parent: _run_git(pyproject_path.parent, "rev-parse", "HEAD")
        for pyproject_path in sorted((repo_root / "external").glob("*/pyproject.toml"))
    }
    try:
        steps = sync_submodules_to_origin_main(
            repo_root,
            fetch=False,
            selected_names=selected_names,
        )
    finally:
        for sub_root, original_sha in original_shas.items():
            _run_git(sub_root, "checkout", "--detach", original_sha, "--quiet")

    return tuple(
        step.with_recorded_sha(original_shas[step.submodule_path]) for step in steps
    )


def execute_topological_releases(
    repo_root: Path = REPO_ROOT,
    *,
    fetch: bool = True,
    push: bool = False,
    timeout_seconds: float = 600.0,
    poll_interval_seconds: float = 5.0,
    selected_names: Collection[NormalizedName] = (),
    waiter: Callable[..., PyPIReleaseProbe] = wait_for_release,
) -> tuple[SubmoduleSyncStep, ...]:
    """Advance submodules to origin/main, bump/tag dirty packages in DAG order, and update root floors."""

    steps = sync_submodules_to_origin_main(
        repo_root,
        fetch=fetch,
        selected_names=selected_names,
    )
    py_compat_errors = validate_requires_python_compatibility(repo_root)
    if py_compat_errors:
        raise RuntimeError(
            "Cross-package requires-python incompatibility detected before release:\n"
            + "\n".join(py_compat_errors)
        )

    options = ReleaseExecutionOptions(
        fetch=fetch,
        push=push,
        timeout_seconds=timeout_seconds,
        poll_interval_seconds=poll_interval_seconds,
        waiter=waiter,
    )
    resolved_versions: dict[NormalizedName, Version] = {}
    completed: list[SubmoduleSyncStep] = []

    for step in steps:
        release_sha = step.disposition.materialize_release(
            step,
            resolved_versions,
            options,
        )
        resolved_versions[step.canonical_name] = step.planned_version
        completed.append(step.with_origin_main_sha(release_sha))

    raise_first_party_floors(
        repo_root / "pyproject.toml",
        resolved_versions,
        tighten_existing_compatible=True,
    )
    if not selected_names:
        validation_errors = validate(repo_root)
        if validation_errors:
            raise RuntimeError(
                "Post-release floor validation failed:\n" + "\n".join(validation_errors)
            )
    return tuple(completed)


def _parse_selected_packages(raw_packages: str) -> frozenset[NormalizedName]:
    return frozenset(
        canonicalize_name(token.strip())
        for token in raw_packages.split(",")
        if token.strip()
    )


def _run_plan_command(args: argparse.Namespace) -> tuple[SubmoduleSyncStep, ...]:
    return plan_origin_main_sync(
        REPO_ROOT,
        fetch=args.fetch,
        selected_names=_parse_selected_packages(args.packages),
    )


def _run_sync_command(args: argparse.Namespace) -> tuple[SubmoduleSyncStep, ...]:
    return sync_submodules_to_origin_main(
        REPO_ROOT,
        fetch=args.fetch,
        selected_names=_parse_selected_packages(args.packages),
    )


def _run_release_command(args: argparse.Namespace) -> tuple[SubmoduleSyncStep, ...]:
    return execute_topological_releases(
        REPO_ROOT,
        fetch=args.fetch,
        push=args.push,
        timeout_seconds=args.timeout_seconds,
        poll_interval_seconds=args.poll_interval_seconds,
        selected_names=_parse_selected_packages(args.packages),
    )


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    command_specs: tuple[
        tuple[str, str, Callable[[argparse.Namespace], tuple[SubmoduleSyncStep, ...]]],
        ...,
    ] = (
        (
            "plan",
            "Inspect origin/main drift and topological release requirements",
            _run_plan_command,
        ),
        (
            "sync",
            "Checkout origin/main across submodules locally without cutting tags",
            _run_sync_command,
        ),
        (
            "release",
            "Execute topological version bumps, annotated tags, and root floor updates",
            _run_release_command,
        ),
    )

    for command_name, help_text, handler in command_specs:
        sub = subparsers.add_parser(command_name, help=help_text)
        sub.set_defaults(handler=handler)
        sub.add_argument(
            "--no-fetch",
            dest="fetch",
            action="store_false",
            default=True,
            help="Use existing local origin/main refs and tags without network fetch.",
        )
        sub.add_argument(
            "--packages",
            default="",
            help="Optional comma-separated subset of first-party package names.",
        )
        sub.add_argument(
            "--json",
            action="store_true",
            help="Emit machine-readable JSON summary.",
        )
        if command_name == "release":
            sub.add_argument(
                "--push",
                action="store_true",
                help="Push release commits and annotated v* tags to origin and wait for PyPI.",
            )
            sub.add_argument(
                "--timeout-seconds",
                type=positive_number,
                default=600.0,
            )
            sub.add_argument(
                "--poll-interval-seconds",
                type=positive_number,
                default=5.0,
            )

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    handler: Callable[[argparse.Namespace], tuple[SubmoduleSyncStep, ...]] = (
        args.handler
    )
    steps = handler(args)

    if args.json:
        print(json.dumps([step.to_summary_row() for step in steps], indent=2))
    else:
        for step in steps:
            sha_note = (
                f"{step.recorded_sha[:7]} -> {step.origin_main_sha[:7]}"
                if step.gitlink_changed
                else f"{step.origin_main_sha[:7]} (unchanged)"
            )
            ver_note = (
                f"{step.declared_version} -> {step.planned_version}"
                if step.declared_version != step.planned_version
                else f"{step.planned_version}"
            )
            print(
                f"{step.name:20s} | {sha_note:20s} | {ver_note:18s} | {step.disposition.status_label}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

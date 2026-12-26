from __future__ import annotations

import subprocess
from pathlib import Path

from packaging.utils import canonicalize_name
from packaging.version import Version

from scripts.sync_first_party_main import (
    AlreadyReleasedDisposition,
    PatchBumpDisposition,
    UntaggedDeclaredVersionDisposition,
    execute_topological_releases,
    plan_origin_main_sync,
    rewrite_requirement_floor,
    topological_candidates,
    validate_requires_python_compatibility,
    write_package_version,
)
from scripts.validate_local_release_floors import ReleaseCandidate, validate


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ("git", "-C", str(repo), *args),
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def _init_git_package(
    root: Path,
    *,
    name: str,
    import_name: str,
    version: str,
    dependencies: tuple[str, ...] = (),
    hatch_dynamic: bool = False,
) -> tuple[Path, Path]:
    bare = root.parent / f"{root.name}-origin.git"
    subprocess.run(
        ("git", "init", "--bare", "-b", "main", str(bare)),
        check=True,
        capture_output=True,
    )
    root.mkdir(parents=True)
    _git(root, "init", "-b", "main")
    _git(root, "config", "user.name", "Test")
    _git(root, "config", "user.email", "test@example.com")
    _git(root, "remote", "add", "origin", str(bare))

    pkg_dir = root / "src" / import_name
    pkg_dir.mkdir(parents=True)
    (pkg_dir / "__init__.py").write_text(
        f'__version__ = "{version}"\n', encoding="utf-8"
    )

    deps_toml = ", ".join(f'"{dep}"' for dep in dependencies)
    if hatch_dynamic:
        pyproject = (
            '[build-system]\nrequires = ["hatchling"]\nbuild-backend = "hatchling.build"\n\n'
            f'[project]\nname = "{name}"\ndynamic = ["version"]\ndependencies = [{deps_toml}]\n\n'
            f'[tool.hatch.version]\npath = "src/{import_name}/__init__.py"\n'
        )
    else:
        pyproject = (
            '[build-system]\nrequires = ["setuptools>=77.0"]\nbuild-backend = "setuptools.build_meta"\n\n'
            f'[project]\nname = "{name}"\nversion = "{version}"\ndependencies = [{deps_toml}]\n'
        )
    (root / "pyproject.toml").write_text(pyproject, encoding="utf-8")
    _git(root, "add", "-A")
    _git(root, "commit", "-m", f"Initial {name} {version}")
    _git(root, "tag", "-a", f"v{version}", "-m", f"Release {name} {version}")
    _git(root, "push", "-u", "origin", "main", "--tags")
    return root, bare


def test_topological_candidates_orders_dependencies_before_dependents() -> None:
    leaf = ReleaseCandidate("alpha", Version("0.1.0"), (), Path("a/pyproject.toml"))
    mid = ReleaseCandidate(
        "beta",
        Version("0.2.0"),
        (
            __import__("packaging.requirements", fromlist=["Requirement"]).Requirement(
                "alpha>=0.1.0"
            ),
        ),
        Path("b/pyproject.toml"),
    )
    top = ReleaseCandidate(
        "gamma",
        Version("0.3.0"),
        (
            __import__("packaging.requirements", fromlist=["Requirement"]).Requirement(
                "beta>=0.2.0"
            ),
        ),
        Path("c/pyproject.toml"),
    )
    ordered = topological_candidates((top, mid, leaf))
    assert [item.name for item in ordered] == ["alpha", "beta", "gamma"]


def test_rewrite_requirement_floor_preserves_extras_caps_and_markers() -> None:
    targets = {
        canonicalize_name("arraybridge"): Version("0.5.3"),
        canonicalize_name("arraypipe"): Version("0.50.15"),
    }
    assert (
        rewrite_requirement_floor(
            "arraybridge>=0.5.0,<0.6",
            targets,
            tighten_existing_compatible=True,
        )
        == "arraybridge>=0.5.3,<0.6"
    )
    assert (
        rewrite_requirement_floor(
            "arraypipe[mcp,qt]>=0.50.14; python_version >= '3.12'",
            targets,
            tighten_existing_compatible=True,
        )
        == 'arraypipe[mcp,qt]>=0.50.15; python_version >= "3.12"'
        or rewrite_requirement_floor(
            "arraypipe[mcp,qt]>=0.50.14; python_version >= '3.12'",
            targets,
            tighten_existing_compatible=True,
        )
        == 'arraypipe[mcp,qt]>=0.50.15; python_version >= "3.12"'
    )


def test_plan_and_execute_topological_releases_end_to_end(tmp_path: Path) -> None:
    workspace = tmp_path / "openhcs"
    ext_root = workspace / "external"
    ext_root.mkdir(parents=True)

    alpha, _ = _init_git_package(
        ext_root / "alpha",
        name="alpha",
        import_name="alpha",
        version="0.1.0",
        hatch_dynamic=True,
    )
    beta, _ = _init_git_package(
        ext_root / "beta",
        name="beta",
        import_name="beta",
        version="0.2.0",
        dependencies=("alpha>=0.1.0,<0.2",),
        hatch_dynamic=False,
    )
    gamma, _ = _init_git_package(
        ext_root / "gamma",
        name="gamma",
        import_name="gamma",
        version="0.3.0",
        dependencies=("alpha>=0.1.0",),
        hatch_dynamic=False,
    )
    (workspace / "pyproject.toml").write_text(
        '[build-system]\nrequires = ["setuptools>=77.0", "beta>=0.2.0"]\n'
        'build-backend = "setuptools.build_meta"\n\n'
        '[project]\nname = "openhcs"\nversion = "0.8.13"\n'
        'dependencies = ["alpha>=0.1.0", "beta[qt]>=0.2.0", "gamma>=0.3.0"]\n',
        encoding="utf-8",
    )

    alpha_old = _git(alpha, "rev-parse", "HEAD")
    gamma_old = _git(gamma, "rev-parse", "HEAD")

    # Advance alpha src on origin/main, and advance gamma README only (no published-input diff)
    (alpha / "src" / "alpha" / "feature.py").write_text("VALUE = 1\n", encoding="utf-8")
    _git(alpha, "add", "-A")
    _git(alpha, "commit", "-m", "Add alpha feature")
    _git(alpha, "push", "origin", "main")
    _git(alpha, "checkout", "--detach", alpha_old)

    (gamma / "README.md").write_text("Docs only\n", encoding="utf-8")
    _git(gamma, "add", "-A")
    _git(gamma, "commit", "-m", "Docs update")
    _git(gamma, "push", "origin", "main")
    _git(gamma, "checkout", "--detach", gamma_old)

    planned = {step.name: step for step in plan_origin_main_sync(workspace)}
    assert isinstance(planned["alpha"].disposition, PatchBumpDisposition)
    assert planned["alpha"].planned_version == Version("0.1.1")
    assert isinstance(planned["beta"].disposition, AlreadyReleasedDisposition)
    assert isinstance(planned["gamma"].disposition, AlreadyReleasedDisposition)
    assert planned["gamma"].gitlink_changed is True

    # Also test write_package_version + UntaggedDeclaredVersionDisposition when pre-bumped
    _git(beta, "checkout", "main")
    write_package_version(beta / "pyproject.toml", Version("0.2.1"))
    _git(beta, "add", "-A")
    _git(beta, "commit", "-m", "Pre-bump beta 0.2.1")
    _git(beta, "push", "origin", "main")

    planned2 = {step.name: step for step in plan_origin_main_sync(workspace)}
    assert isinstance(planned2["beta"].disposition, UntaggedDeclaredVersionDisposition)
    assert planned2["beta"].planned_version == Version("0.2.1")

    completed = execute_topological_releases(workspace, push=False)
    assert {step.name: str(step.planned_version) for step in completed} == {
        "alpha": "0.1.1",
        "beta": "0.2.1",
        "gamma": "0.3.0",
    }
    assert validate(workspace) == ()
    assert _git(alpha, "cat-file", "-t", "refs/tags/v0.1.1") == "tag"
    assert _git(beta, "cat-file", "-t", "refs/tags/v0.2.1") == "tag"


def test_requires_python_incompatibility_aborts_before_tagging(tmp_path: Path) -> None:
    root = tmp_path / "openhcs"
    (root / "external").mkdir(parents=True)
    alpha_dir = root / "external" / "alpha-lib"
    _init_git_package(
        alpha_dir, name="alpha-lib", import_name="alpha_lib", version="0.1.0"
    )
    (alpha_dir / "pyproject.toml").write_text(
        '[project]\nname = "alpha-lib"\nversion = "0.1.0"\nrequires-python = ">=3.12"\ndependencies = []\n',
        encoding="utf-8",
    )
    (root / "pyproject.toml").write_text(
        '[project]\nname = "openhcs"\nversion = "0.8.14"\nrequires-python = ">=3.11,<3.15"\ndependencies = ["alpha-lib>=0.1.0"]\n',
        encoding="utf-8",
    )
    errors = validate_requires_python_compatibility(root)
    assert any("alpha-lib" in err and "3.11.0" in err for err in errors)

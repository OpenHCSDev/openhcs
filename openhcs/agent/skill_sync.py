"""Explicit, headless synchronisation of installed skills to a harness directory."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import tempfile
from collections.abc import Iterator
from dataclasses import asdict, dataclass
from pathlib import Path
from uuid import uuid4

from openhcs import __version__
from arraypipe.application import Application
from openhcs.agent.skill_bundle import (
    AGENT_PLUGIN_MANIFEST_PATH,
    AgentSkillBundle,
    path_is_redirected,
    unredirected_absolute_path,
)


@dataclass(frozen=True)
class SkillSyncReceipt:
    """Ownership and previous bytes, not an independent skill catalogue."""

    schema: str
    package_version: str
    files: dict[str, str]

    filename = ".openhcs-skill.json"
    schema_version = "openhcs.agent-skill.v1"

    @classmethod
    def for_source(cls, files: dict[str, str]) -> SkillSyncReceipt:
        return cls(cls.schema_version, __version__, files)

    @classmethod
    def read(cls, root: Path) -> SkillSyncReceipt:
        receipt = cls(**json.loads((root / cls.filename).read_text(encoding="utf-8")))
        if receipt.schema != cls.schema_version or not isinstance(receipt.files, dict):
            raise ValueError(f"Unrecognised skill ownership receipt: {root}")
        return receipt


@dataclass(frozen=True)
class SkillSyncResult:
    path: str
    status: str
    backup_path: str | None = None


class SkillSyncPartialFailure(RuntimeError):
    """A later publication failed after these outcomes were already produced."""

    def __init__(self, results: tuple[SkillSyncResult, ...], error: Exception):
        super().__init__(str(error))
        self.results = results


def _fingerprint(root: Path) -> dict[str, str]:
    unredirected_absolute_path(root)
    files: dict[str, str] = {}
    for path in sorted(root.rglob("*")):
        if path_is_redirected(path):
            raise ValueError(f"Refusing redirected skill resource: {path}")
        if (
            path.is_file()
            and path.relative_to(root).as_posix() != SkillSyncReceipt.filename
        ):
            files[path.relative_to(root).as_posix()] = hashlib.sha256(
                path.read_bytes()
            ).hexdigest()
    return files


def _verify_directory_identity(path: Path, expected: os.stat_result) -> None:
    unredirected_absolute_path(path)
    actual = path.stat()
    if (actual.st_dev, actual.st_ino) != (expected.st_dev, expected.st_ino):
        raise ValueError(f"Directory changed during sync; refusing publication: {path}")


def installed_skill_bundle() -> AgentSkillBundle:
    """Resolve the skill declaration carried by this installed environment."""
    return AgentSkillBundle.from_manifest(
        Application.active().knowledge_layout.repo_root() / AGENT_PLUGIN_MANIFEST_PATH
    )


def sync_skills(
    skills_directory: Path,
    *,
    dry_run: bool = False,
    bundle: AgentSkillBundle | None = None,
    managed_only: bool = False,
) -> tuple[SkillSyncResult, ...]:
    """Install absent skills or update unchanged managed copies; retain backups."""
    owner = bundle or installed_skill_bundle()
    owner.source_paths()  # Validate the complete source tree before any mutation.
    destination = unredirected_absolute_path(skills_directory)
    roots = owner.skill_roots()
    planned: list[tuple[Path, Path, SkillSyncReceipt, SkillSyncReceipt | None]] = []
    for source in roots:
        target = destination / source.name
        if managed_only and not (target / SkillSyncReceipt.filename).is_file():
            continue
        unredirected_absolute_path(target)
        if source.resolve().is_relative_to(
            target.resolve()
        ) or target.resolve().is_relative_to(source.resolve()):
            raise ValueError("Skill destination must not overlap its canonical source.")
        desired = SkillSyncReceipt.for_source(_fingerprint(source))
        previous = None
        if target.exists():
            try:
                previous = SkillSyncReceipt.read(target)
            except (OSError, ValueError, TypeError) as exc:
                raise ValueError(f"Unmanaged skill left unchanged: {target}") from exc
            if _fingerprint(target) != previous.files:
                raise ValueError(f"Locally modified skill left unchanged: {target}")
        planned.append((source, target, desired, previous))

    results: list[SkillSyncResult] = []
    try:
        # extend retains already-yielded outcomes if a later publication raises.
        results.extend(_sync_planned_skills(destination, planned, dry_run=dry_run))
    except Exception as exc:
        if results:
            raise SkillSyncPartialFailure(tuple(results), exc) from exc
        raise
    return tuple(results)


def _sync_planned_skills(
    destination: Path,
    planned: list[tuple[Path, Path, SkillSyncReceipt, SkillSyncReceipt | None]],
    *,
    dry_run: bool,
) -> Iterator[SkillSyncResult]:
    """Yield each completed outcome before attempting the next publication."""
    for source, target, desired, previous in planned:
        if previous == desired:
            yield SkillSyncResult(str(target), "unchanged")
            continue
        status = "installed" if previous is None else "updated"
        if dry_run:
            planned_status = "would_install" if previous is None else "would_update"
            yield SkillSyncResult(str(target), planned_status)
            continue
        destination.mkdir(parents=True, exist_ok=True)
        unredirected_absolute_path(target)
        destination_identity = destination.stat()
        stage = Path(tempfile.mkdtemp(prefix=f".{source.name}-", dir=destination))
        stage_identity = stage.stat()
        backup = None
        try:
            shutil.copytree(source, stage, dirs_exist_ok=True)
            unredirected_absolute_path(target)
            _verify_directory_identity(destination, destination_identity)
            _verify_directory_identity(stage, stage_identity)
            if _fingerprint(stage) != desired.files:
                raise ValueError(
                    "Skill source changed during staging; refusing publication."
                )
            _verify_directory_identity(stage, stage_identity)
            (stage / SkillSyncReceipt.filename).write_text(
                json.dumps(asdict(desired), indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
            )
            if previous is not None:
                if (
                    SkillSyncReceipt.read(target) != previous
                    or _fingerprint(target) != previous.files
                ):
                    raise ValueError(
                        f"Skill changed during sync; left unchanged: {target}"
                    )
                backup = destination / f".{source.name}.openhcs-backup-{uuid4().hex}"
                _verify_directory_identity(destination, destination_identity)
                unredirected_absolute_path(target)
                os.replace(target, backup)
            elif os.path.lexists(target):
                raise ValueError(
                    f"Skill appeared during sync; left unchanged: {target}"
                )
            try:
                _verify_directory_identity(destination, destination_identity)
                _verify_directory_identity(stage, stage_identity)
                os.replace(stage, target)
            except (OSError, ValueError):
                if backup is not None:
                    _verify_directory_identity(destination, destination_identity)
                    unredirected_absolute_path(target)
                    os.replace(backup, target)
                raise
            yield SkillSyncResult(str(target), status, str(backup) if backup else None)
        finally:
            try:
                unredirected_absolute_path(stage)
                if stage.exists() and (stage.stat().st_dev, stage.stat().st_ino) == (
                    stage_identity.st_dev,
                    stage_identity.st_ino,
                ):
                    shutil.rmtree(stage)
            except ValueError:
                # Keep the original stage rather than cleaning through a
                # redirected parent into somebody else's directory.
                pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("sync",))
    parser.add_argument("--skills-dir", type=Path, required=True)
    parser.add_argument("--dry-run", action="store_true")
    arguments = parser.parse_args(argv)
    try:
        results = sync_skills(arguments.skills_dir, dry_run=arguments.dry_run)
    except SkillSyncPartialFailure as exc:
        print(
            json.dumps(
                {
                    "ok": False,
                    "error": str(exc),
                    "results": [asdict(result) for result in exc.results],
                }
            )
        )
        return 1
    except (OSError, ValueError, TypeError, KeyError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}))
        return 1
    print(
        json.dumps(
            {
                "ok": True,
                "package_version": __version__,
                "results": [asdict(result) for result in results],
            }
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

"""Authenticode-sign native Windows binaries inside built Python wheels.

Unpacks each ``.whl``, signs every ``.pyd``, ``.dll``, and ``.exe`` member with
``packaging/installers/windows/Sign-Installer.ps1``, recomputes the PEP 427
``*.dist-info/RECORD`` hashes and byte sizes, and repacks the wheel in place.
"""

from __future__ import annotations

import argparse
import base64
import csv
import hashlib
import io
import subprocess
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path, PurePosixPath
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

NATIVE_BINARY_SUFFIXES: frozenset[str] = frozenset({".pyd", ".dll", ".exe"})


def _record_hash(payload: bytes) -> str:
    digest = hashlib.sha256(payload).digest()
    encoded = base64.urlsafe_b64encode(digest).rstrip(b"=").decode("ascii")
    return f"sha256={encoded}"


def _find_record_member(members: Sequence[str]) -> str:
    record_members = [
        member
        for member in members
        if member.endswith("/RECORD")
        and len(PurePosixPath(member).parts) == 2
        and PurePosixPath(member).parts[0].endswith(".dist-info")
    ]
    if len(record_members) != 1:
        raise ValueError(
            f"Expected exactly one *.dist-info/RECORD entry in wheel, found: {record_members}"
        )
    return record_members[0]


def _sign_with_powershell(signer_script: Path, artifact_path: Path) -> None:
    completed = subprocess.run(
        [
            "pwsh",
            "-NoProfile",
            "-File",
            str(signer_script),
            "-ArtifactPath",
            str(artifact_path),
        ],
        check=False,
    )
    if completed.returncode != 0:
        raise RuntimeError(
            f"Authenticode signing failed for {artifact_path} (exit code {completed.returncode})."
        )


def sign_wheel(
    wheel_path: Path,
    *,
    signer: Callable[[Path], None],
    require_binaries: bool = True,
) -> tuple[str, ...]:
    """Sign all native PE binaries inside ``wheel_path`` and refresh RECORD."""
    resolved_wheel = wheel_path.resolve()
    signed_members: list[str] = []

    with tempfile.TemporaryDirectory(prefix="openhcs-wheel-sign-") as temp_root_str:
        temp_root = Path(temp_root_str)
        repacked_wheel = temp_root / resolved_wheel.name

        with ZipFile(resolved_wheel, "r") as source_zip:
            infos = source_zip.infolist()
            record_member = _find_record_member([info.filename for info in infos])
            record_rows: list[tuple[str, str, str]] = []

            with ZipFile(repacked_wheel, "w", compression=ZIP_DEFLATED) as target_zip:
                for info in infos:
                    if info.filename == record_member:
                        continue
                    if info.is_dir():
                        target_zip.writestr(info, b"")
                        continue

                    payload = source_zip.read(info.filename)
                    suffix = PurePosixPath(info.filename).suffix.lower()
                    if suffix in NATIVE_BINARY_SUFFIXES:
                        staged_binary = temp_root / "binaries" / info.filename
                        staged_binary.parent.mkdir(parents=True, exist_ok=True)
                        staged_binary.write_bytes(payload)
                        signer(staged_binary)
                        payload = staged_binary.read_bytes()
                        signed_members.append(info.filename)

                    new_info = ZipInfo(info.filename, date_time=info.date_time)
                    new_info.compress_type = info.compress_type
                    new_info.external_attr = info.external_attr
                    new_info.create_system = info.create_system
                    target_zip.writestr(new_info, payload)
                    record_rows.append(
                        (info.filename, _record_hash(payload), str(len(payload)))
                    )

                if require_binaries and not signed_members:
                    raise RuntimeError(
                        f"No Windows native binaries ({sorted(NATIVE_BINARY_SUFFIXES)}) "
                        f"found in {resolved_wheel.name}"
                    )

                record_rows.append((record_member, "", ""))
                record_buffer = io.StringIO()
                writer = csv.writer(record_buffer, lineterminator="\n")
                writer.writerows(record_rows)
                record_info = source_zip.getinfo(record_member)
                new_record_info = ZipInfo(
                    record_member, date_time=record_info.date_time
                )
                new_record_info.compress_type = record_info.compress_type
                new_record_info.external_attr = record_info.external_attr
                new_record_info.create_system = record_info.create_system
                target_zip.writestr(
                    new_record_info, record_buffer.getvalue().encode("utf-8")
                )

        repacked_wheel.replace(resolved_wheel)

    return tuple(signed_members)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "wheels",
        nargs="+",
        type=Path,
        help="Windows .whl files whose native binaries should be signed in place.",
    )
    parser.add_argument(
        "--signer-script",
        type=Path,
        default=Path("packaging/installers/windows/Sign-Installer.ps1"),
        help="Path to the Authenticode PowerShell signing script.",
    )
    args = parser.parse_args(argv)
    signer_script = args.signer_script.resolve()
    if not signer_script.is_file():
        raise FileNotFoundError(f"Signer script not found: {signer_script}")

    for wheel in args.wheels:
        signed = sign_wheel(
            wheel,
            signer=lambda artifact: _sign_with_powershell(signer_script, artifact),
        )
        print(f"Signed {len(signed)} native binaries in {wheel.name}: {', '.join(signed)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

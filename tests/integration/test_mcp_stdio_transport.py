import asyncio
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest
from mcp import StdioServerParameters

from arraypipe.mcp.stdio_client_session import StdioClientSession


def test_mcp_stdio_bootstrap_failure_keeps_transport_open(tmp_path):
    """Original bootstrap assertions, with source ABI admission in its owner."""
    loader = Path(__file__).resolve().parents[2] / "docs/validation/mcp-affine-inspection-436-20261002/source_fixture.py"
    (tmp_path / "sitecustomize.py").write_text(
        "\n".join((
            "import runpy",
            f"runpy.run_path({str(loader)!r})['load_readonly_native_extensions']()",
            "import openhcs", "import arraypipe.mcp.server as openhcs_mcp_server",
            "",
            "def fail_build_server(**kwargs):",
            "    del kwargs",
            "    raise RuntimeError('stdio construction failed')",
            "",
            "openhcs_mcp_server.build_server = fail_build_server",
        ))
    )
    pythonpath_parts = [str(tmp_path)]
    current_pythonpath = os.environ.get("PYTHONPATH")
    if current_pythonpath is not None:
        pythonpath_parts.append(current_pythonpath)
    child_environment = {
        name: value for name, value in os.environ.items()
        if not name.startswith("COV_CORE_") and name != "COVERAGE_PROCESS_START"
    }

    async def call_stdio_server():
        parameters = StdioServerParameters(
            command=sys.executable, args=("-m", "openhcs.mcp"),
            env={**child_environment, "PYTHONPATH": os.pathsep.join(pythonpath_parts)},
        )
        async with StdioClientSession.transport(parameters) as (read_stream, write_stream):
            async with StdioClientSession(read_stream, write_stream) as session:
                await asyncio.wait_for(session.initialize(), timeout=5)
                health = await asyncio.wait_for(session.call_tool("openhcs_health_check", {}), timeout=5)
                failure = await asyncio.wait_for(session.call_tool("openhcs_bootstrap_failure", {}), timeout=5)
                return health, failure

    health, failure = asyncio.run(call_stdio_server())
    health_payload = json.loads(health.content[0].text)
    failure_payload = json.loads(failure.content[0].text)
    assert health_payload["schema_version"] == "openhcs.mcp.bootstrap.v1"
    assert health_payload["ok"] is False
    assert health_payload["status"] == "unavailable"
    assert health_payload["phase"] == "build_server"
    assert health_payload["message"] == "stdio construction failed"
    assert failure_payload == health_payload


def test_stdio_transport_reserves_protocol_stdout_for_persistent_session(
    tmp_path: Path,
) -> None:
    server_script = tmp_path / "noisy_mcp_server.py"
    server_script.write_text(
        """\
import os

from mcp.server.fastmcp import FastMCP

import openhcs  # the application whose server this transport carries
from arraypipe.mcp.bootstrap import McpStdioTransport


server = FastMCP("noisy-test")


@server.tool()
def emit_noise() -> dict[str, bool]:
    print("python stdout noise", flush=True)
    os.write(1, b"native stdout noise\\n")
    return {"ok": True}


@server.tool()
def health() -> dict[str, bool]:
    return {"ok": True}


with McpStdioTransport.reserve_process_stdio() as transport:
    transport.run(server)
""",
        encoding="utf-8",
    )
    stderr_path = tmp_path / "server.stderr.log"

    async def call_persistent_server() -> tuple[object, object]:
        child_environment = {
            name: value
            for name, value in os.environ.items()
            if not name.startswith("COV_CORE_") and name != "COVERAGE_PROCESS_START"
        }
        parameters = StdioServerParameters(
            command=sys.executable,
            args=(str(server_script),),
            env=child_environment,
        )
        with stderr_path.open("w", encoding="utf-8") as stderr:
            async with StdioClientSession.transport(parameters, errlog=stderr) as (
                read_stream,
                write_stream,
            ):
                async with StdioClientSession(read_stream, write_stream) as session:
                    await asyncio.wait_for(session.initialize(), timeout=5)
                    noisy = await asyncio.wait_for(
                        session.call_tool("emit_noise", {}),
                        timeout=5,
                    )
                    healthy = await asyncio.wait_for(
                        session.call_tool("health", {}),
                        timeout=5,
                    )
                    return noisy, healthy

    noisy, healthy = asyncio.run(call_persistent_server())

    assert noisy.structuredContent == {"ok": True}
    assert healthy.structuredContent == {"ok": True}
    stderr_text = stderr_path.read_text(encoding="utf-8")
    assert "python stdout noise" in stderr_text
    assert "native stdout noise" in stderr_text
    assert not any(
        line.startswith("{") and json.loads(line).get("jsonrpc") == "2.0"
        for line in stderr_text.splitlines()
    )


def test_stdio_transport_allows_cold_native_import_after_handshake(
    tmp_path: Path,
) -> None:
    """Import a native runtime while the transport awaits its next request.

    OpenHCS startup already loads SciPy; SQLite remains an actual cold native
    initialization rather than a second lookup of a preloaded scientific module.
    """
    candidate_modules = ["_codecs_jp", "_codecs_kr", "_codecs_cn", "_codecs_tw", "_lsprof", "_multibytecodec"]
    server_script = tmp_path / "cold_native_mcp_server.py"
    server_script.write_text(
        """\
import asyncio
import importlib
import sys

from mcp.server.fastmcp import FastMCP
import openhcs  # the application whose server this transport carries
from arraypipe.mcp.bootstrap import McpStdioTransport

server = FastMCP("cold-native-test")

@server.tool()
async def import_native(candidate_modules: list[str]) -> dict[str, bool]:
    module_name = next((name for name in candidate_modules if name not in sys.modules), None)
    assert module_name is not None, "Native import must actually be cold"
    # Let the protocol reader begin its next blocking pipe read first.
    await asyncio.sleep(0.2)
    module = await asyncio.to_thread(importlib.import_module, module_name)
    return {"imported": module.__name__ == module_name}

with McpStdioTransport.reserve_process_stdio() as transport:
    transport.run(server)
""",
        encoding="utf-8",
    )

    async def import_after_handshake():
        parameters = StdioServerParameters(
            command=sys.executable,
            args=(str(server_script),),
            env={
                name: value
                for name, value in os.environ.items()
                if not name.startswith("COV_CORE_") and name != "COVERAGE_PROCESS_START"
            },
        )
        with (tmp_path / "native.stderr.log").open("w", encoding="utf-8") as stderr:
            async with StdioClientSession.transport(parameters, errlog=stderr) as (reader, writer):
                async with StdioClientSession(reader, writer) as session:
                    await asyncio.wait_for(session.initialize(), timeout=10)
                    # No ping or second request may release a blocked native import.
                    return await asyncio.wait_for(
                        session.call_tool(
                            "import_native", {"candidate_modules": candidate_modules}
                        ),
                        timeout=20,
                    )

    result = asyncio.run(import_after_handshake())
    assert not result.isError
    assert result.structuredContent == {"imported": True}


@pytest.mark.parametrize("fail_inside", [False, True])
def test_stdio_channel_reservation_restores_process_handles(fail_inside: bool) -> None:
    script = """\
import os
import sys
import openhcs  # the application whose server this transport carries
from arraypipe.mcp.bootstrap import McpStdioTransport

original_streams = (sys.stdin, sys.stdout)
original_files = (os.fstat(0), os.fstat(1))
try:
    with McpStdioTransport.reserve_process_stdio() as transport:
        assert sys.stdin.read() == ""
        assert os.read(0, 1) == b""
        assert transport._protocol_stdin.readline() == "protocol input\\n"
        if sys.platform == "win32":
            import ctypes
            import msvcrt
            kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
            kernel32.GetStdHandle.argtypes = (ctypes.c_uint32,)
            kernel32.GetStdHandle.restype = ctypes.c_void_p
            assert kernel32.GetStdHandle(-10) == msvcrt.get_osfhandle(0)
        print("application diagnostic", flush=True)
        transport._protocol_stdout.write("protocol output\\n")
        if sys.argv[1] == "True":
            raise ValueError("expected failure")
except ValueError as exc:
    assert str(exc) == "expected failure"
assert (sys.stdin, sys.stdout) == original_streams
assert all(
    os.path.samestat(os.fstat(fd), original)
    for fd, original in enumerate(original_files)
)
print("restored", flush=True)
"""
    completed = subprocess.run(
        [sys.executable, "-c", script, str(fail_inside)],
        input="protocol input\n",
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert completed.returncode == 0, completed.stderr
    assert completed.stdout == "protocol output\nrestored\n"
    assert completed.stderr == "application diagnostic\n"


def test_stdio_stdout_restoration_survives_stdin_restoration_failure() -> None:
    script = """\
import os
import sys
from unittest.mock import patch
import openhcs  # the application whose server this transport carries
from arraypipe.mcp.bootstrap import McpStdioTransport

original_streams = (sys.stdin, sys.stdout)
original_stdout = os.fstat(1)
restore_started = False
restore_targets = []
real_dup2 = os.dup2

def fail_stdin_restoration(source, target):
    if restore_started:
        restore_targets.append(target)
        if target == 0:
            raise OSError("expected stdin restoration failure")
    return real_dup2(source, target)

try:
    with patch("os.dup2", fail_stdin_restoration):
        with McpStdioTransport.reserve_process_stdio():
            restore_started = True
except OSError as exc:
    assert str(exc) == "expected stdin restoration failure"
else:
    raise AssertionError("The restoration failure must remain visible")

assert restore_targets == [0, 1]
assert (sys.stdin, sys.stdout) == original_streams
assert os.path.samestat(os.fstat(1), original_stdout)
print("stdout restored", flush=True)
"""
    completed = subprocess.run(
        [sys.executable, "-c", script],
        input="",
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert completed.returncode == 0, completed.stderr
    assert completed.stdout == "stdout restored\n"
    assert completed.stderr == ""

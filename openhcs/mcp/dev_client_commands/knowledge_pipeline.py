"""OpenHCS-specific authoring-context command declaration."""

from __future__ import annotations

import argparse

from arraypipe.agent.authoring_context_declarations import AuthoringContextDeclaration
from arraypipe.agent.dto.authoring import AuthoringContextRequest
from arraypipe.mcp.dev_client_cli_models import PositionalOptionAlias
from arraypipe.mcp.dev_client_cli_options import McpToolArguments
from arraypipe.mcp.dev_client_commanding import SingleToolCommandSpec
from arraypipe.mcp.dev_client_wire_models import DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS
from python_introspect import JsonValue, to_jsonable

from openhcs.agent.capabilities import GetAuthoringContextCapability


class AuthoringContextCommandSpec(SingleToolCommandSpec):
    capability = GetAuthoringContextCapability
    default_timeout_seconds = DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "kind",
            nargs="?",
            choices=AuthoringContextDeclaration.allowed_values(),
            help="Authoring-context kind; positional alias for --kind.",
        )
        parser.add_argument(
            "--kind",
            "--topic",
            dest="kind_option",
            choices=AuthoringContextDeclaration.allowed_values(),
        )

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        kind = PositionalOptionAlias(
            positional=args.kind,
            option=args.kind_option,
            default=AuthoringContextRequest().kind,
            value_name="kind",
            option_name="--kind/--topic",
        ).resolve()
        return McpToolArguments.from_payload(
            to_jsonable(
                AuthoringContextRequest(
                    kind=kind,
                    max_chars=args.max_chars,
                )
            )
        )

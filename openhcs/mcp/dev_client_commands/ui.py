"""UI bridge command declarations."""

from __future__ import annotations

import argparse


from formbridge.services.window_snapshot import (
    WindowSnapshotCaptureScope,
    WindowSnapshotFrameCondition,
)

from formbridge.selection import AllItems, SelectionScope
from openhcs.agent.capability_declarations import agent_capabilities
from formbridge.bridge.dto import (
    UiActionInvokeRequest,
    UiCodeDocumentApplyRequest,
    UiCodeDocumentRequest,
    UiCodeDocumentValidationRequest,
    UiWidgetActionInvokeRequest,
    UiWidgetTreeRequest,
    UiWindowSnapshotRequest,
)
from openhcs.agent.ui_bridge_identities import DatasetListStateSurfaceIdentity
from openhcs.mcp.dev_client_cli_models import (
    McpDevToolCall,
    add_ui_connection_options,
)
from openhcs.mcp.dev_client_cli_options import (
    state_surface_tool_arguments,
    ui_request_tool_arguments,
    ui_tool_arguments,
)
from openhcs.mcp.dev_client_cli_parsers import (
    add_code_document_source_options,
    add_request_field_option,
    code_document_source_from_args,
    parse_json_object,
)
from openhcs.mcp.dev_client_commanding import (
    CapabilityBackedCommandSpec,
    McpDevCommandSpec,
    StdinSourceCommandSpec,
    UiBridgeCommandSpec,
)
from openhcs.mcp.dev_client_render_options import (
    JsonWidgetTree,
    OutlineWidgetTree,
    WidgetTreeOutputFormat,
)
from openhcs.mcp.dev_client_renderers.ui_bridge import UiSmokeRenderer


class StateSurfaceCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_get_state_surface

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "surface_id",
            nargs="?",
            default=DatasetListStateSurfaceIdentity.require_value(),
        )
        parser.add_argument(
            "--selection-mode",
            choices=tuple(SelectionScope.__registry__),
            default=AllItems.name,
        )
        parser.add_argument("--base-revision-token")
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        return (
            McpDevToolCall(
                self.capability.name,
                state_surface_tool_arguments(
                    args,
                    surface_id=args.surface_id,
                    selection_mode=args.selection_mode,
                    base_revision_token=args.base_revision_token,
                ),
            ),
        )


class CallCommandSpec(McpDevCommandSpec):
    command = "call"
    help = "Call one MCP tool."

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("tool_name")
        parser.add_argument(
            "--arguments",
            default="{}",
            type=parse_json_object,
            help="JSON object passed as the MCP tool arguments.",
        )

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        return (
            McpDevToolCall(
                args.tool_name,
                args.arguments,
            ),
        )

    def render_compact(self, response, args: argparse.Namespace) -> str:
        command_spec = CapabilityBackedCommandSpec.for_capability_name(args.tool_name)
        if command_spec is None:
            return super().render_compact(response, args)
        return command_spec.render_call_result(response)


class CodeDocumentCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_get_code_document

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("document_id")
        parser.add_argument("--selection-mode", default="selected")
        cleanliness = parser.add_mutually_exclusive_group()
        cleanliness.add_argument(
            "--clean",
            dest="clean",
            action="store_true",
            default=True,
            help="Read sparse clean source.",
        )
        cleanliness.add_argument(
            "--full",
            dest="clean",
            action="store_false",
            help="Read full resolved source, including defaults and inherited values.",
        )
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiCodeDocumentRequest.from_fields(
            document_id=args.document_id,
            selection_mode=args.selection_mode,
            clean=args.clean,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                ui_request_tool_arguments(
                    args,
                    request,
                    timeout_ms=args.timeout_ms,
                ),
            ),
        )


class ValidateCodeDocumentCommandSpec(StdinSourceCommandSpec, CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_validate_code_document

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("document_id")
        add_code_document_source_options(parser)
        parser.add_argument("--base-revision-token")
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiCodeDocumentValidationRequest.from_fields(
            document_id=args.document_id,
            source=code_document_source_from_args(args),
            base_revision_token=args.base_revision_token,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                ui_request_tool_arguments(
                    args,
                    request,
                    timeout_ms=args.timeout_ms,
                ),
            ),
        )


class ApplyCodeDocumentCommandSpec(StdinSourceCommandSpec, CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_apply_code_document

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("document_id")
        add_code_document_source_options(parser)
        parser.add_argument("--base-revision-token", required=True)
        parser.add_argument(
            "--no-confirmation",
            action="store_true",
            help="Set require_confirmation=False and allow the mutation to proceed.",
        )
        parser.add_argument("--snapshot-label")
        parser.add_argument("--apply-if-time-traveling", action="store_true")
        parser.add_argument("--request-token")
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiCodeDocumentApplyRequest.from_fields(
            document_id=args.document_id,
            source=code_document_source_from_args(args),
            base_revision_token=args.base_revision_token,
            require_confirmation=not args.no_confirmation,
            snapshot_label=args.snapshot_label,
            apply_if_time_traveling=args.apply_if_time_traveling,
            request_token=args.request_token,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                ui_request_tool_arguments(
                    args,
                    request,
                    timeout_ms=args.timeout_ms,
                ),
            ),
        )


class InvokeActionCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_invoke_action

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("widget_id")
        parser.add_argument("action_id")
        parser.add_argument(
            "--target-scope-id",
            action="append",
            default=[],
            help="Target scope id from actions output; repeat for multiple targets.",
        )
        parser.add_argument("--observed-selection-revision-token")
        parser.add_argument("--request-token")
        parser.add_argument(
            "--no-confirmation",
            action="store_true",
            help="Set require_confirmation=False and allow confirmed actions to proceed.",
        )
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiActionInvokeRequest.from_fields(
            widget_id=args.widget_id,
            action_id=args.action_id,
            target_scope_ids=args.target_scope_id,
            observed_selection_revision_token=(args.observed_selection_revision_token),
            request_token=args.request_token,
            require_confirmation=not args.no_confirmation,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                ui_request_tool_arguments(
                    args,
                    request,
                    timeout_ms=args.timeout_ms,
                ),
            ),
        )


class InvokeWidgetActionCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_invoke_widget_action

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("window_id")
        parser.add_argument("path_id")
        parser.add_argument("--action-kind", default="auto")
        parser.add_argument("--target-index", type=int)
        parser.add_argument("--create-if-missing", action="store_true")
        parser.add_argument("--request-token")
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiWidgetActionInvokeRequest.from_fields(
            window_id=args.window_id,
            path_id=args.path_id,
            action_kind=args.action_kind,
            target_index=args.target_index,
            create_if_missing=args.create_if_missing,
            request_token=args.request_token,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                ui_request_tool_arguments(
                    args,
                    request,
                    timeout_ms=args.timeout_ms,
                ),
            ),
        )


class WidgetTreeCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_get_widget_tree

    def configure_json_option(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "--json",
            dest="output",
            action="store_const",
            const=JsonWidgetTree.name,
            help="Alias for --output json.",
        )

    def requests_json_output(self, args: argparse.Namespace) -> bool:
        return WidgetTreeOutputFormat.named(args.output).is_json

    @staticmethod
    def _effective_max_depth(args: argparse.Namespace) -> int | None:
        if args.max_depth is not None:
            return args.max_depth
        return 8

    @staticmethod
    def _effective_max_nodes(args: argparse.Namespace) -> int | None:
        if args.max_nodes is not None:
            return args.max_nodes
        return WidgetTreeOutputFormat.named(args.output).default_max_nodes

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("window_id")
        parser.add_argument("--maximum-text-length", type=int, default=120)
        parser.add_argument("--maximum-item-model-nodes", type=int, default=512)
        parser.add_argument("--max-depth", type=int)
        parser.add_argument("--max-nodes", type=int)
        parser.add_argument("--create-if-missing", action="store_true")
        parser.add_argument(
            "--output",
            choices=tuple(WidgetTreeOutputFormat.__registry__),
            default=OutlineWidgetTree.name,
            help="Render JSON or a clean indented widget outline.",
        )
        parser.add_argument(
            "--include-non-actionable",
            action="store_true",
            help="Include non-actionable widget branches instead of actionable paths only.",
        )
        parser.add_argument(
            "--actionable-only",
            action="store_true",
            help="Return only actionable widget paths.",
        )
        parser.add_argument(
            "--include-tree",
            action="store_true",
            help="Include the bounded nested widget tree in addition to actionable summaries.",
        )
        parser.add_argument(
            "--full-actions",
            action="store_true",
            help="Return full UiWidgetActionSummary rows instead of compact action rows.",
        )
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiWidgetTreeRequest.from_fields(
            window_id=args.window_id,
            create_if_missing=args.create_if_missing,
            maximum_text_length=args.maximum_text_length,
            maximum_item_model_nodes=args.maximum_item_model_nodes,
            actionable_only=(
                True
                if args.actionable_only
                else (
                    WidgetTreeOutputFormat.named(args.output).answer_shows_whole_tree(args)
                )
            ),
            include_tree=(
                args.include_tree
                or WidgetTreeOutputFormat.named(args.output).shows_whole_tree
            ),
            max_depth=self._effective_max_depth(args),
            max_nodes=self._effective_max_nodes(args),
        )
        arguments = ui_request_tool_arguments(
            args,
            request,
            timeout_ms=args.timeout_ms,
        )
        arguments["compact_actions"] = not args.full_actions
        return (
            McpDevToolCall(
                self.capability.name,
                arguments,
            ),
        )


class WindowSnapshotCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_snapshot_window

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument("window_id")
        add_request_field_option(
            parser,
            UiWindowSnapshotRequest,
            "output_dir_path",
            "--output-dir-path",
        )
        parser.add_argument(
            "--capture-scope",
            choices=tuple(scope.value for scope in WindowSnapshotCaptureScope),
            default=WindowSnapshotCaptureScope.WINDOW.value,
        )
        parser.add_argument("--create-if-missing", action="store_true")
        parser.add_argument(
            "--frame-condition",
            choices=tuple(
                condition.value for condition in WindowSnapshotFrameCondition
            ),
            default=WindowSnapshotFrameCondition.IMMEDIATE.value,
        )
        add_request_field_option(
            parser,
            UiWindowSnapshotRequest,
            "observation_timeout_s",
            "--observation-timeout-s",
        )
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        request = UiWindowSnapshotRequest.from_fields(
            window_id=args.window_id,
            output_dir_path=args.output_dir_path,
            capture_scope=args.capture_scope,
            create_if_missing=args.create_if_missing,
            frame_condition=args.frame_condition,
            observation_timeout_s=args.observation_timeout_s,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                ui_request_tool_arguments(
                    args,
                    request,
                    timeout_ms=args.timeout_ms,
                ),
            ),
        )


class UiSmokeCommandSpec(UiBridgeCommandSpec):
    command = "ui-smoke"
    help = "Call health plus UI bridge status, bridge list, and window list."

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        super().configure_parser(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        connection_arguments = ui_tool_arguments(args, timeout_ms=args.timeout_ms)
        return (
            McpDevToolCall(agent_capabilities.health_check.name, {}),
            McpDevToolCall(
                agent_capabilities.ui_bridge_status.name, connection_arguments
            ),
            McpDevToolCall(agent_capabilities.ui_list_bridges.name, {}),
            McpDevToolCall(
                agent_capabilities.ui_list_windows.name, connection_arguments
            ),
        )

    def render_compact(self, response, args: argparse.Namespace) -> str:

        del args
        return UiSmokeRenderer.render(response)

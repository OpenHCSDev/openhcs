"""Read-only plate folder inspection service for OpenHCS agents."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path

from polystore.base import ImageSamplingRequest
from zmqruntime.startup import EndpointStartupPhase, EndpointStartupStatus

from formbridge.contracts import AgentError, AgentWarning
from openhcs.agent.dto.common import SCHEMA_VERSION
from python_introspect import JsonObject
from openhcs.agent.dto.plate import (
    PlateFileQueryRequest,
    PlateFileQueryResult,
    PlateImageSampleRequest,
    PlateImageSampleResult,
    PlatePathInspectionRequest,
    PlatePathInspectionResult,
)
from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionBounds,
    PlateInspectionConfidence,
    PlateInspectionDefaults,
    PlateInspectionImageFileSummary,
    PlateInspectionImageRecordSummary,
    PlateInspectionIssueCode,
    PlateInspectionResultFilePreview,
    PlateInspectionResultFileRecordSummary,
    PlateInspectionResultFileSummary,
    PlateInspectionStatus,
)
from openhcs.agent.path_policy import AgentPathPolicy, AgentPathPolicyError
from openhcs.agent.services.plate_inspection_advice_policy import (
    PlateInspectionHandlerCandidateProjection,
    PlateInspectionWorkflowAdvicePolicy,
)
from openhcs.agent.services.plate_inspection_components import (
    _PLATE_METADATA_ERRORS,
    PlateInspectionBackendProjection,
    PlateInspectionComponentCollection,
    PlateInspectionComponentMetadataAccess,
    PlateInspectionComponentSummaryBuilder,
)
from openhcs.agent.services.plate_inspection_filename_parser import (
    PlateInspectionFilenameParser,
    PlateInspectionFileQueryProjection,
)
from openhcs.agent.services.plate_inspection_policies import (
    PlateInspectionContext,
    PlateInspectionFileManagerFactory,
    PlateInspectionParseCoverage,
    PlateInspectionPathPlanningConfigProvider,
    PlateInspectionStatusPolicy,
    PlateInspectionText,
    PlateInspectionWorkspacePreparationPolicy,
)
from openhcs.constants.constants import Backend
from openhcs.core.config.pipeline_config import PathPlanningConfig
from openhcs.core.dataset_sources.source import DatasetSourceChoice

_PLATE_INSPECTION_ERRORS: tuple[type[Exception], ...] = (
    AgentPathPolicyError,
    OSError,
    LookupError,
    ValueError,
    TypeError,
    RuntimeError,
)
from openhcs.core.plate.plate_image_records import PlateResultFileRecord
from openhcs.core.plate.plate_result_preview import PlateResultFilePreviewReader
from openhcs.core.plate.plate_image_sampler import PlateImageSampler
from openhcs.core.plate.plate_result_file_inventory import PlateResultFileInventory
from openhcs.core.plate.plate_image_inventory import (
    PlateFileKind,
    PlateFileInventory,
    PlateImageInventory,
)
from openhcs.core.plate.plate_file_inventory import PlateFileInventoryQuery
from openhcs.core.dataset_sources.source import DatasetSource
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.dataset_sources.metadata_component_values import AnalysisResultDirectory

from polystore.filemanager import FileManager


class PlateInspectionService:
    """Read local plate folders through OpenHCS microscope handlers."""

    def __init__(
        self,
        path_policy: AgentPathPolicy | None = None,
        filemanager_factory: PlateInspectionFileManagerFactory | None = None,
        path_config_provider: PlateInspectionPathPlanningConfigProvider | None = None,
    ) -> None:
        self._path_policy = path_policy or AgentPathPolicy.from_environment()
        self._filemanager_factory = (
            filemanager_factory or PlateInspectionFileManagerFactory()
        )
        self._path_config_provider = (
            path_config_provider or PlateInspectionPathPlanningConfigProvider()
        )
        self._metadata_access = PlateInspectionComponentMetadataAccess()
        self._filename_parser = PlateInspectionFilenameParser()
        self._component_builder = PlateInspectionComponentSummaryBuilder()
        self._status_policy = PlateInspectionStatusPolicy()
        self._preparation_policy = PlateInspectionWorkspacePreparationPolicy()
        self._workflow_advice_policy = PlateInspectionWorkflowAdvicePolicy()

    def inspect(
        self,
        request: PlatePathInspectionRequest,
    ) -> PlatePathInspectionResult:
        return self._inspect(request)

    def query_files(
        self,
        request: PlateFileQueryRequest,
    ) -> PlateFileQueryResult:
        return self._query_files(request)

    def sample_image(
        self,
        request: PlateImageSampleRequest,
    ) -> PlateImageSampleResult:
        return self._sample_image(request)

    def open_context(
        self,
        request: PlatePathInspectionRequest,
    ) -> tuple[
        PlateInspectionContext | None, tuple[AgentError, ...], tuple[AgentWarning, ...]
    ]:
        """Resolve the plate handler/filemanager context without querying files."""
        return self._open_context(request)

    def resolve_plate_path(
        self, plate_path: str
    ) -> tuple[Path | None, tuple[AgentError, ...]]:
        """Resolve and validate a local plate path without creating a handler."""
        return self._resolve_plate_path(plate_path)

    def resolve_readable_path(self, path: str) -> Path:
        """Resolve a readable resource through this service's injected policy."""
        return self._path_policy.assert_readable(path)

    def _open_context(
        self,
        request: PlatePathInspectionRequest,
    ) -> tuple[
        PlateInspectionContext | None, tuple[AgentError, ...], tuple[AgentWarning, ...]
    ]:
        plate_path, path_errors = self._resolve_plate_path(request.plate_path)
        if path_errors:
            return None, path_errors, ()
        if plate_path is None:
            raise RuntimeError("Plate path resolution returned no path and no error.")

        filemanager = self._filemanager_factory.create()
        try:
            handler = self._create_handler(request, plate_path, filemanager)
        except _PLATE_INSPECTION_ERRORS as exc:
            return (
                None,
                (
                    AgentError.from_exception(
                        PlateInspectionIssueCode.HANDLER_DETECTION_FAILED.value,
                        exc,
                        hint=PlateInspectionText.HANDLER_HINT,
                        path=str(plate_path),
                    ),
                ),
                (),
            )

        warnings: list[AgentWarning] = []
        parser = self._parser(handler, warnings, warn=True)
        return (
            PlateInspectionContext(
                plate_path=plate_path,
                filemanager=filemanager,
                handler=handler,
                parser=parser,
                warnings=tuple(warnings),
            ),
            (),
            tuple(warnings),
        )

    def _resolve_plate_path(
        self, plate_path: str
    ) -> tuple[Path | None, tuple[AgentError, ...]]:
        try:
            resolved_path = self.resolve_readable_path(plate_path)
            if not resolved_path.is_dir():
                return None, (
                    AgentError(
                        code=PlateInspectionIssueCode.PATH_NOT_DIRECTORY.value,
                        message=f"Plate path is not a directory: {resolved_path}",
                        hint=PlateInspectionText.DIRECTORY_HINT,
                        path=str(resolved_path),
                    ),
                )
        except AgentPathPolicyError as exc:
            return None, (
                AgentError.from_exception(
                    PlateInspectionIssueCode.PATH_POLICY_REJECTED.value,
                    exc,
                    hint=PlateInspectionText.LOCAL_PATH_HINT,
                    path=plate_path,
                ),
            )
        return resolved_path, ()

    def file_inventory(
        self,
        context: PlateInspectionContext,
        *,
        kind: PlateFileKind | None,
    ) -> tuple[PlateFileInventory, tuple[AgentWarning, ...]]:
        """Build a file inventory from an already resolved plate context."""
        warnings = list(context.warnings)
        inventory = self._plate_file_inventory_for_query(
            context.handler,
            context.plate_path,
            context.parser,
            context.filemanager,
            kind,
            warnings,
        )
        return inventory, tuple(warnings)

    def _query_files(
        self,
        request: PlateFileQueryRequest,
    ) -> PlateFileQueryResult:
        try:
            plate_path = self._path_policy.assert_readable(request.plate_path)
            if not plate_path.is_dir():
                return self._query_files_error(
                    request,
                    AgentError(
                        code=PlateInspectionIssueCode.PATH_NOT_DIRECTORY.value,
                        message=f"Plate path is not a directory: {plate_path}",
                        hint=PlateInspectionText.DIRECTORY_HINT,
                        path=str(plate_path),
                    ),
                    plate_path=plate_path,
                )
        except AgentPathPolicyError as exc:
            return self._query_files_error(
                request,
                AgentError.from_exception(
                    PlateInspectionIssueCode.PATH_POLICY_REJECTED.value,
                    exc,
                    hint=PlateInspectionText.LOCAL_PATH_HINT,
                    path=request.plate_path,
                ),
            )

        explicit_result = request.explicit_result_directory_query(self, plate_path)
        if explicit_result is not None:
            return explicit_result

        query_kind = request.kind
        can_use_result_only = self._can_use_result_only_fallback(request)
        if can_use_result_only and query_kind is not None and query_kind.is_result:
            result_only = self._result_only_query_files(
                request=request,
                plate_path=plate_path,
            )
            if result_only is not None and result_only.total_count:
                return result_only

        filemanager = self._filemanager_factory.create()
        if can_use_result_only and query_kind is not None and query_kind.is_image:
            result_only = self._result_only_query_files(
                request=request,
                plate_path=plate_path,
            )
            if (
                result_only is not None
                and self._has_disk_image_files(filemanager, plate_path) is False
            ):
                return result_only

        try:
            handler = self._create_handler(
                PlatePathInspectionRequest(
                    plate_path=str(plate_path),
                    source_format=request.source_format,
                    pattern_format=request.pattern_format,
                ),
                plate_path,
                filemanager,
            )
        except _PLATE_INSPECTION_ERRORS as exc:
            if query_kind is None or query_kind.is_result:
                result_only = self._result_only_query_files(
                    request=request,
                    plate_path=plate_path,
                    initial_warnings=(self._handler_detection_failed_warning(exc),),
                )
                if result_only is not None:
                    return result_only
            return self._query_files_error(
                request,
                AgentError.from_exception(
                    PlateInspectionIssueCode.HANDLER_DETECTION_FAILED.value,
                    exc,
                    hint=PlateInspectionText.HANDLER_HINT,
                    path=str(plate_path),
                ),
                plate_path=plate_path,
            )

        warnings: list[AgentWarning] = []
        parser = self._parser(
            handler,
            warnings,
            warn=(query_kind is None or not query_kind.is_result) or bool(request.component_filters),
        )
        file_inventory = self._plate_file_inventory_for_query(
            handler,
            plate_path,
            parser,
            filemanager,
            query_kind,
            warnings,
        )
        return self._query_files_from_inventory(
            request=request,
            plate_path=plate_path,
            file_inventory=file_inventory,
            detected_source_format=handler.source_name,
            handler_class=type(handler).__name__,
            parser_class=None if parser is None else type(parser).__name__,
            warnings=tuple(warnings),
        )

    @staticmethod
    def _can_use_result_only_fallback(request: PlateFileQueryRequest) -> bool:
        return (
            request.detects_source_format
            and request.pattern_format is None
            and not request.component_filters
        )

    def _query_explicit_result_directory(
        self,
        request: PlateFileQueryRequest,
        plate_path: Path,
    ) -> PlateFileQueryResult:
        """Read persisted files without inventing a microscope/source identity."""
        query_kind = request.kind
        if (query_kind is None or not query_kind.is_result) or bool(request.component_filters):
            return self._query_files_error(
                request,
                AgentError(
                    code="plate_result_directory_selection_invalid",
                    message=(
                        "Explicit result-directory inspection requires kind='result' "
                        "and no acquisition-component filter. Native previews do not "
                        "establish a file's source or writer success."
                    ),
                ),
                plate_path=plate_path,
            )

        result_path, errors = self._resolve_plate_path(request.result_directory)
        if errors:
            return self._query_files_error(
                request,
                errors[0],
                plate_path=plate_path,
            )
        if result_path is None:
            raise RuntimeError("Result directory resolution returned no path or error.")
        try:
            file_inventory = self.result_directory_inventory(result_path)
        except AgentPathPolicyError as exc:
            return self._query_files_error(
                request,
                AgentError.from_exception(
                    PlateInspectionIssueCode.PATH_POLICY_REJECTED.value,
                    exc,
                    path=request.result_directory,
                ),
                plate_path=plate_path,
            )
        return self._query_files_from_inventory(
            request=request,
            plate_path=plate_path,
            file_inventory=file_inventory,
            detected_source_format=None,
            handler_class=None,
            parser_class=None,
            warnings=(),
        )

    def result_directory_inventory(self, directory: Path) -> PlateFileInventory:
        """Admit persisted files once for both inspection and viewer reopening."""

        result_path = self._path_policy.assert_readable(directory)
        if not result_path.is_dir():
            raise ValueError(f"Result path is not a directory: {result_path}")
        return PlateFileInventory.from_inventories(
            image_inventory=PlateImageInventory(plate_path=result_path, records=()),
            result_inventory=PlateResultFileInventory.from_directory_files(
                plate_path=result_path,
                result_directory=AnalysisResultDirectory(
                    subdirectory_name=result_path.name,
                    path=result_path,
                ),
                file_paths=self._path_policy.iter_readable_files(result_path),
            ),
        )

    @staticmethod
    def _query_files_from_inventory(
        *,
        request: PlateFileQueryRequest,
        plate_path: Path,
        file_inventory: PlateFileInventory,
        detected_source_format: str | None,
        handler_class: str | None,
        parser_class: str | None,
        warnings: tuple[AgentWarning, ...],
    ) -> PlateFileQueryResult:
        query_result = file_inventory.query_files(
            PlateFileInventoryQuery(
                kinds=PlateFileInventoryQuery.kinds_for(request.kind),
                path_contains=request.path_contains,
                component_filters=request.component_filters,
                offset=request.offset,
                limit=request.limit,
            )
        )
        return PlateFileQueryResult(
            schema_version=SCHEMA_VERSION,
            plate_path=str(plate_path),
            result_directory=(
                request.for_request_query_files_from_inventory(file_inventory)
            ),
            requested_source_format=request.source_format,
            detected_source_format=detected_source_format,
            handler_class=handler_class,
            parser_class=parser_class,
            total_count=query_result.total_count,
            returned_count=len(query_result.records),
            offset=query_result.offset,
            limit=query_result.limit,
            truncated_count=query_result.truncated_count,
            records=tuple(
                PlateInspectionFileQueryProjection.record(
                    record,
                    include_preview=request.include_previews,
                    max_preview_lines=request.max_preview_lines,
                    max_preview_bytes=request.max_preview_bytes,
                )
                for record in query_result.records
            ),
            warnings=warnings,
        )

    def _sample_image(
        self,
        request: PlateImageSampleRequest,
    ) -> PlateImageSampleResult:
        try:
            plate_path = self._path_policy.assert_readable(request.plate_path)
            if not plate_path.is_dir():
                return self._sample_image_error(
                    request,
                    AgentError(
                        code=PlateInspectionIssueCode.PATH_NOT_DIRECTORY.value,
                        message=f"Plate path is not a directory: {plate_path}",
                        hint=PlateInspectionText.DIRECTORY_HINT,
                        path=str(plate_path),
                    ),
                    plate_path=plate_path,
                )
        except AgentPathPolicyError as exc:
            return self._sample_image_error(
                request,
                AgentError.from_exception(
                    PlateInspectionIssueCode.PATH_POLICY_REJECTED.value,
                    exc,
                    hint=PlateInspectionText.LOCAL_PATH_HINT,
                    path=request.plate_path,
                ),
            )

        filemanager = self._filemanager_factory.create()
        try:
            handler = self._create_handler(
                PlatePathInspectionRequest(
                    plate_path=str(plate_path),
                    source_format=request.source_format,
                    pattern_format=request.pattern_format,
                ),
                plate_path,
                filemanager,
            )
            warnings: list[AgentWarning] = []
            parser = self._parser(handler, warnings, warn=False)
            inventory = self._plate_file_inventory_for_query(
                handler,
                plate_path,
                parser,
                filemanager,
                PlateFileKind.IMAGE,
                warnings,
            )
            record = inventory.require_image_record(request.image_path)
            source_path = self._path_policy.assert_readable(record.source_path)
            sample = PlateImageSampler.from_storage_sample(
                record,
                record.sample(
                    filemanager,
                    plate_path=handler.metadata_handler.source_workspace_root(plate_path),
                    request=ImageSamplingRequest(
                        origin_yx=(request.y, request.x),
                        shape_yx=(request.height, request.width),
                        resolution_index=request.resolution_index,
                        max_auto_resolution_size=request.max_auto_resolution_size,
                    ),
                ),
                include_array_values=request.include_array_values,
                max_array_elements=request.max_array_elements,
            )
        except _PLATE_INSPECTION_ERRORS as exc:
            return self._sample_image_error(
                request,
                AgentError.from_exception(
                    "plate_image_sample_failed",
                    exc,
                    hint=(
                        "Use openhcs_inspect_plate_path to list virtual image "
                        "names, then pass one to openhcs_sample_plate_image."
                    ),
                    path=request.plate_path,
                ),
                plate_path=plate_path,
            )

        return PlateImageSampleResult(
            schema_version=SCHEMA_VERSION,
            plate_path=str(plate_path),
            requested_image_path=request.image_path,
            virtual_path=record.virtual_path,
            full_virtual_path=record.full_virtual_path,
            source_path=str(source_path),
            source_metadata=dict(record.metadata),
            shape=sample.shape,
            resolution_shape=sample.resolution_shape,
            dtype=sample.dtype,
            minimum=sample.minimum,
            maximum=sample.maximum,
            mean=sample.mean,
            requested_resolution_index=request.resolution_index,
            selected_resolution_index=sample.selected_resolution_index,
            resolution_count=sample.resolution_count,
            downsample_yx=sample.downsample_yx,
            statistics_scope=sample.statistics_scope,
            sample_origin_yx=sample.sample_origin_yx,
            sample_shape=sample.sample_shape,
            sample_included=sample.sample_included,
            sample_values=sample.sample_values,
            sample_omitted_reason=sample.sample_omitted_reason,
            warnings=tuple(warnings),
        )

    def _path_planning_config(self) -> PathPlanningConfig:
        return self._path_config_provider.path_planning_config()

    @staticmethod
    def _handler_detection_failed_warning(
        handler_error: Exception,
    ) -> AgentWarning:
        return AgentWarning(
            code=PlateInspectionIssueCode.HANDLER_DETECTION_FAILED.value,
            message=(
                "Microscope handler detection failed, but OpenHCS analysis "
                "result artifacts were found."
            ),
            hint=str(handler_error),
        )

    def _result_only_query_files(
        self,
        *,
        request: PlateFileQueryRequest,
        plate_path: Path,
        initial_warnings: tuple[AgentWarning, ...] = (),
    ) -> PlateFileQueryResult | None:
        result_inventory = PlateResultFileInventory.from_configured_output_root(
            plate_path=plate_path,
            path_config=self._path_planning_config(),
        )
        if not result_inventory.records:
            return None

        warnings: list[AgentWarning] = list(initial_warnings)
        query_kind = request.kind
        if query_kind is not None and query_kind.is_image:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.RESULT_FILES_AVAILABLE.value,
                    message=(
                        "No image records were discoverable, but "
                        f"{len(result_inventory.records)} analysis result "
                        "artifact(s) were found."
                    ),
                    hint=PlateInspectionText.RESULT_FILES_AVAILABLE_HINT,
                )
            )
        file_inventory = PlateFileInventory.from_inventories(
            PlateImageInventory(plate_path=plate_path, records=()),
            result_inventory,
        )
        return PlateInspectionService._query_files_from_inventory(
            request=request,
            plate_path=plate_path,
            file_inventory=file_inventory,
            detected_source_format=None,
            handler_class=None,
            parser_class=None,
            warnings=tuple(warnings),
        )

    @staticmethod
    def _has_disk_image_files(
        filemanager: FileManager,
        plate_path: Path,
    ) -> bool | None:
        try:
            return bool(
                filemanager.list_image_files(
                    plate_path,
                    Backend.DISK.value,
                    recursive=True,
                )
            )
        except _PLATE_METADATA_ERRORS:
            return None

    @staticmethod
    def _query_files_error(
        request: PlateFileQueryRequest,
        error: AgentError,
        *,
        plate_path: Path | None = None,
    ) -> PlateFileQueryResult:
        return PlateFileQueryResult(
            schema_version=SCHEMA_VERSION,
            plate_path=(
                str(plate_path) if plate_path is not None else request.plate_path
            ),
            requested_source_format=request.source_format,
            errors=(error,),
        )

    def _inspect(
        self,
        request: PlatePathInspectionRequest,
    ) -> PlatePathInspectionResult:
        bounds = request.bounds.normalized()
        available_types = self._available_handler_types()
        try:
            plate_path = self._path_policy.assert_readable(request.plate_path)
            if not plate_path.is_dir():
                return self._error_result(
                    request=request,
                    available_types=available_types,
                    error=AgentError(
                        code=PlateInspectionIssueCode.PATH_NOT_DIRECTORY.value,
                        message=f"Plate path is not a directory: {plate_path}",
                        hint=PlateInspectionText.DIRECTORY_HINT,
                        path=str(plate_path),
                    ),
                )
        except AgentPathPolicyError as exc:
            return self._error_result(
                request=request,
                available_types=available_types,
                error=AgentError.from_exception(
                    PlateInspectionIssueCode.PATH_POLICY_REJECTED.value,
                    exc,
                    hint=PlateInspectionText.LOCAL_PATH_HINT,
                    path=request.plate_path,
                ),
            )

        filemanager = self._filemanager_factory.create()
        result_only = request.result_only_auto_detection(
            self,
            available_types=available_types,
            plate_path=plate_path,
            bounds=bounds,
        )
        if (
            result_only is not None
            and self._has_disk_image_files(filemanager, plate_path) is False
        ):
            return result_only

        try:
            handler = self._create_handler(request, plate_path, filemanager)
        except _PLATE_INSPECTION_ERRORS as exc:
            result_only = self._result_only_inspection(
                request=request,
                available_types=available_types,
                plate_path=plate_path,
                initial_warnings=(self._handler_detection_failed_warning(exc),),
                bounds=bounds,
            )
            if result_only is not None:
                return result_only
            return self._error_result(
                request=request,
                available_types=available_types,
                error=AgentError.from_exception(
                    PlateInspectionIssueCode.HANDLER_DETECTION_FAILED.value,
                    exc,
                    hint=PlateInspectionText.HANDLER_HINT,
                    path=str(plate_path),
                ),
                plate_path=plate_path,
            )

        warnings: list[AgentWarning] = []
        metadata_file_path = self._metadata_file_path(handler, plate_path, warnings)
        grid_dimensions = self._grid_dimensions(handler, plate_path, warnings)
        pixel_size = self._pixel_size(handler, plate_path, warnings)
        available_backends = self._available_backends(handler, plate_path, warnings)
        parser = self._parser(handler, warnings)
        file_inventory = self._plate_file_inventory_for_query(
            handler,
            plate_path,
            parser,
            filemanager,
            None,
            warnings,
            warn_on_recovered_listing_failure=True,
        )
        image_files = tuple(
            record.virtual_path for record in file_inventory.image_records
        )
        if parser is None:
            parsed = self._filename_parser.skipped(image_files)
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.PARSER_UNAVAILABLE.value,
                    message=PlateInspectionText.PARSER_HINT,
                    hint=PlateInspectionText.PARSER_HINT,
                )
            )
        else:
            parsed = self._filename_parser.parse(
                parser=handler,
                image_files=image_files,
                bounds=bounds,
            )
        if parsed.summary.skipped_file_count:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.PARSE_LIMIT_REACHED.value,
                    message=(
                        f"Parsed {parsed.summary.attempted_file_count} of "
                        f"{len(image_files)} image files."
                    ),
                    hint=PlateInspectionText.PARSE_LIMIT_HINT,
                )
            )
        if parsed.summary.failed_file_count:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.PARSE_FAILURES.value,
                    message=(
                        f"{parsed.summary.failed_file_count} image filenames "
                        "could not be parsed by the selected handler."
                    ),
                )
            )
        parse_coverage = PlateInspectionParseCoverage.from_summary(parsed.summary)
        if parse_coverage.is_low:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.LOW_PARSE_COVERAGE.value,
                    message=(
                        f"Only {parse_coverage.parsed_file_count} of "
                        f"{parse_coverage.attempted_file_count} image filenames "
                        f"parsed ({parse_coverage.percent:.1f}%)."
                    ),
                    hint=PlateInspectionText.LOW_PARSE_COVERAGE_HINT,
                )
            )
        if not image_files:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.NO_IMAGE_FILES.value,
                    message="No image files were reported by the selected handler.",
                    hint=PlateInspectionText.NO_IMAGES_HINT,
                )
            )

        metadata_values = self._metadata_values(handler, plate_path, warnings)
        source_diagnostics = self._source_diagnostics(
            handler,
            plate_path,
            warnings,
        )
        components = self._component_builder.build(
            metadata_values=metadata_values,
            parsed_values=parsed.components,
            bounds=bounds,
        )
        image_summary = PlateInspectionImageFileSummary(
            count=len(image_files),
            sampled_files=bounds.sample_strings(image_files, bounds.max_sample_files),
            sampled_records=self._sampled_image_records(
                file_inventory.image_inventory,
                bounds.max_sample_files,
            ),
            truncated_file_count=max(0, len(image_files) - bounds.max_sample_files),
        )
        result_summary = self._result_file_summary(
            file_inventory.result_inventory,
            bounds.max_sample_files,
        )
        format_specific_candidates = (
            PlateInspectionHandlerCandidateProjection.candidates(
                requested_source_format=request.source_format,
                selected_handler=handler,
                plate_path=plate_path,
                filemanager=filemanager,
                max_files_to_parse=bounds.max_files_to_parse,
            )
        )
        if format_specific_candidates:
            candidate_names = ", ".join(
                candidate.source_format for candidate in format_specific_candidates
            )
            supports_partial = all(
                PlateInspectionHandlerCandidateProjection.supports_explicit_incomplete_export(
                    candidate
                )
                for candidate in format_specific_candidates
            )
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.PROBABLE_NATIVE_HANDLER.value,
                    message=(
                        "A registered format-specific parser recognized every "
                        "tested source filename under its expected layout: "
                        f"{candidate_names}."
                    ),
                    hint=(
                        (
                            "Inspect format_specific_handler_candidates and choose "
                            "between a complete vendor export or explicit partial "
                            "analysis with the native source_format."
                        )
                        if supports_partial
                        else (
                            "The candidate owner requires its complete metadata "
                            "detection contract. Obtain the complete export, or use "
                            "SourceBindingsConfig to declare intentionally loose "
                            "ordinary image files without selecting the native handler."
                        )
                    ),
                )
            )
        errors: tuple[AgentError, ...] = ()
        warnings_tuple = tuple(warnings)
        detected_type = handler.source_name
        status = self._status_policy.status(
            errors=errors,
            warnings=warnings_tuple,
        )
        confidence = self._status_policy.confidence(
            errors=errors,
            image_file_count=len(image_files),
            parse_coverage=parse_coverage,
        )

        return PlatePathInspectionResult(
            schema_version=SCHEMA_VERSION,
            plate_path=str(plate_path),
            requested_source_format=request.source_format,
            status=status,
            confidence=confidence,
            available_source_formats=available_types,
            detected_source_format=detected_type,
            handler_class=type(handler).__name__,
            parser_class=None if parser is None else type(parser).__name__,
            metadata_handler_class=type(handler.metadata_handler).__name__,
            root_dir=handler.root_dir,
            compatible_backends=PlateInspectionBackendProjection.names(
                handler.compatible_backends,
            ),
            available_backends=available_backends,
            metadata_file_path=metadata_file_path,
            grid_dimensions=grid_dimensions,
            pixel_size=pixel_size,
            image_files=image_summary,
            result_files=result_summary,
            parse_summary=parsed.summary,
            components=components,
            source_diagnostics=source_diagnostics,
            format_specific_handler_candidates=format_specific_candidates,
            workspace_preparation=self._preparation_policy.for_microscope(
                detected_type
            ),
            workflow_advice=self._workflow_advice_policy.for_handler(
                handler,
                format_specific_candidates=format_specific_candidates,
                requested_source_format=request.source_format,
            ),
            errors=errors,
            warnings=warnings_tuple,
        )

    def _result_only_inspection(
        self,
        *,
        request: PlatePathInspectionRequest,
        available_types: tuple[str, ...],
        plate_path: Path,
        bounds: PlateInspectionBounds,
        initial_warnings: tuple[AgentWarning, ...] = (),
    ) -> PlatePathInspectionResult | None:
        result_inventory = PlateResultFileInventory.from_configured_output_root(
            plate_path=plate_path,
            path_config=self._path_planning_config(),
        )
        if not result_inventory.records:
            return None

        warnings: list[AgentWarning] = [
            *initial_warnings,
            AgentWarning(
                code=PlateInspectionIssueCode.RESULT_FILES_AVAILABLE.value,
                message=(
                    "This root has analysis result artifacts but no inspectable "
                    "image inventory."
                ),
                hint=PlateInspectionText.RESULT_FILES_AVAILABLE_HINT,
            ),
        ]
        return PlatePathInspectionResult(
            schema_version=SCHEMA_VERSION,
            plate_path=str(plate_path),
            requested_source_format=request.source_format,
            status=PlateInspectionStatus.PARTIAL,
            confidence=PlateInspectionConfidence.NONE,
            available_source_formats=available_types,
            result_files=PlateInspectionService._result_file_summary(
                result_inventory,
                bounds.max_sample_files,
            ),
            workflow_advice=self._workflow_advice_policy.unresolved(),
            warnings=tuple(warnings),
        )

    @staticmethod
    def _available_handler_types() -> tuple[str, ...]:

        return tuple(sorted(DatasetSource.__registry__))

    @staticmethod
    def _create_handler(
        request: PlatePathInspectionRequest,
        plate_path: Path,
        filemanager: FileManager,
    ) -> DatasetSource:

        EndpointStartupStatus(
            EndpointStartupPhase.PREPARING_CAPABILITIES,
            "Preparing physical microscope handler and reader runtime",
        ).publish()
        handler = DatasetSourceChoice.named(request.source_format).open(
            plate_path,
            filemanager=filemanager,
            pattern_format=request.pattern_format,
        )
        EndpointStartupStatus(
            EndpointStartupPhase.PREPARING_CAPABILITIES,
            "Physical microscope handler ready",
        ).publish()
        return handler

    @staticmethod
    def _metadata_file_path(
        handler: DatasetSource,
        plate_path: Path,
        warnings: list[AgentWarning],
    ) -> str | None:
        try:
            metadata_path = handler.metadata_handler.find_metadata_file(plate_path)
            return str(metadata_path)
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.METADATA_FILE_UNAVAILABLE.value,
                    message=str(exc),
                )
            )
            return None

    @staticmethod
    def _grid_dimensions(
        handler: DatasetSource,
        plate_path: Path,
        warnings: list[AgentWarning],
    ) -> tuple[int, int] | None:
        try:
            dims = handler.metadata_handler.get_grid_dimensions(plate_path)
            return (int(dims[0]), int(dims[1]))
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.GRID_DIMENSIONS_UNAVAILABLE.value,
                    message=str(exc),
                )
            )
            return None

    @staticmethod
    def _pixel_size(
        handler: DatasetSource,
        plate_path: Path,
        warnings: list[AgentWarning],
    ) -> float | None:
        try:
            return float(handler.metadata_handler.get_pixel_size(plate_path))
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.PIXEL_SIZE_UNAVAILABLE.value,
                    message=str(exc),
                )
            )
            return None

    @staticmethod
    def _available_backends(
        handler: DatasetSource,
        plate_path: Path,
        warnings: list[AgentWarning],
    ) -> tuple[str, ...]:
        try:
            return PlateInspectionBackendProjection.names(
                handler.available_backends(plate_path)
            )
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.AVAILABLE_BACKENDS_UNAVAILABLE.value,
                    message=str(exc),
                )
            )
            return ()

    def _plate_file_inventory_for_query(
        self,
        handler: DatasetSource,
        plate_path: Path,
        parser: FilenameParser | None,
        filemanager: FileManager,
        query_kind: PlateFileKind | None,
        warnings: list[AgentWarning],
        *,
        warn_on_recovered_listing_failure: bool = False,
    ) -> PlateFileInventory:
        EndpointStartupStatus(
            EndpointStartupPhase.PREPARING_CAPABILITIES,
            "Reading plate file inventory and native metadata",
        ).publish()
        def read_image_only() -> PlateFileInventory:
            image_inventory = PlateInspectionService._image_inventory(
                handler,
                plate_path,
                filemanager,
                warnings,
            )
            if not image_inventory.records:
                result_inventory = self._result_file_inventory(
                    handler,
                    plate_path,
                    parser,
                    warnings,
                    warn_on_recovered_listing_failure=warn_on_recovered_listing_failure,
                )
                if result_inventory.records:
                    warnings.append(
                        AgentWarning(
                            code=PlateInspectionIssueCode.RESULT_FILES_AVAILABLE.value,
                            message=(
                                "No image records were discoverable, but "
                                f"{len(result_inventory.records)} analysis result "
                                "artifact(s) were found."
                            ),
                            hint=PlateInspectionText.RESULT_FILES_AVAILABLE_HINT,
                        )
                    )
            return PlateFileInventory.from_inventories(
                image_inventory,
                PlateResultFileInventory(plate_path=plate_path, records=()),
            )

        return PlateFileKind.dispatch_inventory(
            query_kind,
            on_image=read_image_only,
            on_result=lambda: PlateFileInventory.from_inventories(
                PlateImageInventory(plate_path=plate_path, records=()),
                self._result_file_inventory(
                    handler,
                    plate_path,
                    parser,
                    warnings,
                    warn_on_recovered_listing_failure=warn_on_recovered_listing_failure,
                ),
            ),
            on_all=lambda: PlateFileInventory.from_inventories(
                PlateInspectionService._image_inventory(
                    handler,
                    plate_path,
                    filemanager,
                    warnings,
                ),
                self._result_file_inventory(
                    handler,
                    plate_path,
                    parser,
                    warnings,
                    warn_on_recovered_listing_failure=warn_on_recovered_listing_failure,
                ),
            ),
        )

    @staticmethod
    def _image_inventory(
        handler: DatasetSource,
        plate_path: Path,
        filemanager: FileManager,
        warnings: list[AgentWarning],
    ) -> PlateImageInventory:
        try:
            return PlateImageInventory.from_read_only_handler(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
            )
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.IMAGE_FILE_LISTING_FAILED.value,
                    message=str(exc),
                    hint=PlateInspectionText.LISTING_HINT,
                )
            )
            return PlateImageInventory(plate_path=plate_path, records=())

    def _result_file_inventory(
        self,
        handler: DatasetSource,
        plate_path: Path,
        parser: FilenameParser | None,
        warnings: list[AgentWarning],
        *,
        warn_on_recovered_listing_failure: bool = True,
    ) -> PlateResultFileInventory:
        records_by_path: dict[str, PlateResultFileRecord] = {}
        scanned_file_count = 0
        try:
            handler_inventory = (
                PlateResultFileInventory.from_handler_and_configured_output_root(
                    plate_path=plate_path,
                    metadata_handler=handler.metadata_handler,
                    parser=parser,
                    path_config=self._path_planning_config(),
                )
            )
            scanned_file_count += handler_inventory.scanned_file_count
            records_by_path.update(
                (record.full_path, record) for record in handler_inventory.records
            )
        except _PLATE_METADATA_ERRORS as exc:
            output_inventory = PlateResultFileInventory.from_configured_output_root(
                plate_path=plate_path,
                path_config=self._path_planning_config(),
                parser=parser,
            )
            if warn_on_recovered_listing_failure or not output_inventory.records:
                warnings.append(
                    AgentWarning(
                        code=PlateInspectionIssueCode.RESULT_FILE_LISTING_FAILED.value,
                        message=str(exc),
                        hint=(
                            "The selected handler declared result directories that "
                            "could not be scanned read-only."
                        ),
                    )
                )
            scanned_file_count += output_inventory.scanned_file_count
            records_by_path.update(
                (record.full_path, record) for record in output_inventory.records
            )
        return PlateResultFileInventory(
            plate_path=plate_path,
            records=tuple(
                sorted(
                    records_by_path.values(), key=lambda record: record.relative_path
                )
            ),
            scanned_file_count=scanned_file_count,
        )

    @staticmethod
    def _sampled_image_records(
        inventory: PlateImageInventory,
        max_sample_files: int,
    ) -> tuple[PlateInspectionImageRecordSummary, ...]:
        bounded_limit = max(int(max_sample_files), PlateInspectionDefaults.MIN_BOUND)
        return tuple(
            PlateInspectionImageRecordSummary(
                virtual_path=record.virtual_path,
                full_virtual_path=record.full_virtual_path,
                source_path=record.source_path,
                metadata=dict(record.metadata),
            )
            for record in inventory.records[:bounded_limit]
        )

    @staticmethod
    def _result_file_summary(
        inventory: PlateResultFileInventory,
        max_sample_files: int,
    ) -> PlateInspectionResultFileSummary:
        bounded_limit = max(int(max_sample_files), PlateInspectionDefaults.MIN_BOUND)
        sampled_records = tuple(
            PlateInspectionResultFileRecordSummary(
                relative_path=record.relative_path,
                full_path=record.full_path,
                file_format=record.file_format.name,
                metadata=dict(record.metadata),
                preview=PlateInspectionService._result_file_preview(record),
            )
            for record in inventory.records[:bounded_limit]
        )
        sampled_files = tuple(record.relative_path for record in sampled_records)
        return PlateInspectionResultFileSummary(
            count=len(inventory.records),
            scanned_file_count=inventory.scanned_file_count,
            sampled_files=sampled_files,
            sampled_records=sampled_records,
            truncated_file_count=max(0, len(inventory.records) - bounded_limit),
        )

    @staticmethod
    def _result_file_preview(
        record: PlateResultFileRecord,
    ) -> PlateInspectionResultFilePreview | None:
        preview = PlateResultFilePreviewReader.preview(record)
        if preview is None:
            return None
        return PlateInspectionResultFilePreview(
            text_lines=preview.text_lines,
            csv_columns=preview.csv_columns,
            csv_rows=tuple(dict(row) for row in preview.csv_rows),
            roi_count=preview.roi_count,
            roi_member_count=preview.roi_member_count,
            roi_duplicate_member_count=preview.roi_duplicate_member_count,
            roi_area_min=preview.roi_area_min,
            roi_area_max=preview.roi_area_max,
            roi_area_mean=preview.roi_area_mean,
            roi_examples=tuple(dict(row) for row in preview.roi_examples),
            truncated=preview.truncated,
            omitted_reason=preview.omitted_reason,
        )

    @staticmethod
    def _parser(
        handler: DatasetSource,
        warnings: list[AgentWarning],
        *,
        warn: bool = True,
    ) -> FilenameParser | None:
        try:
            return handler.parser
        except _PLATE_METADATA_ERRORS as exc:
            if warn:
                warnings.append(
                    AgentWarning(
                        code=PlateInspectionIssueCode.PARSER_UNAVAILABLE.value,
                        message=str(exc),
                        hint=PlateInspectionText.PARSER_HINT,
                    )
                )
            return None

    def _metadata_values(
        self,
        handler: DatasetSource,
        plate_path: Path,
        warnings: list[AgentWarning],
    ) -> PlateInspectionComponentCollection:
        try:
            return self._metadata_access.collect(handler.metadata_handler, plate_path)
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=PlateInspectionIssueCode.METADATA_FILE_UNAVAILABLE.value,
                    message=str(exc),
                )
            )
            return PlateInspectionComponentCollection.empty()

    @staticmethod
    def _source_diagnostics(
        handler: DatasetSource,
        plate_path: Path,
        warnings: list[AgentWarning],
    ) -> tuple[JsonObject, ...]:
        """Read structured diagnostics through the metadata-handler owner."""

        try:
            return tuple(
                dict(diagnostic)
                for diagnostic in handler.metadata_handler.source_diagnostics(
                    plate_path
                )
            )
        except _PLATE_METADATA_ERRORS as exc:
            warnings.append(
                AgentWarning(
                    code=(
                        PlateInspectionIssueCode.SOURCE_DIAGNOSTICS_UNAVAILABLE.value
                    ),
                    message=str(exc),
                )
            )
            return ()

    def _error_result(
        self,
        *,
        request: PlatePathInspectionRequest,
        available_types: tuple[str, ...],
        error: AgentError,
        plate_path: Path | None = None,
    ) -> PlatePathInspectionResult:
        return PlatePathInspectionResult(
            schema_version=SCHEMA_VERSION,
            plate_path=(
                str(plate_path) if plate_path is not None else request.plate_path
            ),
            requested_source_format=request.source_format,
            status=PlateInspectionStatus.ERROR,
            confidence=PlateInspectionConfidence.NONE,
            available_source_formats=available_types,
            workflow_advice=self._workflow_advice_policy.unresolved(),
            errors=(error,),
        )

    @staticmethod
    def _sample_image_error(
        request: PlateImageSampleRequest,
        error: AgentError,
        *,
        plate_path: Path | None = None,
    ) -> PlateImageSampleResult:
        return PlateImageSampleResult(
            schema_version=SCHEMA_VERSION,
            plate_path=(
                str(plate_path) if plate_path is not None else request.plate_path
            ),
            requested_image_path=request.image_path,
            errors=(error,),
        )

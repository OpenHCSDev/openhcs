"""Workflow advice and handler-candidate projection policy for plate inspection."""

from __future__ import annotations

from pathlib import Path

from arraypipe.dataset_sources.source import (
    AutoDetectedSource,
    DatasetSource,
    DatasetSourceChoice,
    DeclaredFileSource,
)
from polystore.filemanager import FileManager

from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionHandlerCandidate,
    PlateInspectionIngestionRoute,
    PlateInspectionSourceBindingRole,
    PlateInspectionWorkflowAdvice,
    PlateInspectionWorkflowScope,
)
from openhcs.agent.services.plate_inspection_components import _PLATE_METADATA_ERRORS
from openhcs.agent.ui_bridge_identities import DatasetListCodeDocumentIdentity
from arraypipe.authoring.session.operations.datasets import InitializeDatasets


class PlateInspectionHandlerCandidateProjection:
    """Recover format-specific candidates from registered parser/detector owners."""

    @classmethod
    def candidates(
        cls,
        *,
        requested_source_format: str,
        selected_handler: DatasetSource,
        plate_path: Path,
        filemanager: FileManager,
        max_files_to_parse: int,
    ) -> tuple[PlateInspectionHandlerCandidate, ...]:

        source_paths, handler_types = DatasetSourceChoice.named(
            requested_source_format
        ).format_specific_inspection_targets(
            selected_handler,
            plate_path,
            max_files_to_parse=max_files_to_parse,
        )
        candidates = []
        for handler_type in handler_types:
            candidate = cls._candidate(
                handler_type=handler_type,
                source_paths=source_paths,
                plate_path=plate_path,
                filemanager=filemanager,
            )
            if candidate is not None:
                candidates.append(candidate)
        return tuple(candidates)

    @staticmethod
    def supports_explicit_incomplete_export(
        candidate: PlateInspectionHandlerCandidate,
    ) -> bool:
        """Project the candidate handler's declaration-owned subset policy."""


        return DatasetSource.__registry__[
            candidate.source_format
        ].supports_explicit_incomplete_export()

    @staticmethod
    def _candidate(
        *,
        handler_type: type[DatasetSource],
        source_paths: tuple[str, ...],
        plate_path: Path,
        filemanager: FileManager,
    ) -> PlateInspectionHandlerCandidate | None:
        try:
            handler = handler_type.create(filemanager=filemanager)
            handler.dataset_root = plate_path
            parser = handler.parser
            if parser is None:
                return None
            recognized_file_count = sum(
                bool(parser.can_parse(Path(source_path).name))
                for source_path in source_paths
            )
            root_dir = handler.root_dir
        except _PLATE_METADATA_ERRORS:
            return None

        tested_file_count = len(source_paths)
        recognizes_all = recognized_file_count == tested_file_count
        expected_root = (plate_path / root_dir).resolve()
        files_under_expected_root = all(
            Path(source_path).resolve().is_relative_to(expected_root)
            for source_path in source_paths
        )
        if not recognizes_all or not files_under_expected_root:
            return None

        metadata_detected = False
        metadata_file_path: str | None = None
        metadata_diagnostic: str | None = None
        try:
            metadata_detected = bool(handler_type.detect(plate_path, filemanager))
        except _PLATE_METADATA_ERRORS as exc:
            metadata_diagnostic = str(exc)
        try:
            metadata_file_path = str(
                handler.metadata_handler.at(plate_path).find_metadata_file()
            )
        except _PLATE_METADATA_ERRORS as exc:
            if metadata_diagnostic is None:
                metadata_diagnostic = str(exc)

        return PlateInspectionHandlerCandidate(
            source_format=handler.source_name,
            handler_class=type(handler).__name__,
            parser_class=type(parser).__name__,
            root_dir=root_dir,
            tested_file_count=tested_file_count,
            recognized_file_count=recognized_file_count,
            recognizes_all_tested_files=recognizes_all,
            files_under_expected_root=files_under_expected_root,
            metadata_detected=metadata_detected,
            metadata_file_path=metadata_file_path,
            metadata_diagnostic=metadata_diagnostic,
        )


class PlateInspectionWorkflowAdvicePolicy:
    """Route inspection evidence without replacing the selected source owner."""

    KNOWLEDGE_QUERY = "source model CZI Bio-Formats source bindings"

    @classmethod
    def for_handler(
        cls,
        handler: DatasetSource,
        *,
        format_specific_candidates: tuple[PlateInspectionHandlerCandidate, ...] = (),
        requested_source_format: str = AutoDetectedSource.source_name,
    ) -> PlateInspectionWorkflowAdvice:

        ingestion_owner = handler.source_name
        projects_bindings = type(handler).projects_declared_source_bindings()
        selection_role = type(handler).source_selection_role()
        supported_partial_candidates = tuple(
            candidate
            for candidate in format_specific_candidates
            if PlateInspectionHandlerCandidateProjection.supports_explicit_incomplete_export(
                candidate
            )
        )
        unsupported_partial_candidates = tuple(
            candidate
            for candidate in format_specific_candidates
            if candidate not in supported_partial_candidates
        )
        probable_native_owners = tuple(
            candidate.source_format for candidate in supported_partial_candidates
        )
        if unsupported_partial_candidates and not supported_partial_candidates:
            ingestion_route = PlateInspectionIngestionRoute.SOURCE_BINDINGS_HANDLER
            ingestion_owner = DeclaredFileSource.require_registered_source().source_name
            source_binding_role = PlateInspectionSourceBindingRole.INGESTION_OWNER
            evidence = "; ".join(
                cls._candidate_evidence(candidate)
                for candidate in unsupported_partial_candidates
            )
            message = (
                "A registered format-specific parser recognizes these filenames, "
                f"but its owner requires the complete native detection contract: {evidence}. "
                "Do not explicitly select that native microscope type while its "
                "required metadata is absent. Obtain the complete vendor export for "
                "native plate semantics. If these are intentionally loose, ordinary "
                "image files, declare their file selection and Well/Site/Channel/Z/Time "
                "identity in SourceBindingsConfig so SourceBindingsSource owns "
                "ingestion instead of accepting the broad decoder's inferred sample "
                "layout."
            )
        elif supported_partial_candidates:
            ingestion_route = PlateInspectionIngestionRoute.DETECTED_HANDLER
            source_binding_role = (
                PlateInspectionSourceBindingRole.SEMANTIC_SELECTION
                if projects_bindings
                else PlateInspectionSourceBindingRole.NOT_PROJECTED_BY_HANDLER
            )
            evidence = "; ".join(
                cls._candidate_evidence(candidate)
                for candidate in supported_partial_candidates
            )
            unsupported_note = (
                " Other recognized filename candidates require their complete "
                "detection contract and are not eligible for explicit partial "
                "selection: "
                + "; ".join(
                    cls._candidate_evidence(candidate)
                    for candidate in unsupported_partial_candidates
                )
                + "."
                if unsupported_partial_candidates
                else ""
            )
            message = (
                f"Auto-detection selected the broad {ingestion_owner} handler, but "
                f"registered format-specific candidate evidence is stronger: {evidence}. "
                "This is a probable incomplete vendor export, not proof that the "
                "broad decoder is the better semantic owner. Prefer obtaining the "
                "complete vendor export so native auto-detection and full plate "
                "metadata work. For a knowingly partial analysis, keep files under "
                "the candidate's declared root_dir and explicitly select that "
                "source_format; expect missing metadata-derived fields. Source "
                "bindings may name/select planes only when the selected handler "
                "projects them, and are not a replacement vendor decoder."
                f"{unsupported_note}"
            )
        elif selection_role.owns_declared_file_ingestion:
            ingestion_route = PlateInspectionIngestionRoute.SOURCE_BINDINGS_HANDLER
            source_binding_role = PlateInspectionSourceBindingRole.INGESTION_OWNER
            message = (
                "The SourceBindingsSource owns ingestion for this arbitrary image "
                "folder. Keep file selection, metadata extraction, and semantic "
                "aliases in SourceBindingsConfig."
            )
        else:
            ingestion_route = PlateInspectionIngestionRoute.DETECTED_HANDLER
            source_binding_role = (
                PlateInspectionSourceBindingRole.SEMANTIC_SELECTION
                if projects_bindings
                else PlateInspectionSourceBindingRole.NOT_PROJECTED_BY_HANDLER
            )
            binding_message = (
                "SourceBindingsConfig may name or select the planes emitted by this "
                "handler; it does not open or replace the detected store."
                if projects_bindings
                else "This handler does not project declared source bindings."
            )
            selection_message = type(handler).source_selection_guidance()
            initialization_message = (
                DatasetSourceChoice.named(requested_source_format).initialization_description(ingestion_owner)
            )
            message = (
                f"Keep the detected {ingestion_owner} handler as the ingestion "
                "owner. For a visible workflow, add the plate directory through "
                f"the PlateManager code document and {initialization_message}. "
                f"{selection_message} {binding_message}"
            )
        return cls._advice(
            ingestion_route=ingestion_route,
            ingestion_owner=ingestion_owner,
            source_binding_role=source_binding_role,
            probable_native_ingestion_owners=probable_native_owners,
            message=message,
        )

    @staticmethod
    def _candidate_evidence(candidate: PlateInspectionHandlerCandidate) -> str:
        detection = (
            f"metadata detected at {candidate.metadata_file_path}"
            if candidate.metadata_detected
            else "metadata detection unsatisfied"
        )
        diagnostic = (
            ""
            if candidate.metadata_diagnostic is None
            else f" ({candidate.metadata_diagnostic})"
        )
        return (
            f"{candidate.source_format} parser {candidate.parser_class} recognized "
            f"{candidate.recognized_file_count}/{candidate.tested_file_count} source "
            f"filenames under root_dir={candidate.root_dir!r}; {detection}{diagnostic}"
        )

    @classmethod
    def unresolved(cls) -> PlateInspectionWorkflowAdvice:
        return cls._advice(
            ingestion_route=PlateInspectionIngestionRoute.UNRESOLVED,
            ingestion_owner=None,
            source_binding_role=PlateInspectionSourceBindingRole.UNRESOLVED,
            message=(
                "No ingestion owner was selected. For an arbitrary TIFF, PNG, or "
                "similar folder, declare a non-empty SourceBindingsConfig so the "
                "SourceBindingsSource can own ingestion. For CZI, OME, or another "
                "structured microscopy store, repair or enable its decoder instead "
                "of routing it through the arbitrary-file fallback."
            ),
        )

    @classmethod
    def _advice(
        cls,
        *,
        ingestion_route: PlateInspectionIngestionRoute,
        ingestion_owner: str | None,
        source_binding_role: PlateInspectionSourceBindingRole,
        probable_native_ingestion_owners: tuple[str, ...] = (),
        message: str,
    ) -> PlateInspectionWorkflowAdvice:
        return PlateInspectionWorkflowAdvice(
            workflow_scope=PlateInspectionWorkflowScope.DIAGNOSTIC,
            ingestion_route=ingestion_route,
            ingestion_owner=ingestion_owner,
            source_binding_role=source_binding_role,
            ui_code_document_id=(
                DatasetListCodeDocumentIdentity.require_value()
            ),
            ui_operation=InitializeDatasets.operation_id,
            knowledge_query=cls.KNOWLEDGE_QUERY,
            probable_native_ingestion_owners=probable_native_ingestion_owners,
            message=message,
        )

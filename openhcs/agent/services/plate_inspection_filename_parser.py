from __future__ import annotations

from dataclasses import dataclass, field

from arraypipe.axes.axis_declarations import Axis, AxisFamily
from arraypipe.components.parser_metaprogramming import (
    FilenameParseResult,
    FilenameParseValue,
)
from arraypipe.dataset_sources.filename_parser import FilenameParserCapability

from openhcs.agent.dto.plate import PlateFileQueryRecordSummary
from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionBounds,
    PlateInspectionParseFailure,
    PlateInspectionParseSummary,
    PlateInspectionResultFilePreview,
)
from openhcs.agent.services.plate_inspection_components import (
    _PLATE_METADATA_ERRORS,
    PlateInspectionComponentCollection,
    PlateInspectionComponentEntrySet,
    PlateInspectionComponentSort,
)
from openhcs.domains.microscopy.plate.plate_image_records import PlateFileRecord
from openhcs.domains.microscopy.plate.plate_result_preview import PlateResultFilePreviewReader


class PlateInspectionFileQueryProjection:
    """Project shared plate file inventory queries into agent DTOs."""

    @staticmethod
    def record(
        record: PlateFileRecord,
        *,
        include_preview: bool,
        max_preview_lines: int,
        max_preview_bytes: int,
    ) -> PlateFileQueryRecordSummary:
        return PlateFileQueryRecordSummary(
            kind=record.kind,
            key=record.key,
            metadata=dict(record.metadata),
            virtual_path=record.virtual_path,
            full_virtual_path=record.full_virtual_path,
            source_path=record.source_path,
            relative_path=record.relative_path,
            full_path=record.full_path,
            file_format=None if record.file_format is None else record.file_format.name,
            preview=PlateInspectionFileQueryProjection.preview(
                record,
                include_preview=include_preview,
                max_preview_lines=max_preview_lines,
                max_preview_bytes=max_preview_bytes,
            ),
        )

    @staticmethod
    def preview(
        record: PlateFileRecord,
        *,
        include_preview: bool,
        max_preview_lines: int,
        max_preview_bytes: int,
    ) -> PlateInspectionResultFilePreview | None:
        if not include_preview:
            return None
        result_record = record.as_result_file_record()
        if result_record is None:
            return None
        preview = PlateResultFilePreviewReader.preview(
            result_record,
            max_lines=max_preview_lines,
            max_bytes=max_preview_bytes,
        )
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


@dataclass(slots=True)
class PlateInspectionMutableParsedComponents:
    """Mutable accumulator before parsed component values are frozen."""

    values: dict[type[Axis], set[str]] = field(
        default_factory=lambda: {component: set() for component in AxisFamily.active().axes}
    )

    def add_parsed_filename_values(self, parsed: FilenameParseResult) -> None:
        for component in AxisFamily.active().axes:
            self._add_optional(
                self.values[component],
                parsed.value_for(component),
            )

    @staticmethod
    def _add_optional(target: set[str], value: FilenameParseValue) -> None:
        if value is not None:
            target.add(str(value))

    def freeze(self) -> PlateInspectionComponentCollection:
        return PlateInspectionComponentCollection(
            tuple(
                PlateInspectionComponentEntrySet.parsed(
                    component,
                    tuple(
                        sorted(
                            self.values[component],
                            key=PlateInspectionComponentSort.key,
                        )
                    ),
                )
                for component in AxisFamily.active().axes
            )
        )


@dataclass(frozen=True)
class PlateInspectionParsedFileSet:
    """Filename parse coverage and parsed component values."""

    summary: PlateInspectionParseSummary
    components: PlateInspectionComponentCollection


class PlateInspectionFilenameParser:
    """Parse bounded image filenames through the selected microscope parser."""

    def skipped(self, image_files: tuple[str, ...]) -> PlateInspectionParsedFileSet:
        """Return an unparsed summary when no filename parser is available."""
        return PlateInspectionParsedFileSet(
            summary=PlateInspectionParseSummary(
                skipped_file_count=len(image_files),
            ),
            components=PlateInspectionMutableParsedComponents().freeze(),
        )

    def parse(
        self,
        *,
        parser: FilenameParserCapability,
        image_files: tuple[str, ...],
        bounds: PlateInspectionBounds,
    ) -> PlateInspectionParsedFileSet:
        parsed_components = PlateInspectionMutableParsedComponents()
        parse_limit = min(len(image_files), bounds.max_files_to_parse)
        failures: list[PlateInspectionParseFailure] = []
        parsed_count = 0
        failed_count = 0

        for filename in image_files[:parse_limit]:
            try:
                parsed = parser.parse_image_path(filename)
            except _PLATE_METADATA_ERRORS as exc:
                failed_count += 1
                self._append_failure(
                    failures,
                    bounds,
                    filename,
                    f"{type(exc).__name__}: {exc}",
                )
                continue
            if parsed is None:
                failed_count += 1
                self._append_failure(failures, bounds, filename, "not parsed")
                continue
            parsed_count += 1
            parsed_components.add_parsed_filename_values(parsed)

        return PlateInspectionParsedFileSet(
            summary=PlateInspectionParseSummary(
                attempted_file_count=parse_limit,
                skipped_file_count=len(image_files) - parse_limit,
                parsed_file_count=parsed_count,
                failed_file_count=failed_count,
                failure_samples=tuple(failures),
                truncated_failure_count=max(0, failed_count - len(failures)),
            ),
            components=parsed_components.freeze(),
        )

    @staticmethod
    def _append_failure(
        failures: list[PlateInspectionParseFailure],
        bounds: PlateInspectionBounds,
        filename: str,
        reason: str,
    ) -> None:
        if len(failures) < bounds.max_parse_failure_samples:
            failures.append(
                PlateInspectionParseFailure(
                    filename=filename,
                    reason=reason,
                )
            )

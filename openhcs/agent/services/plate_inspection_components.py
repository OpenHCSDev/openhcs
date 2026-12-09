from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from openhcs.agent.dto.plate import PlateFileQueryRecordSummary
from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionBounds,
    PlateInspectionComponentSummary,
    PlateInspectionComponentValue,
    PlateInspectionParseFailure,
    PlateInspectionParseSummary,
    PlateInspectionResultFilePreview,
    PlateInspectionValueSource,
)
from openhcs.constants.constants import Backend
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.components.parser_metaprogramming import (
    FilenameParseResult,
    FilenameParseValue,
)
from openhcs.core.dataset_sources.filename_parser import FilenameParserCapability
from openhcs.core.dataset_sources.interfaces import MetadataHandler
from openhcs.core.dataset_sources.metadata_component_values import MetadataComponentValueSet
from openhcs.core.plate.plate_image_records import PlateFileRecord
from openhcs.core.plate.plate_result_preview import PlateResultFilePreviewReader

_PLATE_METADATA_ERRORS: tuple[type[Exception], ...] = (
    OSError,
    LookupError,
    ValueError,
    TypeError,
    RuntimeError,
)


class PlateInspectionBackendProjection:
    """Project backend declarations to stable string names."""

    @staticmethod
    def names(backends: Sequence[Backend]) -> tuple[str, ...]:
        return tuple(backend.value for backend in backends)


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


@dataclass(frozen=True)
class PlateInspectionComponentEntrySet:
    """Nominal value set for one HCS component axis."""

    component: type[Axis]
    values: tuple[PlateInspectionComponentValue, ...] = ()

    @classmethod
    def empty(
        cls,
        component: type[Axis],
    ) -> PlateInspectionComponentEntrySet:
        return cls(component=component)

    @classmethod
    def parsed(
        cls,
        component: type[Axis],
        keys: tuple[str, ...],
    ) -> PlateInspectionComponentEntrySet:
        return cls(
            component=component,
            values=tuple(
                PlateInspectionComponentValue(
                    key=key,
                    declared_in_metadata=False,
                    observed_in_filenames=True,
                )
                for key in keys
            ),
        )

    @classmethod
    def metadata(
        cls,
        component: type[Axis],
        values: Mapping[str, str | None],
    ) -> PlateInspectionComponentEntrySet:
        return cls(
            component=component,
            values=tuple(
                PlateInspectionComponentValue(
                    key=str(key),
                    label=None if value is None else str(value),
                    declared_in_metadata=True,
                    observed_in_filenames=False,
                )
                for key, value in values.items()
            ),
        )

    def keys(self) -> tuple[str, ...]:
        return tuple(value.key for value in self.values)

    def contains(self, key: str) -> bool:
        return any(value.key == key for value in self.values)

    def label_for(self, key: str) -> str | None:
        for value in self.values:
            if value.key == key:
                return value.label
        return None


@dataclass(frozen=True)
class PlateInspectionComponentCollection:
    """Nominal collection of all inspected HCS component value sets."""

    entries: tuple[PlateInspectionComponentEntrySet, ...]

    @classmethod
    def empty(cls) -> PlateInspectionComponentCollection:
        return cls(
            tuple(
                PlateInspectionComponentEntrySet.empty(component)
                for component in AxisFamily.active().axes
            )
        )

    def for_component(
        self,
        component: type[Axis],
    ) -> PlateInspectionComponentEntrySet:
        for entry in self.entries:
            if entry.component is component:
                return entry
        return PlateInspectionComponentEntrySet.empty(component)


class PlateInspectionComponentMetadataAccess:
    """Read component maps through the microscope metadata handler contract."""

    def collect(
        self,
        metadata_handler: MetadataHandler,
        plate_path: Path,
    ) -> PlateInspectionComponentCollection:
        return PlateInspectionMetadataComponentProjection.from_value_set(
            metadata_handler.component_value_set(plate_path)
        )


class PlateInspectionMetadataComponentProjection:
    """Project the microscope metadata value set into inspection component entries."""

    @staticmethod
    def from_value_set(
        component_values: MetadataComponentValueSet,
    ) -> PlateInspectionComponentCollection:
        return PlateInspectionComponentCollection(
            tuple(
                PlateInspectionComponentEntrySet.metadata(component, values)
                if (values := component_values._component_values.value_for(component))
                is not None
                else PlateInspectionComponentEntrySet.empty(component)
                for component in AxisFamily.active().axes
            )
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


class PlateInspectionComponentSummaryBuilder:
    """Merge metadata component maps with values observed in filenames."""

    def build(
        self,
        *,
        metadata_values: PlateInspectionComponentCollection,
        parsed_values: PlateInspectionComponentCollection,
        bounds: PlateInspectionBounds,
    ) -> tuple[PlateInspectionComponentSummary, ...]:
        summaries: list[PlateInspectionComponentSummary] = []
        for component in AxisFamily.active().axes:
            metadata_entries = metadata_values.for_component(component)
            parsed_entries = parsed_values.for_component(component)
            keys = tuple(
                sorted(
                    set(metadata_entries.keys()) | set(parsed_entries.keys()),
                    key=PlateInspectionComponentSort.key,
                )
            )
            values = tuple(
                PlateInspectionComponentValue(
                    key=key,
                    label=metadata_entries.label_for(key),
                    declared_in_metadata=metadata_entries.contains(key),
                    observed_in_filenames=parsed_entries.contains(key),
                )
                for key in keys[: bounds.max_component_values]
            )
            summaries.append(
                PlateInspectionComponentSummary(
                    component=component.name,
                    source=self._source(metadata_entries, parsed_entries),
                    count=len(keys),
                    values=values,
                    truncated_value_count=max(0, len(keys) - len(values)),
                )
            )
        return tuple(summaries)

    @staticmethod
    def _source(
        metadata_entries: PlateInspectionComponentEntrySet,
        parsed_entries: PlateInspectionComponentEntrySet,
    ) -> PlateInspectionValueSource:
        if metadata_entries.values and parsed_entries.values:
            return PlateInspectionValueSource.METADATA_AND_PARSED_FILENAMES
        if metadata_entries.values:
            return PlateInspectionValueSource.METADATA
        if parsed_entries.values:
            return PlateInspectionValueSource.PARSED_FILENAMES
        return PlateInspectionValueSource.UNAVAILABLE


class PlateInspectionComponentSort:
    """Stable sort key for component values."""

    @staticmethod
    def key(value: str) -> tuple[int, int | str]:
        if value.isdigit():
            return (0, int(value))
        return (1, value)

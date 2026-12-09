from __future__ import annotations

import operator
from abc import ABC, abstractmethod
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import (
    dataclass,
    field,
    replace,
)
from functools import singledispatch
from pathlib import Path
from types import MappingProxyType
from typing import ClassVar

import numpy as np
import pandas as pd
from metaclass_registry import AutoRegisterMeta
from polystore.config import TiffConfig
from polystore.streaming.viewer_transport import ViewerDisplayConfigABC
from zmqruntime.viewer_protocol import ViewerWireValue

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.io.roi_point_metadata import ROIFractionalZ
from openhcs.core.io.roi_source_metadata import (
    ROIArchiveSourceMetadata,
)
from openhcs.core.materialization.options import TabularExtractionOptions
from openhcs.core.measurements.runtime_spatial_graph import SpatialGraph
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.image_file_serialization import (
    ImageFileFormat,
)
from openhcs.core.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    measurement_row_mapping,
    supports_measurement_row_mapping,
)
from openhcs.core.source.source_image_identity import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from openhcs.core.steps.stream_component_semantics import StreamScopedDisplayConfig
from openhcs.core.steps.stream_image_metadata_projector import StreamImagePayloadMetadataProjector
from openhcs.core.steps.stream_payload_metadata_projector import StreamSourceComponentMetadataItems

MaterializationValue = (
    str
    | bytes
    | int
    | float
    | bool
    | list
    | tuple
    | dict
    | ColumnarRows
    | ObjectLabelValue
    | SpatialGraph
    | np.ndarray
    | pd.DataFrame
    | pd.Series
    | None
)


class BackendCallKwargs(ABC, metaclass=AutoRegisterMeta):
    """Nominal payload that knows how to build FileManager kwargs per output."""

    backend_kwargs_key_axis: ClassVar[str] = "backend_kwargs_kind"
    __registry_key__ = backend_kwargs_key_axis
    __skip_if_no_key__ = True
    backend_kwargs_kind: ClassVar[str | None] = None

    @classmethod
    def registered_types(cls) -> tuple[type[BackendCallKwargs], ...]:
        return tuple(cls.__registry__.values())

    @classmethod
    def from_value(cls, value: object) -> BackendCallKwargs:
        if isinstance(value, cls):
            return value
        return RawBackendKwargs(dict(value))

    @abstractmethod
    def to_filemanager_kwargs(
        self,
        output: Output,
    ) -> dict:
        """Return kwargs for one FileManager save call."""

    @abstractmethod
    def filemanager_batches(
        self,
        outputs: Sequence[Output],
    ) -> tuple[tuple[tuple[Output, ...], dict], ...]:
        """Partition outputs into exact FileManager batch calls."""


@dataclass(frozen=True)
class RawBackendKwargs(BackendCallKwargs, Mapping[str, MaterializationValue]):
    """Raw FileManager backend kwargs at the materialization adapter edge."""

    backend_kwargs_kind = "raw"
    values: Mapping[str, MaterializationValue] = field(default_factory=dict)
    tiff_config: TiffConfig | None = None

    def __getitem__(self, key: str) -> MaterializationValue:
        return self.values[key]

    def __iter__(self):
        return iter(self.values)

    def __len__(self) -> int:
        return len(self.values)

    @classmethod
    def with_merged_values(
        cls,
        kwargs: object,
        values: Mapping[str, MaterializationValue],
    ) -> RawBackendKwargs:
        """Build merged raw backend kwargs while preserving any existing tiff_config."""
        return cls(
            values,
            tiff_config=kwargs.tiff_config if isinstance(kwargs, cls) else None,
        )

    def to_filemanager_kwargs(
        self,
        output: Output,
    ) -> dict:
        values = dict(self.values)
        if self.tiff_config is not None and self.tiff_config.applies_to_path(
            output.path
        ):
            values["tiff_config"] = self.tiff_config
        return values

    def filemanager_batches(
        self,
        outputs: Sequence[Output],
    ) -> tuple[tuple[tuple[Output, ...], dict], ...]:
        payloads = tuple(output.stored_content() for output in outputs)
        paths = tuple(output.path for output in outputs)
        batches = (
            ImageFileFormat.storage_write_batches(payloads, paths)
            if self.tiff_config is None
            else ImageFileFormat.storage_write_batches_with_config(
                payloads, paths, self.tiff_config
            )
        )
        return tuple(
            (
                tuple(outputs[index] for index in indices),
                {
                    **self.values,
                    **({"tiff_config": config} if config is not None else {}),
                },
            )
            for indices, config in batches
        )


class TabularRow(dict[str, MaterializationValue]):
    """Nominal row emitted by materialization tabular extraction."""


class TabularRows(list[TabularRow]):
    """Nominal row collection emitted by materialization tabular extraction."""

    def __init__(
        self,
        iterable: Iterable[TabularRow] = (),
        *,
        declared_fieldnames: tuple[str, ...] = (),
    ) -> None:
        super().__init__(iterable)
        self.declared_fieldnames = declared_fieldnames


def tabular_row_from_payload(
    item: MaterializationValue,
    field_names: Sequence[str] | None = None,
) -> TabularRow:
    """Project one payload item into a canonical tabular row."""
    if supports_measurement_row_mapping(item):
        row = measurement_row_mapping(item)
        if field_names:
            return TabularRow(
                {
                    field_name: row[field_name]
                    for field_name in field_names
                    if field_name in row
                }
            )
        return TabularRow(dict(row))

    return TabularRow({"value": item})


def expanded_tabular_rows(
    array_data: Sequence[MaterializationValue],
    base_row: TabularRow,
    row_columns: Mapping[str, str],
) -> TabularRows:
    """Expand an explicitly declared nested row field into tabular rows."""
    array_rows = tuple(array_data)
    if not array_rows:
        return TabularRows((base_row,))

    rows = TabularRows()
    for elem in array_rows:
        if isinstance(elem, (list, tuple)):
            cols = {
                col: elem[int(idx)]
                for idx, col in row_columns.items()
                if str(idx).isdigit() and int(idx) < len(elem)
            }
        else:
            cols = {}
        rows.append(TabularRow({**base_row, **cols}))
    return rows


@dataclass(frozen=True)
class Output:
    path: str
    content: MaterializationValue
    metadata: ImagePayloadMetadata | None = None
    variable_components: tuple[type[Axis], ...] = ()
    sample_numbers_by_axis: Mapping[str, tuple[int, ...]] | None = None

    def table_shape(self) -> tuple[tuple[str, ...], int] | None:
        """Return writer-known CSV header and rows after its first header."""
        return None

    def same_materialization_owner(self, other: Output) -> bool:
        """Compare current destination/source declarations, independent of content."""
        return self._declared_owner() == other._declared_owner()

    def _declared_owner(self) -> tuple[object, ...]:
        return (
            self.path,
            self.metadata,
            self.variable_components,
            self.sample_numbers_by_axis,
        )

    def stored_content(self) -> MaterializationValue:
        """Return the content as a backend stores it: an image carries its metadata."""
        if self.metadata is None or not ImageFileFormat.is_image_path(self.path):
            return self.content
        return ImagePayload.of(self.content).with_metadata(self.metadata)


    @staticmethod
    def sample_numbers_by_path(
        outputs: Sequence[Output],
    ) -> MappingProxyType[Path, Mapping[str, tuple[int, ...]]]:
        """Collect per-output sample-number mappings for outputs that declare them."""
        return MappingProxyType(
            {
                Path(output.path): output.sample_numbers_by_axis
                for output in outputs
                if output.sample_numbers_by_axis is not None
            }
        )

    def require_unnumbered_samples(self, message: str) -> None:
        """Raise ``ValueError(message)`` when this output already carries sample numbering."""
        if self.sample_numbers_by_axis is not None:
            raise ValueError(message)

    @classmethod
    def from_metadata(
        cls,
        *,
        path: str,
        content: MaterializationValue,
        metadata: ImagePayloadMetadata | None,
    ) -> Output:
        return cls(
            path=path,
            content=content,
            metadata=metadata,
        )

    def rendered(self) -> Output:
        """Return this output's concrete file representation."""
        return self

    @property
    def source_identity(self) -> SourceImageIdentity | None:
        if self.metadata is None:
            return None
        return self.metadata.source_provenance.scalar_source_identity

    @property
    def source_component_metadata(self) -> SourceComponentMetadata | None:
        if self.source_identity is None:
            return None
        return self.source_identity.component_metadata

    @property
    def viewer_source_identity(self) -> SourceImageIdentity | None:
        """Return the address of this rendered stream item, not its domain."""
        return self.source_identity

    def stream_source_metadata_items(
        self,
        fallback_source_identity: SourceImageIdentity,
    ) -> StreamSourceComponentMetadataItems:
        """Observe sources from the actual rendered output's declared planes."""
        if self.metadata is not None:
            return StreamSourceComponentMetadataItems.from_image_metadata(
                self.metadata, fallback_source_identity=fallback_source_identity,
            )
        return StreamSourceComponentMetadataItems.from_values(
            (fallback_source_identity.component_metadata,)
        )

    def viewer_item_fields(self) -> dict[str, ViewerWireValue]:
        if self.metadata is None:
            return {}
        return StreamImagePayloadMetadataProjector.item_fields_for_plane_components(
            self.metadata, self.variable_components,
        )

    def validate_viewer_stream_component_metadata(self, metadata: object) -> None:
        if metadata is None:
            raise ValueError(
                "Viewer stream materialization requires output metadata with "
                "source_component_metadata."
            )

    def viewer_display_config(
        self, base: ViewerDisplayConfigABC
    ) -> ViewerDisplayConfigABC:
        """Project display scope from this output's own optional source payload."""
        if self.metadata is None:
            return base
        return StreamScopedDisplayConfig.for_source_provenance(
            base, self.metadata.source_provenance
        )

    def require_text_content(self) -> str:
        """Return declared text content or reject a non-text output."""

        raise TypeError(
            f"Materialization output {self.path!r} is not declared as text "
            f"({self.__class__.__name__})."
        )

    def with_source_identity_fallback(
        self,
        fallback: SourceImageIdentity,
    ) -> Output:
        fallback_metadata = ImagePayloadMetadata(
            source_path=fallback.path,
            source_component_metadata=fallback.component_metadata,
        )
        metadata = self.for_owner_for_fallback_with_source_identity_fallback(
            fallback_metadata
        )
        return replace(self, metadata=metadata)

    def with_variable_components(
        self,
        variable_components: Sequence[type[Axis]],
    ) -> Output:
        """Carry compiler-resolved runtime plane components to backend saving."""

        return replace(
            self,
            variable_components=ComponentSet.of(variable_components).as_tuple(),
        )

    def for_file_bundle_entry(
        self,
        path: str,
        sample_numbers: Mapping[str, tuple[int, ...]] | None,
    ) -> Output:
        """Render this output with one file-bundle entry's target path and samples."""
        return replace(
            self,
            path=path,
            sample_numbers_by_axis=sample_numbers,
        ).rendered()

    def for_output_project_runtime_artifacts(self) -> None:
        """Handle output presence for OpenHCSMetadataTarget.project_runtime_artifacts."""
        if self.metadata is None:
            raise ValueError(f'Image artifact {self.path!r} has no typed image metadata.')

    def for_owner_for_fallback_with_source_identity_fallback(self, fallback_metadata):
        """Merge fallback source context into image metadata."""
        return fallback_metadata if self.metadata is None else self.metadata.with_source_context_from(fallback_metadata)


@dataclass(frozen=True)
class ROIOutput(Output):
    """A rendered ROI carries a geometric domain, not an image pixel axis."""

    @property
    def source_component_domain(self) -> tuple[SourceComponentMetadata, ...] | None:

        if self.metadata is None:
            return None
        return ROIArchiveSourceMetadata.source_component_domain(self.content, self.metadata)

    @property
    def viewer_source_identity(self) -> SourceImageIdentity | None:
        domain = self.source_component_domain
        if domain is None:
            return super().viewer_source_identity
        identity = self.source_identity
        return SourceImageIdentity(
            path=identity.path if identity is not None else None,
            component_metadata=domain[0],
        )

    def stream_source_metadata_items(
        self,
        fallback_source_identity: SourceImageIdentity,
    ) -> StreamSourceComponentMetadataItems:
        domain = self.source_component_domain
        if domain is None:
            return super().stream_source_metadata_items(fallback_source_identity)
        return StreamSourceComponentMetadataItems.from_values(domain)

    def viewer_item_fields(self) -> dict[str, ViewerWireValue]:
        image_fields = super().viewer_item_fields()
        metadata = self.metadata
        if metadata is None:
            return dict(image_fields)
        return ROIArchiveSourceMetadata.stream_item_fields(
            self.content, metadata, image_fields,
        )


@dataclass(frozen=True)
class PointROIOutput(ROIOutput):
    """A point archive's represented source domain is geometric, not pixel planes."""

    @property
    def source_component_domain(self) -> tuple[SourceComponentMetadata, ...]:

        if self.metadata is None:
            raise ValueError("Point ROI output requires exact source metadata.")
        domain = ROIFractionalZ.source_component_domain(self.content, self.metadata)
        if domain is None:
            raise ValueError("Point ROI output requires fractional-Z metadata.")
        return domain


class ValidateViewerStreamComponentMetadataOutput(Output):
    """Shared validate_viewer_stream_component_metadata override beneath Output."""

    def validate_viewer_stream_component_metadata(self, metadata: object) -> None:
        pass


@dataclass(frozen=True)
class TextOutput(ValidateViewerStreamComponentMetadataOutput):
    """Materialization output whose canonical payload is text."""

    content: str

    def require_text_content(self) -> str:
        return self.content


@dataclass(frozen=True)
class Utf8TextOutput(ValidateViewerStreamComponentMetadataOutput):
    """Text output stored as UTF-8 bytes for file-bundle compatibility."""

    content: bytes
    table_shape_info: tuple[tuple[str, ...], int] | None = field(default=None, compare=False)

    def table_shape(self) -> tuple[tuple[str, ...], int] | None:
        return self.table_shape_info

    @classmethod
    def from_text(
        cls,
        *,
        path: str,
        content: str,
        sample_numbers_by_axis: Mapping[str, tuple[int, ...]] | None = None,
    ) -> Utf8TextOutput:
        return cls(
            path=path,
            content=content.encode("utf-8"),
            sample_numbers_by_axis=sample_numbers_by_axis,
        )

    def require_text_content(self) -> str:
        return self.content.decode("utf-8")


class SourceSegmentAuthority:
    """Resolve one source selector segment against mappings or named fields."""

    @staticmethod
    def resolve(value: MaterializationValue, segment: str) -> MaterializationValue:
        if isinstance(value, dict):
            return value[segment]
        return operator.attrgetter(segment)(value)


def _materialization_sequence(
    value: MaterializationValue,
) -> tuple[MaterializationValue, ...]:
    if value is None:
        return ()
    if isinstance(value, (list, tuple)):
        return tuple(value)
    return (value,)


@singledispatch
def tabular_rows_from_payload(
    data: MaterializationValue,
    options: TabularExtractionOptions,
) -> TabularRows | None:
    del data, options
    return None


class TabularRowsAuthority:
    """Build canonical tabular rows for CSV and JSON materialization."""

    SLICE_INDEX_FIELD: ClassVar[str] = "slice_index"

    @classmethod
    def build(
        cls,
        data: MaterializationValue,
        options: TabularExtractionOptions,
    ) -> TabularRows:
        direct_rows = tabular_rows_from_payload(data, options)
        if direct_rows is not None:
            return direct_rows

        rows = TabularRows()
        for idx, item in enumerate(_materialization_sequence(data)):
            base_row = cls.base_row(item, idx, options)

            if options.row_unpacker:
                for exp_row in options.row_unpacker(item):
                    rows.append(TabularRow({**base_row, **exp_row}))
                continue

            if options.row_field:
                array_data = FieldValueAuthority.value(item, options.row_field)
                rows.extend(
                    expanded_tabular_rows(array_data, base_row, options.row_columns)
                )
                continue

            rows.append(base_row)
        return rows

    @classmethod
    def base_row(
        cls,
        item: MaterializationValue,
        index: int,
        options: TabularExtractionOptions,
    ) -> TabularRow:
        field_names = options.fields
        base_row = tabular_row_from_payload(item, field_names)
        if cls.should_add_slice_index(base_row, field_names):
            base_row[cls.SLICE_INDEX_FIELD] = index
        return base_row

    @classmethod
    def should_add_slice_index(
        cls,
        base_row: Mapping,
        field_names: Sequence[str] | None,
    ) -> bool:
        return cls.SLICE_INDEX_FIELD not in base_row and (
            not field_names or cls.SLICE_INDEX_FIELD in field_names
        )


class FieldValueAuthority:
    """Resolve declared row fields through the shared materialization extractor."""

    @staticmethod
    def value(item: MaterializationValue, field_name: str) -> MaterializationValue:
        field_values = tabular_row_from_payload(item, (field_name,))
        if field_name in field_values:
            return field_values[field_name]
        return SourceSegmentAuthority.resolve(item, field_name)


@dataclass(frozen=True)
class SavedMaterializationOutputs:
    """Backend-indexed outputs from completed saves, independent of artifact kind."""

    outputs_by_backend: Mapping[str, tuple[Output, ...]]

    def outputs_for_backend(self, backend: str) -> tuple[Output, ...]:
        return self.outputs_by_backend.get(backend, ())

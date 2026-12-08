from __future__ import annotations

import copy
import csv
import io
import operator
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence
from dataclasses import (
    dataclass,
    field,
    fields as dataclass_fields,
    is_dataclass,
    replace,
)
from functools import singledispatch
from pathlib import Path
from types import MappingProxyType
from openhcs._presence import OptionalPresence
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
    MetadataPresence,
    ROIArchiveSourceMetadata,
)
from openhcs.core.materialization.options import CsvOptions, TabularExtractionOptions
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.measurements.measurement_row_materialization import (
    MEASUREMENT_SPARSE_CELL,
    ConcatenatedColumnarRows,
    MeasurementSparseColumnarRows,
    is_structural_missing_measurement_cell,
)
from openhcs.core.measurements.runtime_spatial_graph import SpatialGraph
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.image_file_serialization import (
    ConfiguredPresence,
    ImageFileFormat,
)
from openhcs.core.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
    measurement_row_mapping,
    supports_measurement_row_mapping,
)
from openhcs.core.source.source_image_provenance import (
    SourceComponentMetadata,
    SourceImageIdentity,
)
from openhcs.core.steps.stream_component_semantics import (
    StreamImagePayloadMetadataProjector,
    StreamScopedDisplayConfig,
    StreamSourceComponentMetadataItems,
)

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
        return tuple(
            (
                tuple(outputs[index] for index in indices),
                {
                    **self.values,
                    **({"tiff_config": config} if config is not None else {}),
                },
            )
            for indices, config in ImageFileFormat.storage_write_batches(
                tuple(
                    output.stored_content()
                    for output in outputs
                ),
                tuple(output.path for output in outputs),
                ConfiguredPresence.from_optional(self.tiff_config),
            )
        )


class TabularRow(dict[str, MaterializationValue]):
    """Nominal row emitted by materialization tabular extraction."""


class TabularRows(list[TabularRow]):
    """Nominal row collection emitted by materialization tabular extraction."""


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


NONFINITE_FLOAT_CODES: tuple[tuple[int, Callable[[np.ndarray], np.ndarray], float], ...] = (
    (1, np.isnan, np.nan),
    (2, np.isposinf, np.inf),
    (3, np.isneginf, -np.inf),
)
"""Code stored for each non-finite float a CSV cell cannot spell, its test and value."""


class FallbackPresence(ABC):
    """Presence family for fallback in Output.with_source_identity_fallback."""

    @abstractmethod
    def for_fallback_with_source_identity_fallback(self, owner: Output) -> Output:
        """Apply fallback presence in Output.with_source_identity_fallback."""
        ...

    @classmethod
    def from_optional(cls, value: SourceImageIdentity | None) -> FallbackPresence:
        return AbsentFallbackPresence() if value is None else HeldFallbackPresence(value)


@dataclass(frozen=True)
class AbsentFallbackPresence(FallbackPresence):
    """Absent `FallbackPresence` carrying no value."""

    def for_fallback_with_source_identity_fallback(self, owner: Output) -> Output:
        return owner


@dataclass(frozen=True)
class HeldFallbackPresence(FallbackPresence):
    """Held `FallbackPresence` carrying its present value."""

    value: SourceImageIdentity

    def for_fallback_with_source_identity_fallback(self, owner: Output) -> Output:
        fallback_metadata = ImagePayloadMetadata(source_path=self.value.path, source_component_metadata=self.value.component_metadata)
        metadata = owner.for_owner_for_fallback_with_source_identity_fallback(fallback_metadata)
        return replace(owner, metadata=metadata)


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

    @property
    def image_metadata_presence(self) -> OptionalPresence[ImagePayloadMetadata]:
        """Return zero-or-one presence of this output's image metadata."""
        return OptionalPresence.from_optional(self.metadata)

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
        self, fallback_source_identity: SourceImageIdentity | None,
    ) -> StreamSourceComponentMetadataItems:
        """Observe sources from the actual rendered output's declared planes."""
        if self.metadata is not None:
            return StreamSourceComponentMetadataItems.from_image_metadata(
                self.metadata, fallback_source_identity=fallback_source_identity,
            )
        return StreamSourceComponentMetadataItems.from_values(
            (fallback_source_identity.component_metadata
             if fallback_source_identity is not None else None,)
        )

    def viewer_item_fields(self) -> dict[str, ViewerWireValue]:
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
        fallback: FallbackPresence,
    ) -> Output:
        return fallback.for_fallback_with_source_identity_fallback(self)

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
        """Handle owner presence for HeldFallbackPresence.for_fallback_with_source_identity_fallback."""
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
        self, fallback_source_identity: SourceImageIdentity | None,
    ) -> StreamSourceComponentMetadataItems:
        domain = self.source_component_domain
        if domain is None:
            return super().stream_source_metadata_items(fallback_source_identity)
        return StreamSourceComponentMetadataItems.from_values(domain)

    def viewer_item_fields(self) -> dict[str, ViewerWireValue]:

        return ROIArchiveSourceMetadata.stream_item_fields(
            self.content, MetadataPresence.from_optional(self.metadata), super().viewer_item_fields(),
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


@dataclass(frozen=True)
class ColumnarCsvOutput(Output):
    """CSV whose correlated row domain survives until file materialization.

    Headers and encoding policy are declared by the producer. Composition is
    permitted for compatible declared fields and disjoint partition domains.
    The existing field owner admits column unions; differing rendered headers
    require whole-domain formatting. Opaque text outputs are not composable.
    """

    content: ColumnarRows
    options: CsvOptions = field(default_factory=CsvOptions)

    def rendered(self) -> Utf8TextOutput:
        return Utf8TextOutput(
            path=self.path,
            content=csv_render(self.content, self.options).encode("utf-8"),
            table_shape_info=self.table_shape(),
            metadata=self.metadata,
            variable_components=self.variable_components,
            sample_numbers_by_axis=self.sample_numbers_by_axis,
        )

    def table_shape(self) -> tuple[tuple[str, ...], int]:
        headers = self.options.header_rows(self.content)
        return (
            (headers[0], self.content.row_count() + len(headers) - 1)
            if headers
            else ((), 0)
        )

    def realized_for_composition(
        self,
        *,
        partition_fields: tuple[str, ...],
    ) -> RenderedColumnarCsvOutput:
        """Retain formatting, identity and physical scalar laws for composition."""
        from numbers import Real

        if not partition_fields or any(
            name not in self.content.columns for name in partition_fields
        ):
            raise ValueError(
                "CSV realization requires its declared partition identity columns."
            )
        schema = self.options.csv_schema(self.content)
        rendered_columns = schema[0]
        presence = {}
        physical_dtypes = {}
        nonfinite_codes = {}
        raw_columns = {}
        for name in self.content.columns:
            values = ColumnarRows.column_array(self.content.column_values(name))
            selected = name in rendered_columns or name in partition_fields
            mask = self.options.present_mask_if_included(
                values,
                selected=selected,
                present_mask_fn=MeasurementSparseColumnarRows.present_mask,
                any_fn=np.any,
            )
            if mask is None:
                continue
            if not bool(np.all(mask)):
                presence[name] = np.packbits(mask).tobytes()
            if (
                values.dtype.hasobject
                and name in partition_fields
                and any(
                    not (
                        value is None
                        or isinstance(value, (Real, str, bytes, bool, np.bool_))
                        or is_structural_missing_measurement_cell(value)
                    )
                    for value in values
                )
            ):
                raise TypeError(
                    "CSV partition realization requires immutable scalar cells; "
                    f"column {name!r} contains opaque mutable values."
                )
            if name in rendered_columns and name not in partition_fields:
                physical_dtypes[name] = ((len(values), values.dtype),)
                # These scalar grammars round-trip at their original precision.
                # Extended and exotic scalar grammars retain their original
                # carrier instead of guessing an inverse from display text.
                if not (
                    np.issubdtype(values.dtype, np.bool_)
                    or np.issubdtype(values.dtype, np.number)
                    or np.issubdtype(values.dtype, np.str_)
                    or values.dtype == np.dtype(object)
                ) or (
                    np.issubdtype(values.dtype, np.floating)
                    and values.dtype.itemsize > 8
                ) or (
                    np.issubdtype(values.dtype, np.complexfloating)
                    and values.dtype.itemsize > 16
                ):
                    snapshot = (
                        copy.deepcopy(values)
                        if values.dtype.hasobject
                        else np.array(values, copy=True)
                    )
                    snapshot.flags.writeable = False
                    raw_columns[name] = snapshot
                elif np.issubdtype(values.dtype, np.floating):
                    if bool(np.any(~np.isfinite(values))):
                        codes = np.zeros(len(values), dtype=np.uint8)
                        for code, is_member, _value in NONFINITE_FLOAT_CODES:
                            codes[is_member(values)] = code
                        nonfinite_codes[name] = (
                            RenderedColumnarCsvOutput.pack_nonfinite_codes(codes)
                        )
            if name in partition_fields:
                snapshot = np.array(values, copy=True)
                snapshot.flags.writeable = False
                raw_columns[name] = snapshot
        for name in rendered_columns:
            if name not in self.content.columns:
                presence[name] = np.packbits(
                    np.zeros(self.content.row_count(), dtype=bool)
                ).tobytes()
        header, text = csv_render_parts(self.options, self.content, schema=schema)
        return RenderedColumnarCsvOutput(
            path=self.path,
            content=text.encode("utf-8"),
            metadata=self.metadata,
            variable_components=self.variable_components,
            sample_numbers_by_axis=self.sample_numbers_by_axis,
            options=self.options,
            source_fields=self.content.fields,
            rendered_columns=rendered_columns,
            partition_fields=partition_fields,
            structural_presence=MappingProxyType(presence),
            physical_dtypes=MappingProxyType(physical_dtypes),
            nonfinite_codes=MappingProxyType(nonfinite_codes),
            raw_columns=MappingProxyType(raw_columns),
            data_row_count=self.content.row_count(),
            declared_object_measurement_domain_covered=self.content.covers_declared_object_measurement_domain,
            object_row_identity=self.content.object_row_identity,
            header_content=header.encode("utf-8"),
        )

    @classmethod
    def compose(
        cls,
        outputs: Sequence[ColumnarCsvOutput],
        *,
        partition_fields: tuple[str, ...],
    ) -> ColumnarCsvOutput:
        """Compose ordered independent partitions before any output is written.

        The caller derives partition fields/order from its admitted source-domain
        authority. This method does not infer independence from filenames, row
        count, subject names or an opaque byte stream.
        """

        values = tuple(outputs)
        if not values or not partition_fields:
            raise ValueError("CSV composition requires outputs and partition fields.")
        first = values[0]
        if not isinstance(first, cls):
            raise TypeError("Only columnar CSV outputs can be composed.")
        domains: set[tuple[object, ...]] = set()
        for output in values:
            if not isinstance(output, cls):
                raise TypeError("Only columnar CSV outputs can be composed.")
            if (
                not output.same_materialization_owner(first)
                or output.options != first.options
            ):
                raise ValueError(
                    "CSV partitions declare incompatible paths/schema/policy."
                )
            output.require_unnumbered_samples(
                "CSV source numbering must be composed by its existing owner."
            )
            if any(name not in output.content.columns for name in partition_fields):
                raise ValueError(
                    "CSV partitions lack their declared source identity fields."
                )
            columns = tuple(
                output.content.column_values(name) for name in partition_fields
            )
            current: set[tuple[object, ...]] = set()
            for identity in zip(*columns, strict=True):
                if any(
                    is_structural_missing_measurement_cell(value) for value in identity
                ):
                    raise ValueError("CSV partitions contain unscoped/global rows.")
                current.add(identity)
            if domains.intersection(current):
                raise ValueError("CSV partitions overlap their declared source domain.")
            domains.update(current)
        return replace(
            first,
            content=ConcatenatedColumnarRows(
                tuple(output.content for output in values)
            ),
        )


@dataclass(frozen=True, kw_only=True)
class RenderedColumnarCsvOutput(
    Utf8TextOutput, ColumnarRows, Mapping[str, Sequence[object]]
):
    """Immutable CSV with a derived formatting view and exact raw partition keys.

    Composition alone consumes the derived cells under the identical writer
    policy. Physical dtype segments restore numerical promotion on header
    mismatch; sparse nonfinite codes recover distinctions erased by NULL.
    Exotic scalar carriers and identity columns share one immutable raw owner.
    Structural presence keeps sparse schema ordering distinct from empty text.
    """

    options: CsvOptions
    source_fields: tuple[FieldSpec, ...]
    rendered_columns: tuple[str, ...]
    partition_fields: tuple[str, ...]
    structural_presence: Mapping[str, bytes]
    physical_dtypes: Mapping[str, tuple[tuple[int, np.dtype], ...]]
    nonfinite_codes: Mapping[str, bytes]
    raw_columns: Mapping[str, np.ndarray]
    data_row_count: int
    header_content: bytes
    declared_object_measurement_domain_covered: bool = False
    object_row_identity: MeasurementObjectRowIdentity | None = None
    _format_fields: tuple[FieldSpec, ...] = field(init=False, repr=False, compare=False)
    _decoded_columns: dict[str, np.ndarray] = field(
        default_factory=dict, init=False, repr=False, compare=False
    )

    def __post_init__(self) -> None:
        if not self.content.startswith(self.header_content):
            raise ValueError("Realized CSV does not contain its rendered header.")
        if self.data_row_count < 0 or tuple(self.key_columns) != self.partition_fields:
            raise ValueError(
                "Realized CSV requires its exact declared partition columns."
            )
        if any(
            len(values) != self.data_row_count for values in self.key_columns.values()
        ):
            raise ValueError(
                "Realized CSV partition columns have inconsistent row counts."
            )
        retained = frozenset(
            (*self.rendered_columns, *self.key_columns, *self.structural_presence)
        )
        fields = tuple(
            source for source in self.source_fields if source.name in retained
        )
        declared = frozenset(field.name for field in fields)
        fields += tuple(
            FieldSpec(name, str, required=False)
            for name in self.rendered_columns
            if name not in declared
        )
        object.__setattr__(self, "_format_fields", fields)

    def __getstate__(self):
        # Serialize constructor evidence, not the lazily decoded formatting view.
        return {
            item.name: (dict(value) if isinstance(value, MappingProxyType) else value)
            for item in dataclass_fields(self)
            if item.init
            for value in (getattr(self, item.name),)
        }

    def __setstate__(self, state):
        for name, value in state.items():
            object.__setattr__(self, name, value)
        object.__setattr__(
            self,
            "structural_presence",
            MappingProxyType(dict(self.structural_presence)),
        )
        for name in ("physical_dtypes", "nonfinite_codes", "raw_columns"):
            object.__setattr__(self, name, MappingProxyType(dict(getattr(self, name))))
        for values in self.raw_columns.values():
            values.flags.writeable = False
        object.__setattr__(self, "_decoded_columns", {})
        self.__post_init__()

    @staticmethod
    def pack_nonfinite_codes(codes: np.ndarray) -> bytes:
        """Encode finite/NaN/+Inf/-Inf as two bits per original float cell."""
        return np.packbits(
            np.column_stack((codes & 1, codes >> 1)).reshape(-1)
        ).tobytes()

    def column_nonfinite_codes(self, name: str) -> np.ndarray:
        bits = self.nonfinite_codes.get(name)
        if bits is None:
            return np.zeros(self.data_row_count, dtype=np.uint8)
        pairs = np.unpackbits(
            np.frombuffer(bits, dtype=np.uint8), count=2 * self.data_row_count
        ).reshape(-1, 2)
        return pairs[:, 0] | (pairs[:, 1] << 1)

    @property
    def key_columns(self) -> Mapping[str, np.ndarray]:
        """Derive raw identity columns from the one retained carrier owner."""
        return MappingProxyType(
            {
                name: self.raw_columns[name]
                for name in self.partition_fields
                if name in self.raw_columns
            }
        )

    @property
    def columns(self) -> Mapping[str, Sequence[object]]:
        return self

    @property
    def fields(self) -> tuple[FieldSpec, ...]:
        return self._format_fields

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        return self.declared_object_measurement_domain_covered

    def row_count(self) -> int:
        return self.data_row_count

    def __len__(self) -> int:
        return len(self.fields)

    def __iter__(self):
        return iter(field.name for field in self.fields)

    def __contains__(self, name: object) -> bool:
        return any(field.name == name for field in self.fields)

    def present_mask(self, name: str) -> np.ndarray:
        bits = self.structural_presence.get(name)
        if bits is None:
            return np.full(self.data_row_count, name in self, dtype=bool)
        return np.unpackbits(
            np.frombuffer(bits, dtype=np.uint8), count=self.data_row_count
        ).astype(bool)

    def __getitem__(self, name: str) -> Sequence[object]:

        if name not in self:
            raise KeyError(name)
        if name in self.raw_columns:
            return self.raw_columns[name]
        if name in self._decoded_columns:
            return self._decoded_columns[name]
        if name not in self.rendered_columns:
            values = np.empty(self.data_row_count, dtype=object)
            values.fill(MEASUREMENT_SPARSE_CELL)
            values.flags.writeable = False
            self._decoded_columns[name] = values
            return values
        reader = self.options.read_csv(self.require_text_content())
        for _ in self.options.read_csv(self.header_content.decode("utf-8")):
            next(reader)
        decoded = {column: [] for column in self.rendered_columns}
        for row in reader:
            if len(row) != len(self.rendered_columns):
                raise ValueError(
                    "Realized CSV has an inconsistent physical column count."
                )
            for column, value in zip(self.rendered_columns, row, strict=True):
                decoded[column].append(value)
        for column, cells in decoded.items():
            if len(cells) != self.data_row_count:
                raise ValueError("Realized CSV has an inconsistent physical row count.")
            if column in self.raw_columns:
                continue
            segments = []
            codes = (
                self.column_nonfinite_codes(column)
                if column in self.nonfinite_codes
                else None
            )
            offset = 0
            for count, dtype in self.physical_dtypes.get(
                column, ((len(cells), np.dtype(object)),)
            ):
                texts = cells[offset : offset + count]
                if np.issubdtype(dtype, np.bool_):
                    values = np.asarray([text == "True" for text in texts], dtype=dtype)
                elif np.issubdtype(dtype, np.number) or np.issubdtype(dtype, np.str_):
                    # NULL erases nonfinite floats; restore their exact original
                    # class/sign below before numerical dtype promotion occurs.
                    values = np.asarray(
                        (
                            [text if text else "nan" for text in texts]
                            if np.issubdtype(dtype, np.floating)
                            else texts
                        ),
                        dtype=dtype,
                    )
                else:
                    values = np.asarray(texts, dtype=object)
                if np.issubdtype(dtype, np.floating) and codes is not None:
                    original = codes[offset : offset + count]
                    for code, _is_member, value in NONFINITE_FLOAT_CODES:
                        values[original == code] = value
                segments.append(values)
                offset += count
            values = np.concatenate(segments) if segments else np.empty(0, dtype=object)
            mask = self.present_mask(column)
            if not bool(np.all(mask)):
                values = values.astype(object)
                values[~mask] = MEASUREMENT_SPARSE_CELL
            values.flags.writeable = False
            self._decoded_columns[column] = values
        return self._decoded_columns[name]

    def iter_row_mappings(self):

        names = tuple(self)
        vectors = tuple(self[name] for name in names)
        for row in zip(*vectors, strict=True):
            yield {
                name: value
                for name, value in zip(names, row, strict=True)
                if not is_structural_missing_measurement_cell(value)
            }

    @property
    def source(self) -> ColumnarCsvOutput:
        """Derive the sole rerender consumer's view from this immutable artifact."""
        return ColumnarCsvOutput(
            path=self.path,
            content=self,
            options=self.options,
            metadata=self.metadata,
            variable_components=self.variable_components,
            sample_numbers_by_axis=self.sample_numbers_by_axis,
        )

    def table_shape(self) -> tuple[tuple[str, ...], int]:
        headers = tuple(self.options.read_csv(self.header_content.decode("utf-8")))
        return (
            (tuple(headers[0]), self.data_row_count + len(headers) - 1)
            if headers
            else ((), 0)
        )

    @classmethod
    def compose(
        cls,
        outputs: Sequence[RenderedColumnarCsvOutput],
        *,
        partition_fields: tuple[str, ...],
    ) -> RenderedColumnarCsvOutput:
        values = tuple(outputs)
        if not values or any(not isinstance(output, cls) for output in values):
            raise TypeError("CSV byte composition requires realized columnar outputs.")
        first = values[0]
        if any(not output.same_materialization_owner(first) for output in values):
            raise ValueError(
                "Realized CSV partitions declare incompatible output ownership."
            )
        for output in values:
            output.require_unnumbered_samples(
                "CSV source numbering must be composed by its existing owner."
            )
        if any(
            any(name not in output.key_columns for name in partition_fields)
            for output in values
        ):
            raise ValueError(
                "Realized CSV lacks its captured raw partition identity columns."
            )
        declared_fields = FieldSpec.merge_exact(
            (output.source_fields for output in values),
            context="realized CSV source fields",
        )
        source = ColumnarCsvOutput.compose(
            tuple(
                (
                    output
                    if output.source_fields == declared_fields
                    else replace(output, source_fields=declared_fields)
                ).source
                for output in values
            ),
            partition_fields=partition_fields,
        )
        if any(
            output.header_content != first.header_content
            or output.source_fields != first.source_fields
            for output in values
        ):
            result = source.realized_for_composition(partition_fields=partition_fields)
            return replace(result, source_fields=declared_fields)
        keys = {
            name: np.concatenate(tuple(output.key_columns[name] for output in values))
            for name in partition_fields
        }
        for vector in keys.values():
            vector.flags.writeable = False
        presence = {}
        for name in first:
            if any(name in output.structural_presence for output in values):
                presence[name] = np.packbits(
                    np.concatenate(
                        tuple(output.present_mask(name) for output in values)
                    )
                ).tobytes()
        physical_dtypes = {}
        nonfinite_codes = {}
        raw_columns = dict(keys)
        for name in first.rendered_columns:
            physical_dtypes[name] = tuple(
                segment
                for output in values
                for segment in output.physical_dtypes.get(
                    name, ((output.data_row_count, np.dtype(object)),)
                )
            )
            if any(name in output.nonfinite_codes for output in values):
                codes = np.concatenate(
                    tuple(output.column_nonfinite_codes(name) for output in values)
                )
                nonfinite_codes[name] = cls.pack_nonfinite_codes(codes)
            if name not in partition_fields and any(
                name in output.raw_columns for output in values
            ):
                # Exotic columns require their exact original carrier. Other
                # numerical/display columns remain compact and undecoded.
                raw = np.concatenate(
                    tuple(output.column_values(name) for output in values)
                )
                raw.flags.writeable = False
                raw_columns[name] = raw
        return replace(
            first,
            content=first.header_content
            + b"".join(
                output.content[len(output.header_content) :] for output in values
            ),
            partition_fields=partition_fields,
            structural_presence=MappingProxyType(presence),
            physical_dtypes=MappingProxyType(physical_dtypes),
            nonfinite_codes=MappingProxyType(nonfinite_codes),
            raw_columns=MappingProxyType(raw_columns),
            data_row_count=sum(output.data_row_count for output in values),
        )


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


def csv_render(data: MaterializationValue, options: CsvOptions) -> str:
    """Render data through the CSV format owner (public API replacing CsvOptions.render)."""
    rendered = options.render(data)
    if rendered is not None:
        return rendered
    return _render_csv(data, options)


def csv_render_parts(
    options: CsvOptions,
    rows: ColumnarRows,
    *,
    schema: tuple[tuple[str, ...], tuple[tuple[str, ...], ...]] | None = None,
) -> tuple[str, str]:
    """Derive header and complete CSV (public API replacing CsvOptions.render_parts)."""
    rendered = options.render_parts(rows, schema=schema)
    if rendered is not None:
        return rendered
    columns, _headers = options.csv_schema(rows) if schema is None else schema
    return _render_csv_rows((), columns), csv_render(rows, options)


def _render_csv(data: MaterializationValue, options: CsvOptions) -> str:
    if isinstance(data, pd.DataFrame):
        return data.set_axis(
            _csv_header(tuple(str(column) for column in data.columns)), axis=1
        ).to_csv(index=False)
    if isinstance(data, ColumnarRows):
        return _render_csv_rows(
            data.row_mappings(),
            tuple(field.name for field in data.fields),
        )

    if direct_rows := _direct_csv_mapping_rows(data, options):
        rows, fieldnames = direct_rows
        return _render_csv_rows(rows, fieldnames)
    if direct_object_rows := _direct_csv_object_rows(data, options):
        rows, fieldnames = direct_object_rows
        return _render_csv_object_rows(rows, fieldnames)

    rows = TabularRowsAuthority.build(data, options)
    if not rows and options.fields:
        return _render_csv_rows((), tuple(options.fields))
    if not rows:
        return pd.DataFrame(rows).to_csv(index=False)
    return _render_csv_rows(
        rows,
        CsvFieldnamesAuthority.fieldnames(rows, DeclaredFieldsPresence.from_optional(options.fields)),
    )


def _direct_csv_mapping_rows(
    data: MaterializationValue,
    options: CsvOptions,
) -> tuple[Sequence[Mapping], tuple[str, ...]] | None:
    """Return existing mapping rows when generic extraction would be a no-op."""
    rows = options.direct_rows_if_unextracted(data)
    if rows is None:
        return None
    if not rows:
        if options.fields:
            return rows, tuple(options.fields)
        return None
    first_row = rows[0]
    if not isinstance(first_row, Mapping):
        return None

    fieldnames = CsvFieldnamesAuthority.fieldnames(data, DeclaredFieldsPresence.from_optional(options.fields))
    if (
        TabularRowsAuthority.SLICE_INDEX_FIELD in fieldnames
        and TabularRowsAuthority.SLICE_INDEX_FIELD not in first_row
    ):
        return None
    return data, fieldnames


def _direct_csv_object_rows(
    data: MaterializationValue,
    options: CsvOptions,
) -> tuple[Sequence, tuple[str, ...]] | None:
    """Return object rows when declared fields let us avoid dict materialization."""
    rows = options.direct_rows_if_unextracted(data)
    if rows is None or not options.has_fields():
        return None
    if not rows:
        return rows, tuple(options.fields)
    first_row = rows[0]
    if isinstance(first_row, Mapping):
        return None
    if not CsvObjectRowAuthority.accepts(first_row):
        return None
    return data, tuple(options.fields)


def _render_csv_rows(
    rows: Sequence[Mapping],
    fieldnames: Sequence[str],
) -> str:
    output = io.StringIO()
    ordered_fieldnames = tuple(fieldnames)
    writer = csv.writer(output)
    writer.writerow(_csv_header(ordered_fieldnames))
    writer.writerows(
        tuple(row.get(fieldname) for fieldname in ordered_fieldnames) for row in rows
    )
    return output.getvalue()


def _csv_header(fieldnames: tuple[str, ...]) -> tuple[str, ...]:
    """Spell written row fields in the active domain's measurement dialect."""
    return MeasurementDialect.for_active_family().row_field_names(fieldnames)


def _render_csv_object_rows(
    rows: Sequence,
    fieldnames: Sequence[str],
) -> str:
    output = io.StringIO()
    ordered_fieldnames = tuple(fieldnames)
    writer = csv.writer(output)
    writer.writerow(_csv_header(ordered_fieldnames))
    writer.writerows(
        CsvObjectRowAuthority.values(row, ordered_fieldnames) for row in rows
    )
    return output.getvalue()


class CsvObjectRowAuthority:
    """Read declared fields from object rows without structural probing at write time."""

    @staticmethod
    def accepts(row: MaterializationValue) -> bool:
        return is_dataclass(row)

    @staticmethod
    def values(row: MaterializationValue, fieldnames: Sequence[str]) -> tuple:
        fields = tabular_row_from_payload(row, fieldnames)
        return tuple(
            CsvObjectRowAuthority.field_value(fields, fieldname)
            for fieldname in fieldnames
        )

    @staticmethod
    def field_value(fields: Mapping, fieldname: str) -> MaterializationValue:
        if fieldname in fields:
            return fields[fieldname]
        return None


class DeclaredFieldsPresence(ABC):
    """Presence family for declared_fields in CsvFieldnamesAuthority.fieldnames."""

    @abstractmethod
    def for_declared_fields_fieldnames(self, rows: Sequence[Mapping]) -> tuple[str, ...]:
        """Apply declared_fields presence in CsvFieldnamesAuthority.fieldnames."""
        ...

    @classmethod
    def from_optional(cls, value: Sequence[str] | None) -> DeclaredFieldsPresence:
        return AbsentDeclaredFieldsPresence() if value is None else HeldDeclaredFieldsPresence(value)


@dataclass(frozen=True)
class AbsentDeclaredFieldsPresence(DeclaredFieldsPresence):
    """Absent `DeclaredFieldsPresence` carrying no value."""

    def for_declared_fields_fieldnames(self, rows: Sequence[Mapping]) -> tuple[str, ...]:
        fieldnames: list[str] = []
        seen: set[str] = set()
        for row in rows:
            for fieldname in row:
                if fieldname in seen:
                    continue
                seen.add(fieldname)
                fieldnames.append(fieldname)
        return tuple(fieldnames)


@dataclass(frozen=True)
class HeldDeclaredFieldsPresence(DeclaredFieldsPresence):
    """Held `DeclaredFieldsPresence` carrying its present value."""

    value: Sequence[str]

    def for_declared_fields_fieldnames(self, rows: Sequence[Mapping]) -> tuple[str, ...]:
        return tuple(self.value)


class CsvFieldnamesAuthority:
    """Own CSV field order for direct and extracted row materialization."""

    @staticmethod
    def fieldnames(
        rows: Sequence[Mapping],
        declared_fields: DeclaredFieldsPresence,
    ) -> tuple[str, ...]:
        return declared_fields.for_declared_fields_fieldnames(rows)


@dataclass(frozen=True)
class SavedMaterializationOutputs:
    """Backend-indexed outputs from completed saves, independent of artifact kind."""

    outputs_by_backend: Mapping[str, tuple[Output, ...]]

    def outputs_for_backend(self, backend: str) -> tuple[Output, ...]:
        return self.outputs_by_backend.get(backend, ())

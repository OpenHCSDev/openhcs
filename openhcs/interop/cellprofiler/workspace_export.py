"""Authored CellProfiler Analyst workspace panels and their external grammar."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from openhcs.processing.backends.cellprofiler.io_and_display.export_to_database import (
        ExportToDatabaseModule,
    )

from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from arraypipe.util.field_spec import FieldSpec

from openhcs.interop.cellprofiler.measurement_scope import CELLPROFILER_SCOPE_NAMES

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum


from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
)

from openhcs.interop.cellprofiler.cellprofiler_literals import (
    cellprofiler_setting_literal,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import optional_setting_value
from openhcs.interop.cellprofiler.settings_binder import parse_cellprofiler_bool



def _image_axis_field(axis: CPAWorkspaceAxis) -> str:
    return (
        CellProfilerDatabaseColumnDialect()
        .for_subject(
            MeasurementSubject(
                MeasurementScope.SAMPLE,
                CELLPROFILER_SCOPE_NAMES[MeasurementScope.SAMPLE],
            ),
        )
        .measurement_field(FieldSpec(axis.measurement, None))
        .name
    )


def _object_axis_field(axis: CPAWorkspaceAxis) -> str:
    return (
        CellProfilerDatabaseColumnDialect()
        .for_subject(
            MeasurementSubject(MeasurementScope.OBJECT, axis.object_name),
        )
        .measurement_field(FieldSpec(axis.measurement, None))
        .name
    )


def _index_axis_field(axis: CPAWorkspaceAxis) -> str:
    if axis.index not in ("ImageNumber", "Group_Index"):
        raise ValueError(f"Unsupported CPA workspace index {axis.index!r}.")
    return axis.index


def _image_axis_table(dialect: CellProfilerDatabaseColumnDialect) -> str:
    return dialect.image_table_name()


def _object_axis_table(dialect: CellProfilerDatabaseColumnDialect) -> str:
    # CP4281 workspace references Per_Object even for per-object exports.
    return dialect.combined_object_table_name()


class CPAWorkspaceAxisKind(Enum):
    """Declared CellProfiler Analyst workspace axis kinds."""

    _field_builder: Callable[[CPAWorkspaceAxis], str]
    _table_builder: Callable[[CellProfilerDatabaseColumnDialect], str]

    IMAGE = ("Image", _image_axis_field, _image_axis_table)
    OBJECT = ("Object", _object_axis_field, _object_axis_table)
    INDEX = ("Index", _index_axis_field, _image_axis_table)

    def __new__(
        cls,
        value: str,
        field_builder: Callable[[CPAWorkspaceAxis], str],
        table_builder: Callable[[CellProfilerDatabaseColumnDialect], str],
    ):
        member = object.__new__(cls)
        member._value_ = value
        member._field_builder = field_builder
        member._table_builder = table_builder
        return member

    @classmethod
    def from_setting(cls, kind: str) -> CPAWorkspaceAxisKind:
        for member in cls:
            if member.value == kind:
                return member
        raise ValueError(f"Unsupported CPA workspace measurement type {kind!r}.")

    def projected(
        self, axis: CPAWorkspaceAxis, dialect: CellProfilerDatabaseColumnDialect
    ) -> tuple[str, str]:
        field = self._field_builder(axis)
        table = self._table_builder(dialect)
        if not field or any(c in field for c in "\n\r\t"):
            raise ValueError("CPA workspace axis must have a single nonempty field.")
        return field, table


@dataclass(frozen=True)
class CPAWorkspaceAxis:
    """One authored axis; Image/Object/Index projection owned by ``kind``."""

    kind: CPAWorkspaceAxisKind
    object_name: str
    measurement: str
    index: str

    @classmethod
    def from_settings(
        cls, kind: str, object_name: str, measurement: str, index: str
    ) -> CPAWorkspaceAxis:
        return cls(CPAWorkspaceAxisKind.from_setting(kind), object_name, measurement, index)


class CPAWorkspacePanelKind(Enum):
    """Declared CellProfiler Analyst workspace display tool kinds."""

    display_name: str
    is_two_axis: bool
    x_axis_label: str
    x_table_label: str

    SCATTER = ("ScatterPlot", "Scatter", True, "x-axis", "x-table")
    DENSITY = ("DensityPlot", "Density", True, "x-axis", "x-table")
    HISTOGRAM = ("Histogram", "Histogram", False, "x-axis", "table")
    PLATE_VIEWER = ("PlateViewer", "PlateViewer", False, "measurement", "table")
    BOX = ("BoxPlot", "BoxPlot", False, "x-axis", "table")

    def __new__(
        cls,
        value: str,
        display_name: str,
        is_two_axis: bool,
        x_axis_label: str,
        x_table_label: str,
    ):
        member = object.__new__(cls)
        member._value_ = value
        member.display_name = display_name
        member.is_two_axis = is_two_axis
        member.x_axis_label = x_axis_label
        member.x_table_label = x_table_label
        return member

    @classmethod
    def from_setting(cls, tool: str) -> CPAWorkspacePanelKind:
        for member in cls:
            if member.value == tool:
                return member
        raise ValueError(f"Unsupported CPA workspace display tool {tool!r}.")

    def rows(
        self,
        x: CPAWorkspaceAxis,
        y: CPAWorkspaceAxis,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> tuple[tuple[str, str], ...]:
        field, table = x.kind.projected(x, dialect)
        base = ((self.x_axis_label, field), (self.x_table_label, table))
        if self.is_two_axis:
            y_field, y_table = y.kind.projected(y, dialect)
            return (*base, ("y-axis", y_field), ("y-table", y_table))
        return base

    def external_fields(self) -> tuple[str, ...]:
        base = (self.x_axis_label, self.x_table_label)
        if self.is_two_axis:
            return (*base, "y-axis", "y-table")
        return base


@dataclass(frozen=True)
class CPAWorkspacePanel:
    """One substitutable workspace tool; shared ordered external rendering."""

    kind: CPAWorkspacePanelKind
    x: CPAWorkspaceAxis
    y: CPAWorkspaceAxis

    @classmethod
    def bound_settings(
        cls, module: ModuleBlock, declaration: type[ExportToDatabaseModule]
    ) -> dict[str, object]:
        count_value = optional_setting_value(
            module, declaration.workspace_measurement_count_setting
        )
        count = 0 if count_value is None else int(count_value)
        names = (
            declaration.workspace_display_tool_setting,
            declaration.workspace_x_type_setting,
            declaration.workspace_x_measurement_setting,
            declaration.workspace_x_index_setting,
            declaration.workspace_y_type_setting,
            declaration.workspace_y_measurement_setting,
            declaration.workspace_y_index_setting,
        )
        values = tuple(module.get_setting_values(name.canonical) for name in names)
        for name, rows in zip(names, values, strict=True):
            declaration._require_record_count(count, name, rows)
        objects = module.get_setting_values(
            declaration.workspace_object_name_setting.canonical
        )
        declaration._require_record_count(
            count * 2, declaration.workspace_object_name_setting, objects
        )
        wants_value = optional_setting_value(
            module, declaration.wants_workspace_file_setting
        )
        wants = wants_value is not None and parse_cellprofiler_bool(wants_value)
        (
            tools,
            x_types,
            x_measurements,
            x_indices,
            y_types,
            y_measurements,
            y_indices,
        ) = values
        panels = (
            tuple(
                cls.from_settings(
                    tool,
                    CPAWorkspaceAxis.from_settings(
                        x_types[i], objects[2 * i], x_measurements[i], x_indices[i]
                    ),
                    CPAWorkspaceAxis.from_settings(
                        y_types[i], objects[2 * i + 1], y_measurements[i], y_indices[i]
                    ),
                )
                for i, tool in enumerate(tools)
            )
            if wants
            else ()
        )
        return (
            {"wants_workspace_file": True, "workspace_panels": panels} if wants else {}
        )

    @classmethod
    def setting_records(
        cls,
        declaration: type[ExportToDatabaseModule],
        *,
        wants_workspace_file: bool,
        workspace_panels: tuple[CPAWorkspacePanel, ...],
        **other_export_parameters: object,
    ) -> tuple[ModuleSetting, ...]:
        """Project workspace records from the already-bound public export call."""
        del other_export_parameters
        records = [
            ModuleSetting(
                declaration.workspace_measurement_count_setting.canonical,
                str(len(workspace_panels)),
            ),
            ModuleSetting(
                declaration.wants_workspace_file_setting.canonical,
                cellprofiler_setting_literal(wants_workspace_file),
            ),
        ]
        for panel in workspace_panels:
            values = (
                (declaration.workspace_display_tool_setting, panel.kind.value),
                (declaration.workspace_x_type_setting, panel.x.kind.value),
                (declaration.workspace_object_name_setting, panel.x.object_name),
                (declaration.workspace_x_measurement_setting, panel.x.measurement),
                (declaration.workspace_x_index_setting, panel.x.index),
                (declaration.workspace_y_type_setting, panel.y.kind.value),
                (declaration.workspace_object_name_setting, panel.y.object_name),
                (declaration.workspace_y_measurement_setting, panel.y.measurement),
                (declaration.workspace_y_index_setting, panel.y.index),
            )
            records.extend(
                ModuleSetting(name.canonical, value) for name, value in values
            )
        return tuple(records)

    @classmethod
    def from_settings(
        cls, tool: str, x: CPAWorkspaceAxis, y: CPAWorkspaceAxis
    ) -> CPAWorkspacePanel:
        panel = cls(CPAWorkspacePanelKind.from_setting(tool), x, y)
        panel.kind.rows(panel.x, panel.y, CellProfilerDatabaseColumnDialect())
        return panel

    @classmethod
    def parse_workspace(
        cls, text: str
    ) -> tuple[tuple[str, tuple[tuple[str, str], ...]], ...]:
        """Read ordered panel meaning; reject unknown tools, fields and layout."""
        lines = text.splitlines()
        if len(lines) < 3 or lines[:2] != [
            "CellProfiler Analyst workflow",
            "version: 1",
        ]:
            raise ValueError("Invalid CPA workspace header.")
        if not lines[2].startswith("CP version : ") or not lines[2][13:].isdigit():
            raise ValueError("Invalid CPA workspace CellProfiler version.")
        tools = {kind.display_name: kind for kind in CPAWorkspacePanelKind}
        panels: list[tuple[str, tuple[tuple[str, str], ...]]] = []
        current: CPAWorkspacePanelKind | None = None
        rows: list[tuple[str, str]] = []
        for line in (*lines[3:], ""):
            if not line:
                if current is not None:
                    expected = current.external_fields()
                    if tuple(key for key, value in rows) != expected or any(
                        not value for key, value in rows
                    ):
                        raise ValueError(
                            f"Invalid CPA workspace {current.display_name} fields."
                        )
                    panels.append((current.display_name, tuple(rows)))
                    current, rows = None, []
                continue
            if current is None:
                if line not in tools:
                    raise ValueError(f"Unknown CPA workspace tool {line!r}.")
                current = tools[line]
            else:
                if not line.startswith("\t") or ": " not in line:
                    raise ValueError("Invalid CPA workspace panel field layout.")
                key, value = line[1:].split(": ", 1)
                rows.append((key, value))
        return tuple(panels)


def render_cpa_workspace(
    dialect: CellProfilerDatabaseColumnDialect,
    panels: tuple[CPAWorkspacePanel, ...],
) -> str:
    """Render the requested CPA workspace through the export's actual table dialect."""
    sections = tuple(
        "\n"
        + panel.kind.display_name
        + "\n"
        + "\n".join(
            f"\t{key}: {value}" for key, value in panel.kind.rows(panel.x, panel.y, dialect)
        )
        + "\n"
        for panel in panels
    )
    return (
        "CellProfiler Analyst workflow\nversion: 1\nCP version : 4281\n"
        + "".join(sections)
    )

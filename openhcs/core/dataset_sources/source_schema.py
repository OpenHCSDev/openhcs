"""Filename parser for OpenHCS source-schema virtual workspaces."""

from __future__ import annotations

from openhcs.core.axes.axis_declarations import AxisFamily, GridAddressed
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.components.parser_metaprogramming import FilenameParseResult


class SourceSchemaFilenameParser(FilenameParser):
    """Parser for normalized filenames emitted by source-schema materialization."""

    def __init__(self, filemanager=None, pattern_format=None):
        super().__init__()
        self.filemanager = filemanager
        self.pattern_format = pattern_format

    @classmethod
    def can_parse(cls, filename: str) -> bool:
        return OpenHCSPlaneAddress.from_filename(filename) is not None

    def parse_filename(self, filename: str) -> FilenameParseResult | None:
        parsed = OpenHCSPlaneAddress.from_filename(filename)
        if parsed is None:
            return None
        return FilenameParseResult(
            parsed.address.parsed_component_values(),
            extension=parsed.extension,
        )

    def extract_component_coordinates(self, component_value: str) -> tuple[str, str]:
        """Row and column of a grid-addressed value; one row for any other value."""

        grid_axes = AxisFamily.active().with_role(GridAddressed)
        if grid_axes and grid_axes[0].grid_index(component_value) is not None:
            return grid_axes[0].grid_coordinates(component_value)
        return str(component_value), ""

    def construct_filename(self, components: FilenameParseResult) -> str:
        address = OpenHCSPlaneAddress.from_component_values(
            (component, components.required_value(component))
            for component, _value in components.declared_values()
        )
        return address.filename(extension=components.extension)


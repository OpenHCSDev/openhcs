from __future__ import annotations

import re
from collections.abc import Iterable
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from openhcs._presence import OptionalPresence
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.components.component_values import AxisValues
from openhcs.core.source.source_matching import source_component_metadata_raw_value
from openhcs.core.source.source_metadata import SourceMetadataMapping


@dataclass(frozen=True, init=False)
class OpenHCSPlaneAddress:
    """Canonical OpenHCS logical address for one image plane."""

    _components: AxisValues[str]

    def __init__(
        self,
        component_values: Iterable[tuple[type[Axis], object]],
    ) -> None:
        components = AxisValues(component_values)
        normalized_values: list[tuple[type[Axis], str]] = []
        for component, value in components.items():
            if value is None or value == "":
                raise ValueError(
                    f"{component.name} cannot be empty in an OpenHCS plane address."
                )
            normalized_values.append((component, component.normalize_value(value)))
        object.__setattr__(
            self, "_components", AxisValues(normalized_values)
        )

    def component_values(self) -> AxisValues[str]:
        """Return address values keyed by declared axis."""

        return self._components

    def value_for(self, component: type[Axis]) -> str:
        """Return one logical coordinate through its nominal declaration."""

        return self._components.value_for(component)

    def with_value(
        self,
        component: type[Axis],
        value: object,
    ) -> OpenHCSPlaneAddress:
        """Return an address with one declared coordinate replaced."""

        self._components.value_for(component)
        return type(self)(
            (
                declared_component,
                value if declared_component is component else current_value,
            )
            for declared_component, current_value in self._components.items()
        )

    def __hash__(self) -> int:
        return hash(self._components.declared_values())

    def as_component_metadata(self) -> dict[str, str]:
        """Return parser-compatible component metadata."""

        return dict(self.component_values().wire_mapping())

    def parsed_component_values(
        self,
    ) -> tuple[tuple[type[Axis], str | int], ...]:
        """Project canonical identities onto parsed filename scalar values."""

        return tuple(
            (component, _coordinate_value(value))
            for component, value in self.component_values().items()
        )

    @staticmethod
    def component_token(value: object) -> str:
        """Encode one exact identity as a filename-safe component token."""

        encoded = "".join(
            (
                chr(byte)
                if (
                    48 <= byte <= 57
                    or 65 <= byte <= 90
                    or 97 <= byte <= 122
                    or byte in (45, 46)
                )
                else f"%{byte:02X}"
            )
            for byte in str(value).encode("utf-8")
        )
        if not encoded:
            raise ValueError("Source component tokens cannot be empty.")
        return encoded

    @classmethod
    def from_component_values(
        cls,
        component_values: Iterable[tuple[type[Axis], object]],
    ) -> OpenHCSPlaneAddress:
        """Create an address from nominal OpenHCS component values."""

        return cls(component_values)

    @classmethod
    def from_complete_source_metadata(
        cls,
        metadata: OptionalPresence[SourceMetadataMapping],
    ) -> OpenHCSPlaneAddress | None:
        """Return one address only when every declared component is scalar."""

        for resolved in metadata:
            component_values = tuple(
                (
                    component,
                    source_component_metadata_raw_value(resolved, component),
                )
                for component in AxisFamily.active().axes
            )
            if any(value is None for _component, value in component_values):
                return None
            return cls(component_values)
        return None

    def filename(self, extension: str = ".tif") -> str:
        """Spell this address as an OpenHCS plane filename.

        The partition value leads; each variable axis follows in declaration
        order as its declared filename token.
        """

        family = AxisFamily.active()
        return (
            self.value_for(family.partition_axis())
            + "".join(
                f"_{axis.filename_token(self.value_for(axis))}"
                for axis in family.variable_axes()
            )
            + extension
        )

    @classmethod
    def from_filename(cls, filename: str) -> OpenHCSPlaneFilename | None:
        family = AxisFamily.active()
        match = _plane_filename_pattern(family).match(Path(str(filename)).name)
        if match is None:
            return None
        ordered_axes = (family.partition_axis(), *family.variable_axes())
        return OpenHCSPlaneFilename(
            address=cls.from_component_values(
                (
                    (axis, _coordinate_value(match.group(f"axis{index}")))
                    for index, axis in enumerate(ordered_axes)
                )
            ),
            extension=match.group("extension"),
        )


@dataclass(frozen=True)
class OpenHCSPlaneFilename:
    """Parsed canonical OpenHCS plane address and its file extension."""

    address: OpenHCSPlaneAddress
    extension: str

    def __post_init__(self) -> None:
        extension = str(self.extension).strip()
        if not extension:
            raise ValueError("OpenHCS plane filename extension cannot be empty")
        if not extension.startswith("."):
            extension = f".{extension}"
        object.__setattr__(self, "extension", extension)


def _coordinate_value(value: str) -> str | int:
    return int(value) if value.isdecimal() else value


@lru_cache(maxsize=8)
def _plane_filename_pattern(family: type[AxisFamily]) -> re.Pattern[str]:
    """Plane filename grammar derived from the family's declared tokens."""

    variable_axes = family.variable_axes()
    tokens = "".join(
        f"_{re.escape(axis.filename_prefix or '')}"
        f"(?P<axis{index}>[^_{'.' if index == len(variable_axes) else ''}]+)"
        for index, axis in enumerate(variable_axes, start=1)
    )
    return re.compile(
        rf"^(?P<axis0>[^_]+){tokens}(?:_[^.]*)?(?P<extension>(?:\.\w+)+)$"
    )

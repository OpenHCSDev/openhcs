from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Mapping, Union

from polystore.filemanager import FileManager

from openhcs.constants.constants import Backend
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.components.component_values import AxisValues
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup


@dataclass(frozen=True, slots=True, init=False, eq=False)
class MetadataComponentValues(Mapping[str, str | None]):
    """Immutable display labels for the values of one image component."""

    _entries: tuple[tuple[str, str | None], ...]

    def __init__(self, values: Mapping[object, object | None]) -> None:
        object.__setattr__(
            self,
            "_entries",
            tuple(
                (
                    str(key),
                    None if label is None else str(label),
                )
                for key, label in values.items()
            ),
        )

    def __getitem__(self, key: str) -> str | None:
        for declared_key, label in self._entries:
            if declared_key == key:
                return label
        raise KeyError(key)

    def __iter__(self) -> Iterator[str]:
        return (key for key, _ in self._entries)

    def __len__(self) -> int:
        return len(self._entries)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Mapping):
            return NotImplemented
        return dict(self.items()) == dict(other.items())


MetadataComponentValuesInput = Mapping[object, object | None]


class MetadataComponentValueSet:
    """Complete immutable metadata keyed by declared axis."""

    __slots__ = ("_component_values",)

    def __init__(
        self,
        component_values: Iterable[
            tuple[type[Axis], MetadataComponentValuesInput | None]
        ],
    ) -> None:
        self._component_values = AxisValues(
            (
                (
                    component,
                    None if values is None else MetadataComponentValues(values),
                )
                for component, values in component_values
            )
        )

    @classmethod
    def from_partial(
        cls,
        component_values: Iterable[
            tuple[type[Axis], MetadataComponentValuesInput | None]
        ],
    ) -> MetadataComponentValueSet:
        """Fill undeclared metadata axes with an explicit unavailable value."""

        partial = AxisValues.from_partial(
            component_values,
            missing_value=None,
        )
        return cls(partial.declared_values())

    def component_values(
        self,
    ) -> tuple[tuple[type[Axis], MetadataComponentValues | None], ...]:
        """Return component metadata in the order declared by OpenHCS axes."""
        return self._component_values.declared_values()


@dataclass(frozen=True)
class AnalysisResultDirectory:
    """Named analysis-results directory declared by dataset metadata."""

    subdirectory_name: str
    path: Path
    source_projection: VirtualWorkspaceSourceProjection | None = None

    @classmethod
    def from_declared_path(
        cls,
        subdirectory_name: str,
        path: Path,
        source_projection: VirtualWorkspaceSourceProjection | None = None,
    ) -> AnalysisResultDirectory | None:
        """Keep declared directories that exist, without inventing missing results."""
        if not path.exists():
            return None
        if not path.is_dir():
            raise NotADirectoryError(
                f"Analysis metadata subdirectory {subdirectory_name!r} "
                f"declares a non-directory results path: {path}"
            )
        return cls(subdirectory_name, path, source_projection)

    def source_binding_for(
        self, virtual_path: str, full_path: str
    ) -> SourceProjection | None:
        """Resolve a file through the source bindings this directory's metadata declares."""
        if self.source_projection is None:
            return None
        return self.source_projection.source_projection_for(
            VirtualWorkspacePathLookup.from_paths(virtual_path, full_path)
        )


def list_relative_disk_image_files(
    filemanager: FileManager,
    dataset_root: Union[str, Path],
    *,
    recursive: bool,
) -> list[str]:
    """List disk-backed image files relative to a declared plate root."""
    root_path = Path(dataset_root)
    image_paths = filemanager.list_image_files(
        root_path,
        Backend.DISK.value,
        recursive=recursive,
    )
    relative_paths: list[str] = []
    for image_path in image_paths:
        path = Path(image_path)
        if path.is_absolute():
            relative_paths.append(path.relative_to(root_path).as_posix())
        else:
            relative_paths.append(path.as_posix())
    return sorted(relative_paths)

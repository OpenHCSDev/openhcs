from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from functools import lru_cache
from pathlib import Path
from typing import ClassVar, TypeAlias

from metaclass_registry import AutoRegisterMeta
from polystore.filemanager import FileManager

from openhcs.core.materialization.constants import WriteMode
from openhcs.core.materialization.options import FileOutputOptions
from openhcs.core.materialization.outputs import Output, RawBackendKwargs
from openhcs.core.source.source_path_identity import source_path_identity

logger = logging.getLogger(__name__)


NormalizedBackendKwargs: TypeAlias = dict[str, "BackendCallKwargs"]


class PathSuffixes:
    """Filename suffixes recognized by materialization path normalization."""

    ROI_ZIP: ClassVar[str] = ".roi.zip"
    ROI: ClassVar[str] = ".roi"
    PKL: ClassVar[str] = ".pkl"


class PathHelper:
    """Path helper parameterized by output options."""

    def __init__(self, base_path: str, options: FileOutputOptions):
        self.base_path = self._strip_path(base_path, options)
        self.parent = self.base_path.parent
        self.name = self.base_path.name

    @staticmethod
    def _strip_path(path: str, options: FileOutputOptions) -> Path:
        return Path(
            _cached_stripped_materialization_path(
                path,
                options.strip_pkl,
                options.strip_roi_suffix,
            )
        )

    def with_suffix(self, suffix: str) -> str:
        return str(self.parent / f"{self.name}{suffix}")

    def source_identity_base_path(self, options: FileOutputOptions) -> Path | None:
        """Return the source-identity base path when it already names this output."""
        suffix = options.primary_output_suffix
        return options.filename_identity.handle_source_identity_base_path(suffix, self)

    def primary_output_path(self, options: FileOutputOptions) -> str:
        """Return a writer output path, preserving matching source-identity paths."""
        source_path = self.source_identity_base_path(options)
        if source_path is not None:
            return str(source_path)
        return self.with_suffix(options.primary_output_suffix)

    def primary_output_basename(self, options: FileOutputOptions) -> str:
        """Return basename for derived outputs from the same writer."""
        source_path = self.source_identity_base_path(options)
        if source_path is None:
            return self.name
        return source_path.name[: -len(options.primary_output_suffix)]

    def related_output_path(
        self,
        options: FileOutputOptions,
        related_suffix: str,
    ) -> str:
        """Return a side output path sharing the primary output basename."""
        return str(
            self.parent / f"{self.primary_output_basename(options)}{related_suffix}"
        )

    def patterned_output_path(
        self,
        options: FileOutputOptions,
        pattern: str,
        *,
        index: int,
        preserve_single_source_output: bool = False,
    ) -> str:
        """Return an indexed output path using this writer's primary basename."""
        source_path = self.source_identity_base_path(options)
        if preserve_single_source_output and source_path is not None:
            return str(source_path)
        return str(
            self.parent
            / f"{self.primary_output_basename(options)}{pattern.format(index=index)}"
        )


@lru_cache(maxsize=65536)
def _cached_stripped_materialization_path(
    path: str,
    strip_pkl: bool,
    strip_roi_suffix: bool,
) -> str:
    """Return a materialization base path stripped according to writer flags."""
    p = Path(path)
    name = p.name

    name = name.removesuffix(PathSuffixes.ROI_ZIP)

    if strip_pkl and name.endswith(PathSuffixes.PKL):
        name = name[: -len(PathSuffixes.PKL)]
    if strip_roi_suffix and name.endswith(PathSuffixes.ROI):
        name = name[: -len(PathSuffixes.ROI)]

    return str(p.with_name(name))


class WriteModePathPolicy(ABC, metaclass=AutoRegisterMeta):
    """Apply existing-path policy for one write mode."""

    __registry_key__ = "write_mode"
    __skip_if_no_key__ = True

    write_mode: ClassVar[WriteMode | None] = None

    @abstractmethod
    def prepare_existing_path(
        self, saver: BackendSaver, backend: str, path: str
    ) -> None:
        """Prepare an already-existing backend path before saving."""


EMPTY_BACKEND_CALL_KWARGS = RawBackendKwargs()


class BackendSaver:
    """Centralized multi-backend saving."""

    def __init__(
        self,
        backends: list[str],
        filemanager: FileManager,
        backend_kwargs: NormalizedBackendKwargs,
        *,
        write_mode: WriteMode,
    ):
        self.backends = backends
        self.filemanager = filemanager
        self.backend_kwargs = backend_kwargs
        self.write_mode = write_mode

    def save_all(
        self,
        outputs: Sequence[Output],
    ) -> Mapping[str, tuple[Output, ...]]:
        saved_outputs: dict[str, tuple[Output, ...]] = {}
        for backend in self.backends:
            backend_instance = self.filemanager._get_backend(backend)
            output_acceptance = tuple(
                (
                    output,
                    backend_instance.accepts_payload(output.content, output.path),
                )
                for output in outputs
            )
            supported_outputs = tuple(
                output for output, accepted in output_acceptance if accepted
            )
            skipped_outputs = tuple(
                output for output, accepted in output_acceptance if not accepted
            )
            for output in skipped_outputs:
                logger.info(
                    "Skipping backend %s for unsupported materialization path %s",
                    backend,
                    output.path,
                )
            for output in supported_outputs:
                self._prepare_path(backend, backend_instance, output.path)
            if not supported_outputs:
                continue
            if backend in self.backend_kwargs:
                kwargs_payload = self.backend_kwargs[backend]
            else:
                kwargs_payload = EMPTY_BACKEND_CALL_KWARGS
            written_outputs: list[Output] = []
            for batch_outputs, kwargs in kwargs_payload.filemanager_batches(
                supported_outputs
            ):
                self.filemanager.save_batch(
                    [output.content for output in batch_outputs],
                    [output.path for output in batch_outputs],
                    backend,
                    **kwargs,
                )
                written_outputs.extend(batch_outputs)
            saved_outputs[backend] = tuple(written_outputs)
        return saved_outputs

    def _prepare_path(self, backend: str, backend_instance, path: str) -> None:
        if backend_instance.requires_filesystem_validation:
            self._prepare_filesystem_path(backend, path)

    def _prepare_filesystem_path(self, backend: str, path: str) -> None:
        self.filemanager.ensure_directory(
            str(source_path_identity(path).parent), backend
        )

        if not self.filemanager.exists(path, backend):
            return

        WriteModePathPolicy.__registry__[self.write_mode]().prepare_existing_path(
            self,
            backend,
            path,
        )

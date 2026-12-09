"""Java BioFormats metadata reader adapter."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path

from polystore.bioformats_java import (
    BioFormatsJavaContext,
    BioFormatsJavaUnavailableError,
)

from openhcs.core.dataset_sources.plane_stores import (
    PlaneStoreAmbiguityError,
    PlaneStoreUnavailableError,
    SourcePlaneStoreAdapter,
    candidate_source_paths,
)
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.source.source_path_identity import absolute_source_path
from openhcs.core.source.source_plane_dataset import (
    SourceDatasetConflictError,
    SourcePlaneDataset,
)
from openhcs.microscopes.bioformats_java_extractors import (
    _images_from_java,
    _plates_from_java,
)
from openhcs.microscopes.bioformats_metadata import BioFormatsStoreMetadata
from openhcs.microscopes.bioformats_metadata_records import (
    BioFormatsContainerClaim,
    BioFormatsContainerOpenError,
    BioFormatsNoScalarSourceError,
    BioFormatsPackedRgbSeriesExclusion,
)


class BioFormatsJavaAdapter(SourcePlaneStoreAdapter):
    """Java Bio-Formats decoder for positively identified rich containers."""

    registry_key = "java"

    def discover_stores(self, root: Path) -> tuple[SourcePlaneDataset, ...]:
        datasets: list[SourcePlaneDataset] = []
        exclusions: list[BioFormatsPackedRgbSeriesExclusion] = []
        claimed_paths: set[Path] = set()
        container_claims: list[BioFormatsContainerClaim] = []
        for source_path in candidate_source_paths(root):
            if absolute_source_path(source_path) in claimed_paths:
                continue
            if not self._declares_path(source_path):
                continue
            if not self.source_bindings.discovery_path_matches(
                root, source_path
            ) and BioFormatsJavaContext.instance().is_single_file(source_path):
                continue
            try:
                dataset = self._discover_container(root, source_path)
            except BioFormatsNoScalarSourceError as exc:
                exclusions.extend(exc.exclusions)
                claimed_paths.update(
                    path
                    for exclusion in exc.exclusions
                    for path in exclusion.source_files
                )
                continue
            except BioFormatsContainerOpenError:
                if any(
                    claim.proves_redundant_failed_entrypoint(source_path)
                    for claim in container_claims
                ):
                    continue
                raise
            datasets.append(dataset)
            container_claim = BioFormatsContainerClaim.from_dataset(
                source_path,
                dataset,
            )
            container_claims.append(container_claim)
            claimed_paths.update(container_claim.container_paths)
        if exclusions:
            if not datasets:
                raise BioFormatsNoScalarSourceError(tuple(exclusions))
            datasets[0] = replace(
                datasets[0],
                diagnostics=(*datasets[0].diagnostics, *exclusions),
            )
        return tuple(datasets)

    @staticmethod
    def _declares_path(path: Path) -> bool:
        """Whether Java claims ``path``; a plain image file never asks Java."""

        if ImageFileFormat.is_image_path(path):
            image_format = ImageFileFormat.require_path(path)
            if not image_format.requires_plane_store_decoder(path):
                return False
        try:
            return BioFormatsJavaContext.instance().declares_path(path)
        except BioFormatsJavaUnavailableError as exc:
            raise PlaneStoreUnavailableError(str(exc)) from exc

    def _discover_container(
        self,
        root: Path,
        source_path: Path,
    ) -> SourcePlaneDataset:
        try:
            opened = BioFormatsJavaContext.instance().open_reader(source_path)
        except BioFormatsJavaUnavailableError as exc:
            raise PlaneStoreUnavailableError(str(exc)) from exc
        except Exception as exc:
            raise BioFormatsContainerOpenError(
                f"Bio-Formats could not open {source_path}: {exc}"
            ) from exc
        try:
            images, excluded_series = _images_from_java(
                source_path,
                opened.reader,
                opened.metadata,
            )
            metadata = BioFormatsStoreMetadata(
                root=root,
                images=images,
                plates=_plates_from_java(opened.metadata),
                excluded_series=excluded_series,
            )
            return metadata.source_dataset()
        except SourceDatasetConflictError as exc:
            raise PlaneStoreAmbiguityError(
                f"Bio-Formats container {source_path} declares conflicting source "
                f"identity: {exc} Repair the embedded metadata rather than assigning "
                "filename-derived coordinates."
            ) from exc
        except (TypeError, ValueError) as exc:
            raise PlaneStoreUnavailableError(str(exc)) from exc
        finally:
            opened.close()

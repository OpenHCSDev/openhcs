"""Java BioFormats metadata reader adapter."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from typing import Any

from polystore.bioformats_java import (
    BioFormatsJavaContext,
    BioFormatsJavaUnavailableError,
    java_float,
    java_int,
    java_str,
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
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.microscopes.bioformats_metadata import BioFormatsStoreMetadata
from openhcs.microscopes.bioformats_metadata_records import (
    BioFormatsContainerClaim,
    BioFormatsContainerOpenError,
    BioFormatsImage,
    BioFormatsNoScalarSourceError,
    BioFormatsPackedRgbSeriesExclusion,
    BioFormatsPixels,
    BioFormatsPlane,
    BioFormatsPlate,
    BioFormatsWell,
    BioFormatsWellSample,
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


def _images_from_java(
    source_path: Path,
    reader: Any,
    metadata: Any,
) -> tuple[
    tuple[BioFormatsImage, ...],
    tuple[BioFormatsPackedRgbSeriesExclusion, ...],
]:
    images = []
    excluded_series = []
    for image_index in range(int(metadata.getImageCount())):
        if image_index >= int(reader.getSeriesCount()):
            raise PlaneStoreUnavailableError(
                "OME Image count exceeds Bio-Formats reader series count."
            )
        reader.setSeries(image_index)
        source_files = _series_used_files(reader, source_path)
        image_id = _required_str(metadata.getImageID(image_index), "Image.ID")
        image_name = java_str(metadata.getImageName(image_index))
        rgb_channel_count = int(reader.getRGBChannelCount())
        if rgb_channel_count != 1:
            excluded_series.append(
                BioFormatsPackedRgbSeriesExclusion(
                    source_files=source_files,
                    image_id=image_id,
                    image_name=image_name,
                    series_index=image_index,
                    rgb_channel_count=rgb_channel_count,
                )
            )
            continue
        size_c = _axis_size(metadata.getPixelsSizeC(image_index), reader.getSizeC())
        size_z = _axis_size(metadata.getPixelsSizeZ(image_index), reader.getSizeZ())
        size_t = _axis_size(metadata.getPixelsSizeT(image_index), reader.getSizeT())
        images.append(
            BioFormatsImage(
                image_id=image_id,
                image_name=image_name,
                source_path=source_files[0],
                source_files=source_files,
                series_index=image_index,
                pixels=BioFormatsPixels(
                    size_c=size_c,
                    size_z=size_z,
                    size_t=size_t,
                    planes=_java_planes(
                        metadata=metadata,
                        reader=reader,
                        image_index=image_index,
                        size_c=size_c,
                        size_z=size_z,
                        size_t=size_t,
                    ),
                ),
                channel_names=tuple(
                    java_str(metadata.getChannelName(image_index, channel_index))
                    for channel_index in range(size_c)
                ),
                source_voxel_spacing=_source_voxel_spacing_from_java(
                    metadata, image_index
                ),
            )
        )
    return tuple(images), tuple(excluded_series)


def _plates_from_java(metadata: Any) -> tuple[BioFormatsPlate, ...]:
    plates = []
    for plate_index in range(int(metadata.getPlateCount())):
        wells = []
        for well_index in range(int(metadata.getWellCount(plate_index))):
            samples = tuple(
                BioFormatsWellSample(
                    sample_id=_required_str(
                        metadata.getWellSampleID(
                            plate_index,
                            well_index,
                            sample_index,
                        ),
                        "WellSample.ID",
                    ),
                    image_id=_required_str(
                        metadata.getWellSampleImageRef(
                            plate_index,
                            well_index,
                            sample_index,
                        ),
                        "WellSample.ImageRef",
                    ),
                    index=_required_int(
                        metadata.getWellSampleIndex(
                            plate_index,
                            well_index,
                            sample_index,
                        ),
                        "WellSample.Index",
                    ),
                )
                for sample_index in range(
                    int(metadata.getWellSampleCount(plate_index, well_index))
                )
            )
            wells.append(
                BioFormatsWell(
                    well_id=_required_str(
                        metadata.getWellID(plate_index, well_index),
                        "Well.ID",
                    ),
                    row=_required_int(
                        metadata.getWellRow(plate_index, well_index),
                        "Well.Row",
                    ),
                    column=_required_int(
                        metadata.getWellColumn(plate_index, well_index),
                        "Well.Column",
                    ),
                    samples=samples,
                )
            )
        plates.append(
            BioFormatsPlate(
                plate_id=_required_str(metadata.getPlateID(plate_index), "Plate.ID"),
                name=java_str(metadata.getPlateName(plate_index)),
                wells=tuple(wells),
            )
        )
    return tuple(plates)


def _java_planes(
    *,
    metadata: Any,
    reader: Any,
    image_index: int,
    size_c: int,
    size_z: int,
    size_t: int,
) -> tuple[BioFormatsPlane, ...]:
    expected_count = size_c * size_z * size_t
    plane_count = int(metadata.getPlaneCount(image_index))
    if plane_count:
        if plane_count != expected_count:
            raise PlaneStoreUnavailableError(
                "OME Plane records do not cover the declared C/Z/T extent."
            )
        return tuple(
            BioFormatsPlane(
                c=_required_int(
                    metadata.getPlaneTheC(image_index, plane_index),
                    "Plane.TheC",
                )
                + 1,
                z=_required_int(
                    metadata.getPlaneTheZ(image_index, plane_index),
                    "Plane.TheZ",
                )
                + 1,
                t=_required_int(
                    metadata.getPlaneTheT(image_index, plane_index),
                    "Plane.TheT",
                )
                + 1,
                index=plane_index,
            )
            for plane_index in range(plane_count)
        )
    return tuple(
        BioFormatsPlane(
            c=channel + 1,
            z=z_index + 1,
            t=timepoint + 1,
            index=int(reader.getIndex(z_index, channel, timepoint)),
        )
        for timepoint in range(size_t)
        for z_index in range(size_z)
        for channel in range(size_c)
    )


def _series_used_files(reader: Any, source_path: Path) -> tuple[Path, ...]:
    try:
        files = reader.getSeriesUsedFiles(False)
    except Exception as exc:
        raise PlaneStoreUnavailableError(
            f"Bio-Formats did not declare used files for {source_path}."
        ) from exc
    paths = tuple(
        _absolute_path(source_path.parent, str(value))
        for value in (() if files is None else files)
        if str(value)
    )
    if not paths:
        raise PlaneStoreUnavailableError(
            f"Bio-Formats declared no used files for {source_path}."
        )
    return paths


def _absolute_path(root: Path, value: str) -> Path:
    path = Path(value)
    return path if path.is_absolute() else root / path


def _axis_size(metadata_value: Any, reader_value: Any) -> int:
    value = java_int(metadata_value)
    size = int(reader_value if value is None else value)
    if size <= 0:
        raise PlaneStoreUnavailableError("OME axis size must be positive.")
    return size


def _required_int(value: Any, field_name: str) -> int:
    converted = java_int(value)
    if converted is None:
        raise PlaneStoreUnavailableError(f"OME metadata missing {field_name}.")
    return converted


def _source_voxel_spacing_from_java(
    metadata: Any, image_index: int
) -> SourceVoxelSpacing:
    """Decode OME quantities once, preserving absent calibration and Y/X/Z units."""
    x = metadata.getPixelsPhysicalSizeX(image_index)
    y = metadata.getPixelsPhysicalSizeY(image_index)
    z = metadata.getPixelsPhysicalSizeZ(image_index)
    if x is None and y is None and z is None:
        return SourceVoxelSpacing()
    if x is None or y is None:
        raise PlaneStoreUnavailableError(
            "OME physical calibration requires both PhysicalSizeX and PhysicalSizeY."
        )
    target_unit = (
        BioFormatsJavaContext.instance().scyjava.jimport("ome.units.UNITS").MICROMETER
    )
    values = tuple(
        java_float(length.value(target_unit))
        for length in ((y, x) if z is None else (z, y, x))
    )
    if any(value is None for value in values):
        raise PlaneStoreUnavailableError(
            "OME physical sizes must be convertible to micrometers."
        )
    return SourceVoxelSpacing(values)


def _required_str(value: Any, field_name: str) -> str:
    converted = java_str(value)
    if converted is None or not converted.strip():
        raise PlaneStoreUnavailableError(f"OME metadata missing {field_name}.")
    return converted

from __future__ import annotations



class BioFormatsJavaQuantity:
    def value(self, unit: object, /) -> object:
        raise NotImplementedError


class BioFormatsJavaHandle:
    def getImageCount(self) -> int:
        raise NotImplementedError
    def getSeriesCount(self) -> int:
        raise NotImplementedError
    def setSeries(self, series: int, /) -> None:
        raise NotImplementedError
    def getImageID(self, image_idx: int, /) -> str | None:
        raise NotImplementedError
    def getImageName(self, image_idx: int, /) -> str | None:
        raise NotImplementedError
    def getRGBChannelCount(self, *args: int) -> int:
        raise NotImplementedError
    def getPixelsSizeC(self, image_idx: int, /) -> int | str:
        raise NotImplementedError
    def getSizeC(self) -> int:
        raise NotImplementedError
    def getPixelsSizeZ(self, image_idx: int, /) -> int | str:
        raise NotImplementedError
    def getSizeZ(self) -> int:
        raise NotImplementedError
    def getPixelsSizeT(self, image_idx: int, /) -> int | str:
        raise NotImplementedError
    def getSizeT(self) -> int:
        raise NotImplementedError
    def getChannelName(self, image_idx: int, ch_idx: int, /) -> str | None:
        raise NotImplementedError
    def getPlateCount(self) -> int:
        raise NotImplementedError
    def getWellCount(self, plate_idx: int, /) -> int:
        raise NotImplementedError
    def getWellSampleID(self, plate_idx: int, well_idx: int, sample_idx: int, /) -> str | None:
        raise NotImplementedError
    def getWellSampleImageRef(self, plate_idx: int, well_idx: int, sample_idx: int, /) -> str | None:
        raise NotImplementedError
    def getWellSampleIndex(self, plate_idx: int, well_idx: int, sample_idx: int, /) -> int | str | None:
        raise NotImplementedError
    def getWellSampleCount(self, plate_idx: int, well_idx: int, /) -> int:
        raise NotImplementedError
    def getWellID(self, plate_idx: int, well_idx: int, /) -> str | None:
        raise NotImplementedError
    def getWellRow(self, plate_idx: int, well_idx: int, /) -> int | str | None:
        raise NotImplementedError
    def getWellColumn(self, plate_idx: int, well_idx: int, /) -> int | str | None:
        raise NotImplementedError
    def getPlateID(self, plate_idx: int, /) -> str | None:
        raise NotImplementedError
    def getPlateName(self, plate_idx: int, /) -> str | None:
        raise NotImplementedError
    def getPlaneCount(self, image_idx: int, /) -> int:
        raise NotImplementedError
    def getPlaneTheC(self, image_idx: int, plane_idx: int, /) -> int | str | None:
        raise NotImplementedError
    def getPlaneTheZ(self, image_idx: int, plane_idx: int, /) -> int | str | None:
        raise NotImplementedError
    def getPlaneTheT(self, image_idx: int, plane_idx: int, /) -> int | str | None:
        raise NotImplementedError
    def getIndex(self, z: int, c: int, t: int, /) -> int:
        raise NotImplementedError
    def getSeriesUsedFiles(self, no_pixels: bool = ..., /) -> tuple[str, ...] | list[str] | None:
        raise NotImplementedError
    def getPixelsPhysicalSizeX(self, image_idx: int, /) -> BioFormatsJavaQuantity | None:
        raise NotImplementedError
    def getPixelsPhysicalSizeY(self, image_idx: int, /) -> BioFormatsJavaQuantity | None:
        raise NotImplementedError
    def getPixelsPhysicalSizeZ(self, image_idx: int, /) -> BioFormatsJavaQuantity | None:
        raise NotImplementedError
    def value(self, *args: object) -> float | int | None:
        raise NotImplementedError

from pathlib import Path
from arraypipe.source.source_binding_workspace import PlaneStoreUnavailableError
from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacing
from polystore.bioformats_java import (
    BioFormatsJavaContext,
    java_float,
    java_int,
    java_str,
)

from openhcs.microscopes.bioformats_metadata_records import (
    BioFormatsImage,
    BioFormatsPackedRgbSeriesExclusion,
    BioFormatsPixels,
    BioFormatsPlane,
    BioFormatsPlate,
    BioFormatsWell,
    BioFormatsWellSample,
)


def _images_from_java(
    source_path: Path,
    reader: BioFormatsJavaHandle,
    metadata: BioFormatsJavaHandle,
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


def _plates_from_java(metadata: BioFormatsJavaHandle) -> tuple[BioFormatsPlate, ...]:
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
    metadata: BioFormatsJavaHandle,
    reader: BioFormatsJavaHandle,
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


def _series_used_files(reader: BioFormatsJavaHandle, source_path: Path) -> tuple[Path, ...]:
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


def _axis_size(metadata_value: int | str | None, reader_value: int) -> int:
    value = java_int(metadata_value)
    size = int(reader_value if value is None else value)
    if size <= 0:
        raise PlaneStoreUnavailableError("OME axis size must be positive.")
    return size


def _required_int(value: int | str | None, field_name: str) -> int:
    converted = java_int(value)
    if converted is None:
        raise PlaneStoreUnavailableError(f"OME metadata missing {field_name}.")
    return converted


def _source_voxel_spacing_from_java(
    metadata: BioFormatsJavaHandle, image_index: int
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
    resolved: list[float] = []
    for length in ((y, x) if z is None else (z, y, x)):
        micrometers = java_float(length.value(target_unit))
        if micrometers is None:
            raise PlaneStoreUnavailableError(
                "OME physical sizes must be convertible to micrometers."
            )
        resolved.append(micrometers)
    return SourceVoxelSpacing(tuple(resolved))


def _required_str(value: object, field_name: str) -> str:
    converted = java_str(value)
    if converted is None or not converted.strip():
        raise PlaneStoreUnavailableError(f"OME metadata missing {field_name}.")
    return converted

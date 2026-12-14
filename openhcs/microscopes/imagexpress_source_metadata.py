"""ImageXpress TIFF acquisition semantics, without filename-axis replacement."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Final
from xml.etree import ElementTree

from arraypipe.dataset_sources.plane_stores import SourceMetadataEnricher
from arraypipe.source.source_metadata import (
    DeclaredSourceMetadata,
    SourceMetadataMapping,
)
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing
from polystore.source_tile_geometry import SourceTileGeometry
from polystore.tiff_header import TiffImageHeader

_MICROMETER_UNITS: Final[tuple[str, ...]] = ("um", "µm", "μm")


@dataclass(frozen=True)
class ImageXpressTiffPlaneInfo:
    """Typed MetaMorph ``<MetaData><PlaneInfo>`` properties parsed from an ImageXpress TIFF."""

    path: Path
    header: TiffImageHeader
    spatial_calibration_x: str | None = None
    spatial_calibration_y: str | None = None
    spatial_calibration_units: str | None = None
    spatial_calibration_state: str | None = None
    offset_from_well_center_um_x: str | None = None
    offset_from_well_center_um_y: str | None = None
    site_x: str | None = None
    site_y: str | None = None

    @classmethod
    def read(cls, path: Path) -> ImageXpressTiffPlaneInfo | None:
        header = TiffImageHeader.read(path)
        if header is None or not header.description:
            return None
        description = header.description.lstrip()
        if not description.startswith("<MetaData"):
            return None
        root = ElementTree.fromstring(description)
        plane = root.find("PlaneInfo")
        if plane is None:
            return None
        props: dict[str, str] = {}
        for prop in plane:
            if prop.tag not in ("prop", "custom-prop"):
                continue
            key, value = prop.attrib["id"], prop.attrib["value"]
            if key in props and props[key] != value:
                raise ValueError(
                    f"Conflicting embedded TIFF property {key!r} in {path}."
                )
            props[key] = value
        return cls(
            path=path,
            header=header,
            spatial_calibration_x=props.get("spatial-calibration-x"),
            spatial_calibration_y=props.get("spatial-calibration-y"),
            spatial_calibration_units=props.get("spatial-calibration-units"),
            spatial_calibration_state=props.get("spatial-calibration-state"),
            offset_from_well_center_um_x=props.get("OffsetFromWellCenterUmX"),
            offset_from_well_center_um_y=props.get("OffsetFromWellCenterUmY"),
            site_x=props.get("SiteX"),
            site_y=props.get("SiteY"),
        )

    def has_spatial_calibration(self) -> bool:
        return any(
            value is not None
            for value in (
                self.spatial_calibration_x,
                self.spatial_calibration_y,
                self.spatial_calibration_units,
                self.spatial_calibration_state,
            )
        )

    def has_stage_geometry(self) -> bool:
        return any(
            value is not None
            for value in (
                self.offset_from_well_center_um_x,
                self.offset_from_well_center_um_y,
                self.site_x,
                self.site_y,
            )
        )

    def voxel_spacing(self) -> SourceVoxelSpacing | None:
        if not self.has_spatial_calibration():
            return None
        missing = tuple(
            name
            for name, value in (
                ("spatial-calibration-x", self.spatial_calibration_x),
                ("spatial-calibration-y", self.spatial_calibration_y),
                ("spatial-calibration-units", self.spatial_calibration_units),
                ("spatial-calibration-state", self.spatial_calibration_state),
            )
            if value is None
        )
        if missing:
            raise ValueError(
                f"Incomplete ImageXpress spatial calibration in {self.path}: {missing!r}."
            )
        assert self.spatial_calibration_state is not None
        assert self.spatial_calibration_units is not None
        assert self.spatial_calibration_y is not None
        assert self.spatial_calibration_x is not None
        if self.spatial_calibration_state != "on":
            raise ValueError(
                f"ImageXpress spatial calibration requires enabled calibration in {self.path}."
            )
        if self.spatial_calibration_units not in _MICROMETER_UNITS:
            raise ValueError(
                f"ImageXpress spatial calibration requires micrometer units in {self.path}."
            )
        return SourceVoxelSpacing(
            (
                float(self.spatial_calibration_y),
                float(self.spatial_calibration_x),
            )
        )

    def declared_tile_geometry_mapping(self) -> dict[str, str]:
        pairs = (
            ("OffsetFromWellCenterUmX", self.offset_from_well_center_um_x),
            ("OffsetFromWellCenterUmY", self.offset_from_well_center_um_y),
            ("SiteX", self.site_x),
            ("SiteY", self.site_y),
            ("spatial-calibration-x", self.spatial_calibration_x),
            ("spatial-calibration-y", self.spatial_calibration_y),
            ("spatial-calibration-units", self.spatial_calibration_units),
            ("spatial-calibration-state", self.spatial_calibration_state),
        )
        missing = [name for name, value in pairs if value is None]
        if missing:
            raise ValueError(
                f"Incomplete ImageXpress tile geometry in {self.path}: {missing!r}."
            )
        return {name: value for name, value in pairs if value is not None}


class ImageXpressTiffMetadataEnricher(SourceMetadataEnricher):
    """Interpret exact MetaMorph PlaneInfo properties on ordinary raw TIFFs.

    OffsetFromWellCenterUmX/Y are acquisition-relative stage positions. ImageXpress
    SiteX/Y increase along array X/Y; coordinates are converted independently by
    the declared micrometer-per-pixel X/Y calibration. These offsets establish
    exact acquisition placement, not correlation-derived registration.
    """

    registry_key = "imagexpress_tiff_source_metadata"

    def metadata_for_path(self, path: Path) -> SourceMetadataMapping:
        plane_info = ImageXpressTiffPlaneInfo.read(path)
        if plane_info is None or not plane_info.has_stage_geometry():
            return {}
        declared_mapping = plane_info.declared_tile_geometry_mapping()
        spacing = plane_info.voxel_spacing()
        if spacing is None:
            raise ValueError(
                f"Incomplete ImageXpress tile geometry in {path}: missing spatial calibration."
            )
        assert plane_info.site_x is not None
        assert plane_info.site_y is not None
        assert plane_info.offset_from_well_center_um_x is not None
        assert plane_info.offset_from_well_center_um_y is not None
        x_site, y_site = float(plane_info.site_x), float(plane_info.site_y)
        if (
            not x_site.is_integer()
            or not y_site.is_integer()
            or min(x_site, y_site) < 1
        ):
            raise ValueError(
                f"ImageXpress SiteX/Y must be positive integer coordinates in {path}."
            )
        header = plane_info.header
        if len(header.shape) != 2 or header.page_count != 1:
            raise ValueError(
                f"ImageXpress tile geometry requires a single 2D TIFF page in {path}."
            )
        geometry = SourceTileGeometry(
            x_pixels=float(plane_info.offset_from_well_center_um_x)
            / spacing.values_zyx[-1],
            y_pixels=float(plane_info.offset_from_well_center_um_y)
            / spacing.values_zyx[-2],
            row=int(y_site) - 1,
            column=int(x_site) - 1,
            width_pixels=int(header.shape[1]),
            height_pixels=int(header.shape[0]),
        )
        metadata = {SourceTileGeometry.metadata_field: geometry.as_metadata_value()}
        spacing.merge_into(metadata, path=str(path))
        DeclaredSourceMetadata.from_mapping(declared_mapping).merge_into(
            metadata,
            path=str(path),
        )
        return metadata

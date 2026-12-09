from __future__ import annotations

from typing import Set

from polystore.constants import Backend

# I/O-related constants
_TIFF_IMAGE_EXTENSIONS: Set[str] = {".tif", ".tiff"}


_RASTER_IMAGE_EXTENSIONS: Set[str] = {
    ".bmp",
    ".gif",
    ".jpeg",
    ".jpg",
    ".png",
}


DEFAULT_IMAGE_EXTENSIONS: Set[str] = set(_TIFF_IMAGE_EXTENSIONS)


LOADABLE_IMAGE_EXTENSIONS: Set[str] = _TIFF_IMAGE_EXTENSIONS | _RASTER_IMAGE_EXTENSIONS


DEFAULT_BACKEND = Backend.MEMORY


REQUIRES_DISK_READ = "requires_disk_read"


REQUIRES_DISK_WRITE = "requires_disk_write"


FORCE_DISK_WRITE = "force_disk_write"


READ_BACKEND = "read_backend"


WRITE_BACKEND = "write_backend"

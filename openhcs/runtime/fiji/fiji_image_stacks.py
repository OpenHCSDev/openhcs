from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import ClassVar

import numpy as np
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES

from openhcs.domains.microscopy.geometry import SpatialExtentYXFields
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiCoordinateKey,
    FijiHyperstackCoordinates,
)
from openhcs.runtime.fiji.fiji_wire_payloads import FijiImagePayload


@dataclass(frozen=True)
class FijiImageItemCollection:
    """Typed collection of Fiji image item payloads."""

    items: tuple[FijiImagePayload, ...]

    @classmethod
    def from_images(
        cls,
        images: Sequence[FijiImagePayload],
    ) -> FijiImageItemCollection:
        return cls(tuple(images))

    def coordinate_payload_lookup(
        self,
        coordinates: FijiHyperstackCoordinates,
    ) -> dict[FijiCoordinateKey, FijiImagePayload]:
        return {coordinates.key(item.metadata): item for item in self.items}

    def coordinate_data_lookup(
        self,
        coordinates: FijiHyperstackCoordinates,
    ) -> dict[FijiCoordinateKey, np.ndarray]:
        return {coordinates.key(item.metadata): item.data for item in self.items}


@dataclass(frozen=True)
class FijiImagePlaneLookup:
    """Image planes keyed by their shared OpenHCS C/Z/T coordinate tuple."""

    planes: dict[FijiCoordinateKey, np.ndarray]

    @classmethod
    def from_images(
        cls,
        images: Sequence[FijiImagePayload],
        coordinates: FijiHyperstackCoordinates,
    ) -> FijiImagePlaneLookup:
        return cls(
            FijiImageItemCollection.from_images(images).coordinate_data_lookup(
                coordinates
            )
        )

    def contains(self, key: FijiCoordinateKey) -> bool:
        return key in self.planes

    def data_for(self, key: FijiCoordinateKey) -> np.ndarray:
        return self.planes[key]


class FijiPlaneGeometry:
    """2D plane extraction and spatial padding for Fiji stacks."""

    @staticmethod
    def extract_2d_plane(np_data: np.ndarray) -> np.ndarray:
        if np_data.ndim == 3:
            return np_data[np_data.shape[0] // 2]
        return np_data

    @staticmethod
    def pad_to_shape(
        np_data: np.ndarray,
        target_height: int,
        target_width: int,
    ) -> np.ndarray:
        current_height, current_width = np_data.shape[-2:]
        if current_height == target_height and current_width == target_width:
            return np_data

        if current_height > target_height or current_width > target_width:
            raise ValueError(
                f"Cannot pad plane {(current_height, current_width)} "
                f"to smaller target {(target_height, target_width)}"
            )

        padded = np.zeros((target_height, target_width), dtype=np_data.dtype)
        padded[:current_height, :current_width] = np_data
        return padded

    @classmethod
    def target_spatial_shape(
        cls,
        images: Sequence[FijiImagePayload],
    ) -> tuple[int, int]:
        max_height = 0
        max_width = 0
        for image in FijiImageItemCollection.from_images(images).items:
            plane = cls.extract_2d_plane(image.data)
            height, width = plane.shape[-2:]
            max_height = max(max_height, height)
            max_width = max(max_width, width)
        return max_height, max_width


@dataclass(frozen=True)
class FijiStackSliceLabelBuilder:
    """Build ImageJ slice labels from Fiji hyperstack coordinates."""

    coordinates: FijiHyperstackCoordinates

    def label_for(self, key: FijiCoordinateKey) -> str:
        label_parts = [
            f"{axis.name.upper()}{'_'.join(str(value) for value in axis_key)}"
            for axis_key, axis in zip(key, self.coordinates.axes(), strict=True)
            if axis.components
        ]
        if label_parts:
            return "_".join(label_parts)
        return "slice"


@dataclass(frozen=True)
class FijiImageStackBuilder(SpatialExtentYXFields):
    """Create an ImageJ ImageStack from typed Fiji image planes."""

    PLANES_PER_WORK_UNIT: ClassVar[int] = 32

    image_lookup: FijiImagePlaneLookup
    coordinates: FijiHyperstackCoordinates

    @classmethod
    def from_images(
        cls,
        images,
        *,
        coordinates: FijiHyperstackCoordinates,
        width: int,
        height: int,
    ) -> FijiImageStackBuilder:
        """Build a stack builder directly from raw image items and hyperstack coordinates."""
        return cls(
            image_lookup=FijiImagePlaneLookup.from_images(images, coordinates),
            coordinates=coordinates,
            width=width,
            height=height,
        )

    def build(
        self,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        import scyjava as sj

        ImageStack = sj.jimport("ij.ImageStack")
        stack = ImageStack(self.width, self.height)
        label_builder = FijiStackSliceLabelBuilder(self.coordinates)
        pending_plane_count = 0

        for t_key in self.coordinates.t.values:
            for z_key in self.coordinates.z.values:
                for c_key in self.coordinates.c.values:
                    key = (c_key, z_key, t_key)
                    if self.image_lookup.contains(key):
                        processor = self._processor_for_key(key)
                        stack.addSlice(label_builder.label_for(key), processor)
                    else:
                        stack.addSlice("BLANK", self._blank_processor(sj))
                    pending_plane_count += 1
                    if pending_plane_count == self.PLANES_PER_WORK_UNIT:
                        if work_unit_completed is not None:
                            work_unit_completed()
                        pending_plane_count = 0
        if pending_plane_count and work_unit_completed is not None:
            work_unit_completed()
        return stack

    def _processor_for_key(self, key: FijiCoordinateKey):
        plane = FijiPlaneGeometry.extract_2d_plane(self.image_lookup.data_for(key))
        plane = FijiPlaneGeometry.pad_to_shape(plane, self.height, self.width)
        return self.processor_for_padded_plane(plane)

    def processor_for_padded_plane(self, plane: np.ndarray):
        """Convert one exact-size NumPy plane through ImageJ's pixel owner."""
        if plane.shape != (self.height, self.width):
            raise ValueError(
                f"Fiji padded plane has shape {plane.shape!r}, expected "
                f"{(self.height, self.width)!r}."
            )
        import jpype
        import scyjava as sj

        flattened = np.ascontiguousarray(plane).flatten()
        return self._processor_for_flattened_plane(flattened, jpype, sj)

    def _processor_for_flattened_plane(self, flattened: np.ndarray, jpype, sj):
        ByteProcessor = sj.jimport("ij.process.ByteProcessor")
        ShortProcessor = sj.jimport("ij.process.ShortProcessor")
        FloatProcessor = sj.jimport("ij.process.FloatProcessor")

        if flattened.dtype == np.uint8:
            java_array = jpype.JArray(jpype.JByte)(flattened.astype(np.int8))
            return ByteProcessor(self.width, self.height, java_array, None)
        if flattened.dtype in (np.uint16, np.int16):
            java_array = jpype.JArray(jpype.JShort)(flattened.astype(np.int16))
            return ShortProcessor(self.width, self.height, java_array, None)
        if flattened.dtype in NUMBA_FLOAT_DTYPES:
            java_array = jpype.JArray(jpype.JFloat)(flattened.astype(np.float32))
            return FloatProcessor(self.width, self.height, java_array)

        java_array = jpype.JArray(jpype.JShort)(flattened.astype(np.int16))
        return ShortProcessor(self.width, self.height, java_array, None)

    def _blank_processor(self, sj):
        ShortProcessor = sj.jimport("ij.process.ShortProcessor")
        return ShortProcessor(self.width, self.height)


@dataclass(frozen=True)
class FijiImageIntensityRange:
    """Global display range across typed Fiji image payloads."""

    minimum: float
    maximum: float

    @classmethod
    def from_images(
        cls,
        images: Sequence[FijiImagePayload],
    ) -> FijiImageIntensityRange:
        minimum = float("inf")
        maximum = float("-inf")
        for image in FijiImageItemCollection.from_images(images).items:
            plane = FijiPlaneGeometry.extract_2d_plane(image.data)
            minimum = min(minimum, float(np.min(plane)))
            maximum = max(maximum, float(np.max(plane)))
        return cls(minimum=minimum, maximum=maximum)

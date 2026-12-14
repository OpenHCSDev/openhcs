"""Alignment backends for CellProfiler-compatible processing."""

from __future__ import annotations
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Annotated, ClassVar
import numpy as np
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.axes.axis_declarations import ColourAxis, TileAxis
from arraypipe.callable.processing_contracts import Pure3DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.pipeline.function_contracts import required_axis_roles
from metaclass_registry import AutoRegisterMeta
from python_introspect import public_names_from_objects
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    FieldDerivedMeasurementFeatureModule,
    MeasurementFeatureRecord,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.processing.backends.cellprofiler.image_processing.alignment_backends import (
    AlignmentBackendStrategy,
    AlignOutputRequest,
    cross_correlation_offset,
)
from openhcs.processing.backends.cellprofiler.image_processing.alignment_contracts import (
    AlignModuleContractMixin,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)


class _AlignShiftFieldRole(str, Enum):
    """Routing roles carried by the Align producer row schema."""

    IMAGE_OUTPUT_INDEX = "image_output_index"


class AlignOutputMeasurementRecordRowsMixin(FieldDerivedMeasurementFeatureModule):
    """Declares Align measurement rows on the module MRO."""

    measurement_feature_family = "Align"
    measurement_feature_token_aliases = (("shift", "shift"),)

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Shift features emitted from producer-annotated Align result fields."""

        X_SHIFT = "Xshift"
        Y_SHIFT = "Yshift"

    @dataclass(frozen=True)
    class MeasurementRecord(MeasurementFeatureRecord):
        """Raw Align measurements before CP row projection."""

        slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
        source_image_name: Annotated[str, MeasurementRowAxisField.SOURCE_IMAGE_NAME]
        x_shift: int
        y_shift: int

    @dataclass(frozen=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project absorbed Align results into CP image measurement rows."""

        image_output_names: tuple[str, ...]

        @classmethod
        def for_request(cls, module_type, request):
            image_output_names = (
                request.callable_contract.artifact_outputs.for_artifact_type(
                    ImageArtifactType
                ).names()
            )
            return cls(
                request.output_value,
                module_type=module_type,
                image_output_names=image_output_names,
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            records: list[dict[str, object]] = []
            row_schema = self.producer_row_schema(AlignShiftMeasurement)
            slice_field = row_schema.field_annotated_by(
                MeasurementRowAxisField.SLICE_INDEX,
            )
            output_index_field = row_schema.field_annotated_by(
                _AlignShiftFieldRole.IMAGE_OUTPUT_INDEX,
            )
            shift_fields = row_schema.fields_annotated_with(
                RuntimeMeasurementFeature,
            )
            if not shift_fields:
                raise TypeError(
                    "AlignShiftMeasurement must annotate at least one shift feature."
                )
            for result in self.results.iter_row_mappings():
                output_index = int(result[output_index_field.name])
                if output_index < 0 or output_index >= len(self.image_output_names):
                    raise ValueError(
                        f"Align measurement output_index {output_index} does not match "
                        f"declared image outputs {self.image_output_names!r}."
                    )
                source_image_name = self.image_output_names[output_index]
                records.append(
                    {
                        slice_field.name: int(result[slice_field.name]),
                        MeasurementRowAxisField.SOURCE_IMAGE_NAME.value: source_image_name,
                        **{
                            self.module_type.measurement_feature_name(
                                feature.feature_name,
                                source_image_name,
                            ): int(result[field_spec.name])
                            for field_spec, feature in shift_fields
                        },
                    }
                )
            fields = (
                slice_field,
                FieldSpec(MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, str),
                *(
                    FieldSpec(
                        self.module_type.measurement_feature_name(
                            feature.feature_name,
                            output_name,
                        ),
                        field_spec.dtype,
                        required=False,
                    )
                    for output_name in self.image_output_names
                    for field_spec, feature in shift_fields
                ),
            )
            return MeasurementSparseColumnarRows.from_rows(
                records,
                fields=fields,
            )


class AlignModule(
    AlignOutputMeasurementRecordRowsMixin,
    AlignModuleContractMixin,
):
    module_name = "Align"
    function_name = "align"
    group_by_role = TileAxis


AlignAdditionalModes = tuple[AlignModule.AdditionalMode, ...]
AlignImageGeometry = tuple[tuple[int, int], tuple[int, int]]
AlignGeometryPair = tuple[AlignImageGeometry, AlignImageGeometry]


@dataclass(frozen=True)
class AlignShiftMeasurement:
    """Per-output translation reported by CellProfiler Align."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    output_index: Annotated[int, _AlignShiftFieldRole.IMAGE_OUTPUT_INDEX]
    x_shift: Annotated[int, AlignModule.MeasurementFeature.X_SHIFT]
    y_shift: Annotated[int, AlignModule.MeasurementFeature.Y_SHIFT]

    @classmethod
    def from_offset(
        cls,
        *,
        output_index: int,
        offset: tuple[int, int],
        slice_index: int = 0,
    ) -> AlignShiftMeasurement:
        return cls(
            slice_index=slice_index,
            output_index=output_index,
            x_shift=int(-offset[1]),
            y_shift=int(-offset[0]),
        )


@dataclass(frozen=True, kw_only=True)
class AlignMethodBackendFields:
    """Shared alignment method and backend-provider selection."""

    method: AlignModule.Method
    alignment_backend_provider: BackendProviderInput


@dataclass(frozen=True, kw_only=True)
class TranslationOffsetRequest(AlignMethodBackendFields):
    """Inputs for Align translation-offset computation."""

    reference_image: np.ndarray
    moving_image: np.ndarray
    first_mask: np.ndarray | None
    second_mask: np.ndarray | None

    def offset(self) -> tuple[int, int]:
        """Return integer row/column offsets in CellProfiler's native convention."""
        reference_pixels = np.asarray(self.reference_image, dtype=float)
        moving_pixels = np.asarray(self.moving_image, dtype=float)
        if reference_pixels.ndim != 2 or moving_pixels.ndim != 2:
            raise ValueError(
                "Align offset computation requires explicitly projected 2-D "
                "registration images."
            )
        if self.method is AlignModule.Method.NORMALIZED_CROSS_CORRELATION:
            column_offset, row_offset = cross_correlation_offset(
                reference_pixels, moving_pixels
            )
        else:
            selected_backend = AlignmentBackendStrategy.for_memory_type(
                backend_provider=self.alignment_backend_provider
            )
            column_offset, row_offset = selected_backend.mutual_information_offset(
                reference_pixels,
                moving_pixels,
                (
                    np.ones(reference_pixels.shape, dtype=bool)
                    if self.first_mask is None
                    else np.asarray(self.first_mask, dtype=bool)
                ),
                (
                    np.ones(moving_pixels.shape, dtype=bool)
                    if self.second_mask is None
                    else np.asarray(self.second_mask, dtype=bool)
                ),
            )
        return (int(row_offset), int(column_offset))


@dataclass(frozen=True)
class SimilarlyAlignedOutputGeometry:
    """Geometry for applying the second Align transform to additional images."""

    additional_image: np.ndarray
    second_image: np.ndarray
    second_offset: tuple[int, int]
    second_shape: tuple[int, int]
    crop_mode: AlignModule.CropMode

    @property
    def geometry(self) -> tuple[tuple[int, int], tuple[int, int]]:
        if self.crop_mode is AlignModule.CropMode.KEEP_SIZE:
            return (
                self.second_offset,
                tuple(np.asarray(self.additional_image).shape[:2]),
            )
        if tuple(np.asarray(self.additional_image).shape[:2]) != tuple(
            np.asarray(self.second_image).shape[:2]
        ):
            raise ValueError(
                "Align additional images with non-keep-size crop modes must share the second input image spatial shape."
            )
        return (self.second_offset, self.second_shape)


class AlignCropModeStrategy(
    EnumKeyedStrategyMixin[AlignModule.CropMode], ABC, metaclass=AutoRegisterMeta
):
    """Nominal strategy family for legacy Align crop modes."""

    __registry_key__ = "crop_mode_label"
    __enum_member_attr__ = "crop_mode"
    crop_mode: ClassVar[AlignModule.CropMode | None] = None
    crop_mode_label: ClassVar[str | None] = None

    @classmethod
    def for_crop_mode(cls, crop_mode: AlignModule.CropMode) -> AlignCropModeStrategy:
        return cls.for_enum_member(crop_mode)

    @abstractmethod
    def apply(
        self,
        offsets: AlignImageGeometry,
        shapes: AlignImageGeometry,
    ) -> AlignGeometryPair:
        """Return first/second image outputs for one crop mode."""


class KeepSizeAlignCropModeStrategy(AlignCropModeStrategy):
    """Keep aligned images in their original shape."""

    crop_mode = AlignModule.CropMode.KEEP_SIZE

    def apply(
        self,
        offsets: AlignImageGeometry,
        shapes: AlignImageGeometry,
    ) -> AlignGeometryPair:
        return (offsets, shapes)


class PadImagesAlignCropModeStrategy(AlignCropModeStrategy):
    """Pad both images to preserve all shifted content."""

    crop_mode = AlignModule.CropMode.PAD_IMAGES

    def apply(
        self,
        offsets: AlignImageGeometry,
        shapes: AlignImageGeometry,
    ) -> AlignGeometryPair:
        offsets_array = np.asarray(offsets, dtype=int)
        shapes_array = np.asarray(shapes, dtype=int)
        offsets_array = offsets_array - np.min(offsets_array, axis=0)[np.newaxis, :]
        shapes_array = shapes_array + offsets_array
        output_shape = np.max(shapes_array, axis=0)
        output_shapes = np.tile(output_shape, (len(shapes), 1))
        return (
            tuple(tuple(int(value) for value in row) for row in offsets_array),
            tuple(tuple(int(value) for value in row) for row in output_shapes),
        )


class CropToOverlapAlignCropModeStrategy(AlignCropModeStrategy):
    """Crop both images to the overlapping aligned region."""

    crop_mode = AlignModule.CropMode.CROP_TO_ALIGNED_REGION

    def apply(
        self,
        offsets: AlignImageGeometry,
        shapes: AlignImageGeometry,
    ) -> AlignGeometryPair:
        offsets_array = np.asarray(offsets, dtype=int)
        shapes_array = np.asarray(shapes, dtype=int)
        offsets_array = offsets_array - np.max(offsets_array, axis=0)[np.newaxis, :]
        shapes_array = shapes_array + offsets_array
        output_shape = np.min(shapes_array, axis=0)
        output_shapes = np.tile(output_shape, (len(shapes), 1))
        return (
            tuple(tuple(int(value) for value in row) for row in offsets_array),
            tuple(tuple(int(value) for value in row) for row in output_shapes),
        )


@dataclass(frozen=True, kw_only=True)
class AlignExecution(AlignMethodBackendFields):
    """Execute legacy CellProfiler Align semantics for stacked image payloads."""

    image: object
    crop_mode: AlignModule.CropMode
    additional_alignment_modes: AlignAdditionalModes

    def execute(
        self,
    ) -> tuple[AlignedImageStack, DataclassMeasurementColumnarRows]:
        """Return aligned image payloads followed by shift measurements."""
        input_data = np.asarray(self.image.data)
        input_metadata = self.image.metadata
        input_metadata.plane_axis.require_leading_data(
            "Align requires a declared input image plane axis."
        )
        plane_count = input_metadata.source_provenance.source_plane_count
        if plane_count < 2:
            raise ValueError(
                "Align requires at least two declared source image planes."
            )
        plane_projection = RuntimePlaneAxisValueProjection.preserve(
            axis=input_metadata.plane_axis,
            axis_size=plane_count,
        )
        plane_projection.validate_shape(input_data.shape, value_name="Align input")
        image_payloads = tuple(
            RuntimeSliceProjection.value_for_slice(
                self.image,
                plane_projection.selected_plane(index),
            )
            for index in range(plane_count)
        )
        images = tuple(
            np.asarray(payload.data) for payload in image_payloads
        )
        first_image, second_image = images[:2]
        metadata = tuple(payload.metadata for payload in image_payloads)
        masks = tuple(
            self.spatial_mask(payload, image, plane_metadata)
            for payload, image, plane_metadata in zip(
                image_payloads,
                images,
                metadata,
                strict=True,
            )
        )
        registration_images = tuple(
            self.registration_image(image, plane_metadata)
            for image, plane_metadata in zip(images, metadata, strict=True)
        )
        additional_count = len(images) - 2
        if additional_count == 0:
            if self.additional_alignment_modes:
                raise ValueError(
                    "Align got additional alignment modes without extra images."
                )
            additional_modes: tuple[AlignModule.AdditionalMode, ...] = ()
        elif not self.additional_alignment_modes:
            additional_modes = (
                AlignModule.AdditionalMode.SIMILARLY,
            ) * additional_count
        else:
            additional_modes = tuple(
                AlignModule.AdditionalMode.from_literal(mode)
                for mode in self.additional_alignment_modes
            )
            if len(additional_modes) != additional_count:
                raise ValueError(
                    "Align additional alignment mode count must match additional "
                    f"image count; got {len(additional_modes)} modes for "
                    f"{additional_count} images."
                )
        row_offset, column_offset = TranslationOffsetRequest(
            reference_image=registration_images[0],
            moving_image=registration_images[1],
            method=self.method,
            first_mask=masks[0],
            second_mask=masks[1],
            alignment_backend_provider=self.alignment_backend_provider,
        ).offset()
        normalized_crop_mode = self.crop_mode
        offsets, shapes = AlignCropModeStrategy.for_crop_mode(
            normalized_crop_mode
        ).apply(
            ((0, 0), (row_offset, column_offset)),
            (first_image.shape[:2], second_image.shape[:2]),
        )
        outputs = [
            AlignOutputRequest.payload_for(
                image=first_image,
                mask=masks[0],
                metadata=metadata[0],
                offset=offsets[0],
                shape=shapes[0],
            ),
            AlignOutputRequest.payload_for(
                image=second_image,
                mask=masks[1],
                metadata=metadata[1],
                offset=offsets[1],
                shape=shapes[1],
            ),
        ]
        additional_measurements: list[AlignShiftMeasurement] = []
        for output_index, (
            additional_image,
            additional_mask,
            additional_metadata,
            mode,
        ) in enumerate(
            zip(images[2:], masks[2:], metadata[2:], additional_modes, strict=True),
            start=2,
        ):
            if mode is not AlignModule.AdditionalMode.SIMILARLY:
                raise ValueError(
                    f"Unsupported Align additional-image mode {mode.value!r}."
                )
            additional_offset, additional_shape = SimilarlyAlignedOutputGeometry(
                additional_image=additional_image,
                second_image=second_image,
                second_offset=offsets[1],
                second_shape=shapes[1],
                crop_mode=normalized_crop_mode,
            ).geometry
            outputs.append(
                AlignOutputRequest.payload_for(
                    image=additional_image,
                    mask=additional_mask,
                    metadata=additional_metadata,
                    offset=additional_offset,
                    shape=additional_shape,
                )
            )
            additional_measurements.append(
                AlignShiftMeasurement.from_offset(
                    output_index=output_index,
                    offset=additional_offset,
                )
            )
        measurements = (
            AlignShiftMeasurement.from_offset(
                output_index=0,
                offset=offsets[0],
            ),
            AlignShiftMeasurement.from_offset(
                output_index=1,
                offset=offsets[1],
            ),
            *additional_measurements,
        )
        return (
            AlignedImageStack(tuple(outputs)),
            DataclassMeasurementColumnarRows(
                measurements,
                row_type=AlignShiftMeasurement,
            ),
        )

    @staticmethod
    def registration_image(
        image: np.ndarray,
        metadata: ImagePayloadMetadata,
    ) -> np.ndarray:
        """Return 2-D registration pixels from declared channel semantics."""
        channel_axis = metadata.axis_index(ColourAxis, image)
        if channel_axis is None:
            if image.ndim != 2:
                raise ValueError(
                    "Align image planes without a source channel axis must be 2-D."
                )
            return np.asarray(image, dtype=float)
        projected = np.mean(np.asarray(image, dtype=float), axis=channel_axis)
        if projected.ndim != 2:
            raise ValueError(
                "Align source channel projection must produce a 2-D image."
            )
        return projected

    @staticmethod
    def spatial_mask(
        payload: object,
        image: np.ndarray,
        metadata: ImagePayloadMetadata,
    ) -> np.ndarray | None:
        """Return a 2-D mask using the image plane's declared channel axis."""
        mask = payload.mask
        if mask is None:
            return None
        mask_array = metadata.mask_domain(image).broadcast_to_data(mask)
        channel_axis = metadata.axis_index(ColourAxis, image)
        if channel_axis is not None:
            mask_array = np.all(mask_array, axis=channel_axis)
        if mask_array.ndim != 2:
            raise ValueError("Align image-plane masks must resolve to 2-D.")
        return np.asarray(mask_array, dtype=bool)


def prepare_align() -> None:
    """Compile alignment backend kernels outside measured execution."""
    reference = np.zeros((32, 32), dtype=np.float32)
    moving = np.zeros((32, 32), dtype=np.float32)
    reference[8:20, 9:21] = 1.0
    moving[9:21, 8:20] = 1.0
    TranslationOffsetRequest(
        reference_image=reference,
        moving_image=moving,
        method=AlignModule.Method.MUTUAL_INFORMATION,
        first_mask=None,
        second_mask=None,
        alignment_backend_provider=DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    ).offset()


@required_axis_roles(ColourAxis)
@numpy(contract=Pure3DContract)
def align(
    image: ImagePayload,
    *,
    method: AlignModule.Method = AlignModule.Method.MUTUAL_INFORMATION,
    crop_mode: AlignModule.CropMode = AlignModule.CropMode.KEEP_SIZE,
    additional_alignment_modes: AlignAdditionalModes = (),
    alignment_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[AlignedImageStack, DataclassMeasurementColumnarRows]:
    """Align primary images and apply declared additional-image shifts."""
    return AlignExecution(
        image=image,
        method=method,
        crop_mode=crop_mode,
        additional_alignment_modes=additional_alignment_modes,
        alignment_backend_provider=alignment_backend_provider,
    ).execute()


align.__arraypipe_prepare__ = prepare_align


__all__ = public_names_from_objects(
    AlignExecution,
    AlignShiftMeasurement,
    align,
    prepare_align,
)

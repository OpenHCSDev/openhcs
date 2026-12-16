"""Setting declarations and artifact contracts for CellProfiler Align."""

from __future__ import annotations

from enum import Enum
from typing import Any, ClassVar

from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.payload_relations import ImageMeasurementSubjectRelation
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    CellProfilerLiteralEnumMixin,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import NoObjectNameMeasurementRecordMixin
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_name_matches,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import PayloadOnlyMeasurementRecordMixin
from arraypipe.source.source_plane_alignment import SourcePlaneIdentitySequenceAlignment


class AlignModuleContractMixin(
    NoObjectNameMeasurementRecordMixin,
    PayloadOnlyMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
):
    """Setting bindings, crop/method enums, and artifact contracts for Align."""

    class Method(Enum):
        """Image-registration metric supported by CellProfiler Align."""

        MUTUAL_INFORMATION = "Mutual Information"
        NORMALIZED_CROSS_CORRELATION = "Normalized Cross Correlation"

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        """Declare every aligned image as a subject of Align measurements."""

        return (
            *super().measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
            *(
                ImageMeasurementSubjectRelation(
                    source=ArtifactSpec.output(
                        output_name,
                        ImageArtifactType,
                    ).ref()
                )
                for output_name in cls._image_output_names(module)
            ),
        )

    method_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the alignment method"
    )
    crop_mode_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Crop mode",
        aliases=("Crop output images to retain just the aligned regions?",),
    )
    first_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the first input image"
    )
    first_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the first output image"
    )
    second_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the second input image"
    )
    second_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the second output image"
    )
    additional_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the additional image"
    )
    additional_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the output image"
    )
    additional_mode_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select how the alignment is to be applied"
    )
    fixed_image_input_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding.input(first_input_setting, ImageArtifactType),
        SettingToKeywordBinding.input(second_input_setting, ImageArtifactType),
    )
    fixed_image_output_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding.output(first_output_setting, ImageArtifactType),
        SettingToKeywordBinding.output(second_output_setting, ImageArtifactType),
    )

    class AdditionalMode(CellProfilerLiteralEnumMixin, str, Enum):
        SIMILARLY = "Similarly"

    class CropMode(CellProfilerLiteralEnumMixin, str, Enum):
        KEEP_SIZE = "Keep size"
        CROP_TO_ALIGNED_REGION = "Crop to aligned region"
        PAD_IMAGES = "Pad images"

        @classmethod
        def _literal_aliases(
            cls,
        ) -> dict[str, AlignModuleContractMixin.CropMode]:
            return {
                "yes": cls.CROP_TO_ALIGNED_REGION,
                "true": cls.CROP_TO_ALIGNED_REGION,
                "no": cls.KEEP_SIZE,
                "false": cls.KEEP_SIZE,
            }

    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        *fixed_image_input_bindings,
        SettingToKeywordBinding.input(
            additional_input_setting,
            ImageArtifactType,
            repeated=True,
        ),
        *fixed_image_output_bindings,
        SettingToKeywordBinding.output(
            additional_output_setting,
            ImageArtifactType,
            repeated=True,
        ),
        SettingToKeywordBinding(method_setting, "method"),
        SettingToKeywordBinding(
            crop_mode_setting,
            "crop_mode",
            CropMode.from_literal,
        ),
        SettingToKeywordBinding(
            additional_mode_setting,
            "additional_alignment_modes",
            AdditionalMode.from_literal,
        ),
    )

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        method_text = optional_setting_value(module, cls.method_setting)
        kwargs: dict[str, Any] = {
            "method": (
                cls.Method(method_text)
                if method_text is not None
                else cls.Method.MUTUAL_INFORMATION
            ),
            "crop_mode": cls._crop_mode(module),
        }
        additional_modes = cls._additional_alignment_modes(module)
        if additional_modes:
            kwargs["additional_alignment_modes"] = additional_modes
        return bound.with_kwargs(kwargs)

    @classmethod
    def _image_output_names(cls, module: ModuleBlock) -> tuple[str, ...]:
        return (
            *(
                required_setting_value(module, binding.setting_name)
                for binding in cls.fixed_image_output_bindings
            ),
            *setting_values(module, cls.additional_output_setting),
        )

    @classmethod
    def _crop_mode(cls, module: ModuleBlock) -> AlignModuleContractMixin.CropMode:
        return cls.CropMode.from_literal(
            optional_setting_value(module, cls.crop_mode_setting) or "No"
        )

    @classmethod
    def _additional_alignment_modes(
        cls, module: ModuleBlock
    ) -> tuple[AlignModuleContractMixin.AdditionalMode, ...]:
        additional_inputs = setting_values(module, cls.additional_input_setting)
        additional_outputs = setting_values(module, cls.additional_output_setting)
        if len(additional_inputs) != len(additional_outputs):
            raise ValueError(
                f"Module Align({module.module_num}) has {len(additional_inputs)} additional inputs but {len(additional_outputs)} additional outputs."
            )
        raw_modes = setting_values(module, cls.additional_mode_setting)
        if not raw_modes:
            return (cls.AdditionalMode.SIMILARLY,) * len(additional_inputs)
        modes = tuple((cls.AdditionalMode.from_literal(value) for value in raw_modes))
        if len(modes) != len(additional_inputs):
            raise ValueError(
                f"Module Align({module.module_num}) has {len(modes)} additional alignment modes for {len(additional_inputs)} additional images."
            )
        return modes

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Derive one output identity for every reconstructed Align input."""

        del invocation
        fixed_inputs = tuple(
            cls._setting_record_values(existing_records, binding.setting_name)
            for binding in cls.fixed_image_input_bindings
        )
        additional_inputs = cls._setting_record_values(
            existing_records, cls.additional_input_setting
        )
        if any(len(names) != 1 for names in fixed_inputs):
            raise ValueError(
                "Align reconstruction requires exactly one first and second image."
            )

        expected_outputs = (
            *((binding.setting_name, 1) for binding in cls.fixed_image_output_bindings),
            (cls.additional_output_setting, len(additional_inputs)),
        )
        records: list[ModuleSetting] = []
        output_position = 0
        for setting, expected_count in expected_outputs:
            existing_names = cls._setting_record_values(existing_records, setting)
            if len(existing_names) > expected_count:
                raise ValueError(
                    f"Align output setting {setting_names(setting)[0]!r} declares "
                    f"{len(existing_names)} names for {expected_count} inputs."
                )
            for _ in range(expected_count - len(existing_names)):
                records.append(
                    ModuleSetting(
                        setting_names(setting)[0],
                        cls.canonical_output_artifact_name(
                            artifact_type=ImageArtifactType,
                            output_position=output_position + len(existing_names),
                            block_position=block_position,
                            step_context=step_context,
                        ),
                    )
                )
                existing_names = (*existing_names, records[-1].value)
            output_position += expected_count
        return tuple(records)

    @staticmethod
    def _setting_record_values(records, setting) -> tuple[str, ...]:
        return tuple(
            str(record.value)
            for record in records
            if setting_name_matches(record.name, setting)
        )

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        """Preserve each aligned output's corresponding input stack scope."""
        del (
            invocation_key,
            step_context,
            binding,
        )
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if output_position >= len(image_inputs):
            raise ValueError(
                f"Align output {name!r} at position {output_position} has no "
                f"corresponding input in {image_inputs!r}."
            )
        return (
            SourceStackLineageSourceRelation(
                source=image_inputs[output_position].ref()
            ),
        )

    @classmethod
    def measurement_record_source_metadata(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ImagePayloadMetadata:

        del rows
        image_output_specs = tuple(
            primary
            for spec in request.callable_contract.artifact_outputs.of_artifact_type(ImageArtifactType)
            for primary in spec.as_primary_spec_tuple()
        )
        if not image_output_specs:
            raise ValueError(
                f"{cls.__name__} requires at least one declared image output."
            )
        source_payloads = tuple(
            request.artifact_output_value(spec) for spec in image_output_specs
        )
        identity_policy = request.adapter.request.source_binding_plan.image_set_identity_policy()
        identity_axes = tuple(
            payload.metadata.source_provenance.image_set_axis(
                identity_policy
            )
            for payload in source_payloads
        )
        missing_identity_specs = tuple(
            image_output_specs[index].ref()
            for index, identity_axis in enumerate(identity_axes)
            if not identity_axis
        )
        if missing_identity_specs:
            raise ValueError(
                f"{cls.__name__} image outputs do not carry producer-declared "
                f"source identity: {missing_identity_specs!r}."
            )
        unaligned_indexes = SourcePlaneIdentitySequenceAlignment.unaligned_axis_indexes(
            identity_axes
        )
        if unaligned_indexes:
            raise ValueError(
                f"{cls.__name__} image outputs do not share one source image-set "
                "axis: "
                f"reference={image_output_specs[0].ref()!r}; "
                f"unaligned={tuple(image_output_specs[index].ref() for index in unaligned_indexes)!r}."
            )
        source_metadata = ImagePayloadMetadata.compose(
            source_payloads,
            source_metadata=tuple(
                payload.metadata for payload in source_payloads
            ),
        ).collapse_leading_plane_axis()
        return source_metadata

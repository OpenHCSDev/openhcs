"""Setting bindings, shape enums, and artifact contracts for CellProfiler Crop."""

from __future__ import annotations

from enum import Enum
from typing import ClassVar

import numpy as np

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.payload_relations import InputStackBroadcastSourceRelation
from arraypipe.artifacts.relations import ArtifactSidecarSourceRelation
from arraypipe.artifacts.sidecars import ArtifactSidecarRole
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    StandardImageInputOutputSettingsMixin,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import (
    SourceQualifiedWideMeasurementRowsModule,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.setting_names import (
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_float,
)


class CropMask(ArtifactSidecarRole):
    """The cropping mask CellProfiler's Crop module publishes beside a cropped image."""

    name = "crop_mask"


class CropModuleContractMixin(
    StandardImageInputOutputSettingsMixin,
    NoObjectNameMeasurementRecordMixin,
    ProducedImageMeasurementRecordMixin,
    SourceQualifiedWideMeasurementRowsModule,
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
):
    """Setting bindings, crop shape enums, and sidecar artifact contracts for Crop."""

    cycle_pattern_setting: ClassVar[str] = "Apply which cycle's cropping pattern?"
    ignored_settings = (cycle_pattern_setting,)
    measurement_category_prefixes = (("crop",),)
    measurement_record_excluded_fields = frozenset({"fraction_retained"})

    shape_setting: ClassVar[str] = "Select the cropping shape"
    method_setting: ClassVar[str] = "Select the cropping method"
    removal_setting: ClassVar[str] = "Remove empty rows and columns?"
    mask_image_setting: ClassVar[str] = "Select the masking image"
    previous_image_setting: ClassVar[str] = "Select the image with a cropping mask"
    objects_setting: ClassVar[str] = "Select the objects"
    left_right_setting: ClassVar[str] = "Left and right rectangle positions"
    top_bottom_setting: ClassVar[str] = "Top and bottom rectangle positions"
    ellipse_center_setting: ClassVar[str] = "Coordinates of ellipse center"
    ellipse_x_radius_setting: ClassVar[str] = "Ellipse radius, X direction"
    ellipse_y_radius_setting: ClassVar[str] = "Ellipse radius, Y direction"
    mask_image_binding = SettingToKeywordBinding.input(
        mask_image_setting, ImageArtifactType, runtime_parameter_name="topology_inputs"
    )
    previous_image_binding = SettingToKeywordBinding.input(
        previous_image_setting,
        ImageArtifactType,
        runtime_parameter_name="topology_inputs",
        sidecar_role=CropMask,
    )
    objects_binding = SettingToKeywordBinding.input(
        objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="topology_inputs",
    )

    class Shape(str, Enum):
        RECTANGLE = "Rectangle"
        ELLIPSE = "Ellipse"
        IMAGE = "Image"
        OBJECTS = "Objects"
        CROPPING = "Previous cropping"

        @property
        def requires_crop_mask_sidecar(self) -> bool:
            return self is type(self).CROPPING

        def topology_input_binding_for(
            self,
            module_cls: type[CropModuleContractMixin],
        ) -> SettingToKeywordBinding | None:
            shape_cls = CropModuleContractMixin.Shape
            if self in (shape_cls.RECTANGLE, shape_cls.ELLIPSE):
                return None
            if self is shape_cls.IMAGE:
                return module_cls.mask_image_binding
            if self is shape_cls.OBJECTS:
                return module_cls.objects_binding
            if self is shape_cls.CROPPING:
                return module_cls.previous_image_binding
            raise AssertionError(f"Unsupported Crop shape {self!r}.")

        @property
        def topology_artifact_type(self) -> type[ArtifactType] | None:
            """Return the exact compiled artifact type required by this shape."""

            shape_cls = CropModuleContractMixin.Shape
            if self in (shape_cls.RECTANGLE, shape_cls.ELLIPSE):
                return None
            if self in (shape_cls.IMAGE, shape_cls.CROPPING):
                return ImageArtifactType
            if self is shape_cls.OBJECTS:
                return ObjectLabelsArtifactType
            raise AssertionError(f"Unsupported Crop shape {self!r}.")

        def validate_topology_specs(
            self,
            specs: tuple[ArtifactSpec, ...],
        ) -> None:
            """Validate exact declared topology-input cardinality and role."""

            artifact_type = self.topology_artifact_type
            expected_count = 0 if artifact_type is None else 1
            if len(specs) != expected_count:
                raise ValueError(
                    f"Crop shape {self.value!r} requires {expected_count} topology "
                    f"input(s), got {tuple(spec.ref() for spec in specs)!r}."
                )
            if (
                artifact_type is not None
                and specs[0].artifact_type is not artifact_type
            ):
                raise TypeError(
                    f"Crop shape {self.value!r} requires "
                    f"{artifact_type.__name__}, got "
                    f"{specs[0].artifact_type.__name__}."
                )

        def runtime_topology_inputs(
            self,
            values: tuple[np.ndarray | ObjectLabelValue, ...],
        ) -> tuple[np.ndarray | None, ObjectLabelValue | None]:
            """Bind the canonical topology sequence to its declared Crop role."""

            artifact_type = self.topology_artifact_type
            expected_count = 0 if artifact_type is None else 1
            if len(values) != expected_count:
                raise ValueError(
                    f"Crop shape {self.value!r} requires {expected_count} topology "
                    f"input(s), got {len(values)}."
                )
            if artifact_type is None:
                return (None, None)
            value = values[0]
            if self is type(self).OBJECTS:
                if not isinstance(value, ObjectLabelValue):
                    raise TypeError(
                        f"Crop shape {self.value!r} requires ObjectLabelValue, "
                        f"got {type(value).__name__}."
                    )
                return (None, value)
            if isinstance(value, ObjectLabelValue):
                raise TypeError(
                    f"Crop shape {self.value!r} requires an image topology input, "
                    "not ObjectLabelValue."
                )
            return (value, None)

    class Method(str, Enum):
        COORDINATES = "Coordinates"
        MOUSE = "Mouse"

        @property
        def is_coordinate_based(self) -> bool:
            return self is type(self).COORDINATES

    class RemovalMethod(str, Enum):
        NO = "No"
        EDGES = "Edges"
        ALL = "All"

        @property
        def removes_empty_rows_or_columns(self) -> bool:
            return self is not type(self).NO

        @property
        def removes_internal_empty_rows_or_columns(self) -> bool:
            return self is type(self).ALL

    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        mask_image_binding,
        previous_image_binding,
        objects_binding,
        SettingToKeywordBinding(
            shape_setting,
            "crop_shape",
            cellprofiler_enum_setting_parser(Shape),
        ),
        SettingToKeywordBinding(
            method_setting,
            "cropping_method",
            cellprofiler_enum_setting_parser(Method),
        ),
        SettingToKeywordBinding(
            removal_setting,
            "removal_method",
            cellprofiler_enum_setting_parser(RemovalMethod),
        ),
        SettingToKeywordBinding(
            left_right_setting,
            "left_right_rectangle_positions",
        ),
        SettingToKeywordBinding(
            top_bottom_setting,
            "top_bottom_rectangle_positions",
        ),
        SettingToKeywordBinding(ellipse_center_setting, "ellipse_center"),
        SettingToKeywordBinding(
            ellipse_x_radius_setting,
            "ellipse_x_radius",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            ellipse_y_radius_setting,
            "ellipse_y_radius",
            parse_cellprofiler_float,
        ),
    )

    @classmethod
    def shape(cls, module: ModuleBlock) -> CropModuleContractMixin.Shape:
        return cls.Shape(
            optional_setting_value(module, cls.shape_setting)
            or cls.Shape.RECTANGLE.value
        )

    @classmethod
    def method(cls, module: ModuleBlock) -> CropModuleContractMixin.Method:
        return cls.Method(
            optional_setting_value(module, cls.method_setting)
            or cls.Method.COORDINATES.value
        )

    @classmethod
    def input_image_name(cls, module: ModuleBlock) -> str:
        return required_setting_value(module, cls.input_image_setting)

    @classmethod
    def output_image_name(cls, module: ModuleBlock) -> str:
        return required_setting_value(module, cls.output_image_setting)

    @classmethod
    def _topology_input_binding(
        cls,
        module: ModuleBlock,
    ) -> SettingToKeywordBinding | None:
        """Return the exact setting binding for the selected Crop topology role."""

        return cls.shape(module).topology_input_binding_for(cls)

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        topology_binding = cls._topology_input_binding(module)
        return tuple(
            binding
            for binding in bindings
            if binding is not cls.mask_image_binding or binding is topology_binding
            if binding is not cls.objects_binding or binding is topology_binding
            if binding is not cls.previous_image_binding or binding is topology_binding
        )

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        shape = cls.shape(module)
        topology_binding = cls._topology_input_binding(module)
        if topology_binding is None:
            topology_inputs: tuple[ArtifactSpec, ...] = ()
        else:
            topology_parameter_name = topology_binding.require_runtime_parameter_name()
            topology_inputs = tuple(
                spec
                for spec in inputs
                if spec.parameter_name == topology_parameter_name
            )
        shape.validate_topology_specs(topology_inputs)
        if topology_binding is None:
            return inputs.specs

        primary_image = inputs.require_by_name_and_artifact_type(
            cls.input_image_name(module),
            ImageArtifactType,
        )
        (topology_input,) = topology_inputs
        if (
            shape.requires_crop_mask_sidecar
            and topology_input.sidecar_role is not CropMask
        ):
            raise ValueError(
                f"Crop({module.module_num}) requires one exact crop-mask sidecar, "
                f"got {topology_input!r}."
            )
        topology_artifact_type = shape.topology_artifact_type
        if topology_artifact_type is None:
            raise AssertionError(
                f"Crop shape {shape!r} requires a topology artifact type."
            )
        return topology_artifact_type.project_crop_topology_inputs(
            inputs.specs,
            topology_input,
            primary_image,
            InputStackBroadcastSourceRelation,
        )

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        output_name = cls.output_image_name(module)
        primary_output = ArtifactSpecCollection(
            outputs
        ).require_by_name_and_artifact_type(output_name, ImageArtifactType)
        sidecar = ArtifactSpec.output(
            CropMask.name_for(output_name),
            ImageArtifactType,
            relations=(
                *primary_output.relations,
                ArtifactSidecarSourceRelation(source=primary_output.ref()),
            ),
            sidecar_role=CropMask,
        )
        declared: list[ArtifactSpec] = []
        for output in outputs:
            declared.append(output)
            if output.name == output_name:
                output.artifact_type.handle_artifact_contract_outputs(sidecar, declared)
        if sidecar not in declared:
            raise ValueError(
                f"Crop({module.module_num}) did not declare primary image output "
                f"{output_name!r}."
            )
        return tuple(declared)

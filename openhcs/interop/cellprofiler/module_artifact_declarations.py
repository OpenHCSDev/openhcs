"""Nominal artifact declarations authorities for CellProfiler modules."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Callable
from dataclasses import replace
from typing import ClassVar

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.payload_relations import (
    ImageMeasurementSubjectRelation,
    InputImageSetContextSourceRelation,
    ObjectMeasurementSubjectRelation,
)
from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.specs import (
    ArtifactSpec,
    ArtifactSpecCollection,
)
from arraypipe.callable.callable_contract import (
    CallableContract,
    CallableProjection,
)
from arraypipe.callable.callable_declarations import ImagePayloadConsumption
from arraypipe.callable.function_pattern_syntax import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.config.input_source import InputSource, ReadPipelineStart
from arraypipe.config.pipeline_config import SourceBindingsConfig
from arraypipe.measurements.runtime_measurements import MeasurementScope
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from arraypipe.artifacts.relations import ArtifactSpecRelation, GroupLineageSourceRelation
from arraypipe.steps.function_runtime import (
    RuntimeCallableKwargs,
    RuntimeFunctionOutput,
)

from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    is_blank_symbol_name,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding


from openhcs.interop.cellprofiler.measurement_scope import (
    CellProfilerMeasurementTargetScope,
    coerce_cellprofiler_measurement_target_scope,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings


class DirectCallableCellProfilerModule(CellProfilerModule):
    """Module executed through a generic OpenHCS callable instead of the CP runtime adapter."""

    @classmethod
    def runtime_adapter_for_scope(cls, scope, adapter_spec):
        del scope, adapter_spec
        return None


class DeclaredImageInputOutputBindingsMixin(CellProfilerModuleSettings):
    """Derive input/output image bindings from declared setting names."""

    input_image_setting: ClassVar[str | SettingNameFamily]
    output_image_setting: ClassVar[str | SettingNameFamily]
    input_image_repeated: ClassVar[bool] = False
    output_image_repeated: ClassVar[bool] = False
    output_image_parameter_name: ClassVar[str | None] = None
    input_image_binding: ClassVar[SettingToKeywordBinding]
    output_image_binding: ClassVar[SettingToKeywordBinding]

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if hasattr(cls, "input_image_setting") and (
            not hasattr(cls, "input_image_binding")
            or "input_image_setting" in cls.__dict__
            or "input_image_repeated" in cls.__dict__
        ):
            cls.input_image_binding = SettingToKeywordBinding.input(
                cls.input_image_setting,
                ImageArtifactType,
                repeated=cls.input_image_repeated,
            )
        if hasattr(cls, "output_image_setting") and (
            not hasattr(cls, "output_image_binding")
            or "output_image_setting" in cls.__dict__
            or "output_image_repeated" in cls.__dict__
            or "output_image_parameter_name" in cls.__dict__
        ):
            cls.output_image_binding = SettingToKeywordBinding.output(
                cls.output_image_setting,
                ImageArtifactType,
                cls.output_image_parameter_name,
                repeated=cls.output_image_repeated,
            )

    @classmethod
    def declared_setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        inherited = super().declared_setting_bindings()
        declared: list[SettingToKeywordBinding] = []
        if hasattr(cls, "input_image_binding") and cls.input_image_binding not in inherited:
            declared.append(cls.input_image_binding)
        if hasattr(cls, "output_image_binding") and cls.output_image_binding not in inherited:
            declared.append(cls.output_image_binding)
        return (*declared, *inherited)


class DeclaredMaskInputBindingsMixin(CellProfilerModuleSettings):
    """Derive masking image/object input bindings from declared setting names."""

    masking_image_setting: ClassVar[str | SettingNameFamily | None] = None
    masking_objects_setting: ClassVar[str | SettingNameFamily | None] = None
    masking_image_binding: ClassVar[SettingToKeywordBinding | None] = None
    masking_objects_binding: ClassVar[SettingToKeywordBinding | None] = None

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.masking_image_setting is not None and (
            cls.masking_image_binding is None
            or "masking_image_setting" in cls.__dict__
        ):
            cls.masking_image_binding = SettingToKeywordBinding.input(
                cls.masking_image_setting,
                ImageArtifactType,
                runtime_parameter_name="mask",
            )
        if cls.masking_objects_setting is not None and (
            cls.masking_objects_binding is None
            or "masking_objects_setting" in cls.__dict__
        ):
            cls.masking_objects_binding = SettingToKeywordBinding.input(
                cls.masking_objects_setting,
                ObjectLabelsArtifactType,
                runtime_parameter_name="mask",
            )

    @classmethod
    def declared_setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        inherited = super().declared_setting_bindings()
        declared: list[SettingToKeywordBinding] = []
        if (
            cls.masking_image_binding is not None
            and cls.masking_image_binding not in inherited
        ):
            declared.append(cls.masking_image_binding)
        if (
            cls.masking_objects_binding is not None
            and cls.masking_objects_binding not in inherited
        ):
            declared.append(cls.masking_objects_binding)
        return (*declared, *inherited)


class VolumetricResizeSettingsMixin:
    """Shared desired-dimensions and volumetric resize setting declarations."""

    desired_dimensions_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the image with the desired dimensions"
    )
    factor_z_setting: ClassVar[SettingNameFamily | None] = None
    planes_setting: ClassVar[SettingNameFamily | None] = None
    volumetric_settings: ClassVar[tuple[SettingNameFamily, ...]] = ()

    @classmethod
    def _should_bind_volumetric_settings(cls) -> bool:
        if cls.factor_z_setting is None or cls.planes_setting is None:
            return False
        if not cls.volumetric_settings:
            return True
        return (
            "factor_z_setting" in cls.__dict__
            or "planes_setting" in cls.__dict__
        )

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls._should_bind_volumetric_settings():
            assert cls.factor_z_setting is not None and cls.planes_setting is not None
            cls.volumetric_settings = (cls.factor_z_setting, cls.planes_setting)


class DeclaredObjectsInputOutputBindingsMixin(CellProfilerModuleSettings):
    """Derive input/output object-label bindings from declared setting names."""

    input_objects_setting: ClassVar[str | SettingNameFamily]
    output_objects_setting: ClassVar[str | SettingNameFamily]
    input_objects_runtime_parameter_name: ClassVar[str] = "labels"
    input_objects_binding: ClassVar[SettingToKeywordBinding]
    output_objects_binding: ClassVar[SettingToKeywordBinding]

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if hasattr(cls, "input_objects_setting") and (
            not hasattr(cls, "input_objects_binding")
            or "input_objects_setting" in cls.__dict__
            or "input_objects_runtime_parameter_name" in cls.__dict__
        ):
            cls.input_objects_binding = SettingToKeywordBinding.input(
                cls.input_objects_setting,
                ObjectLabelsArtifactType,
                runtime_parameter_name=cls.input_objects_runtime_parameter_name,
            )
        if hasattr(cls, "output_objects_setting") and (
            not hasattr(cls, "output_objects_binding")
            or "output_objects_setting" in cls.__dict__
        ):
            cls.output_objects_binding = SettingToKeywordBinding.output(
                cls.output_objects_setting,
                ObjectLabelsArtifactType,
            )

    @classmethod
    def declared_setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        inherited = super().declared_setting_bindings()
        declared: list[SettingToKeywordBinding] = []
        if hasattr(cls, "input_objects_binding") and cls.input_objects_binding not in inherited:
            declared.append(cls.input_objects_binding)
        if hasattr(cls, "output_objects_binding") and cls.output_objects_binding not in inherited:
            declared.append(cls.output_objects_binding)
        return (*declared, *inherited)


class StandardImageOutputSettingMixin(DeclaredImageInputOutputBindingsMixin):
    """Shared standard output image setting name and binding."""

    output_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the output image"
    )


class StandardImageInputOutputSettingsMixin(StandardImageOutputSettingMixin):
    """Shared standard input/output image setting names and bindings."""

    input_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the input image"
    )


class StandardImageTransformSettingsMixin(StandardImageInputOutputSettingsMixin):
    """Shared default (input_image_binding, output_image_binding) tuple."""


class StandardObjectsInputSettingMixin(DeclaredObjectsInputOutputBindingsMixin):
    """Shared standard input objects setting name and binding."""

    input_objects_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the input objects"
    )


class StandardObjectsInputOutputSettingsMixin(StandardObjectsInputSettingMixin):
    """Shared standard input/output objects setting names and bindings."""

    output_objects_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the output objects"
    )


class ArtifactExportModule(DirectCallableCellProfilerModule):
    """Parent for modules whose materialized outputs expose selected artifacts."""

    @classmethod
    def finalize_artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        artifact_outputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Declare every exported input identity as output provenance."""

        outputs = super().finalize_artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
            artifact_outputs=artifact_outputs,
        )
        provenance = tuple(
            ArtifactSpecRelation(source=artifact_input.ref())
            for artifact_input in artifact_inputs.specs
        )
        return tuple(
            replace(output, relations=(*output.relations, *provenance))
            for output in outputs
        )


class NonExecutableCellProfilerModule(CellProfilerModule):
    """Nominal root for artifact declarations that emit no function step."""

    function_name = None

    emits_function_step = False

    @classmethod
    def answer_emits_function_step(cls, executable_modules: list[tuple[type[CellProfilerModule], ModuleBlock]], module) -> None:
        pass


class SourceSetupCellProfilerModule(NonExecutableCellProfilerModule):
    """Nominal root for setup modules that only contribute source declarations."""

    confidence: ClassVar[float] = 0.5

    @classmethod
    @abstractmethod
    def contribute_source_bindings(
        cls,
        module: ModuleBlock,
        config: SourceBindingsConfig,
    ) -> SourceBindingsConfig:
        """Return source declarations contributed by this setup module."""


class InteractiveCellProfilerModule(NonExecutableCellProfilerModule):
    """Nominal root for artifact modules requiring desktop interaction."""

    validated: ClassVar[bool] = False
    confidence: ClassVar[float] = 0.5

    @classmethod
    def validate_pipeline_import(cls, module: ModuleBlock) -> None:
        """Reject headless import instead of silently omitting interaction."""

        del module
        raise ValueError(
            f"CellProfiler module {cls.require_module_name()!r} requires "
            "interactive desktop input and cannot be imported as a headless "
            "OpenHCS FunctionStep."
        )


class ObjectArtifactInputModule(CellProfilerModule):
    """Parent for modules that consume object-label artifacts through declared settings."""

    @classmethod
    def measurement_record_source_metadata(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> ImagePayloadMetadata:
        """Compose image-feature ownership with exact object-input provenance."""

        object_inputs = ArtifactSpecCollection(
            request.callable_contract.artifact_inputs.specs
        ).of_artifact_type(ObjectLabelsArtifactType)
        if not object_inputs:
            return super().measurement_record_source_metadata(request, rows)
        return request.measurement_source_metadata(object_inputs)


class PreservesMainFlowOutputModule(CellProfilerModule):
    """Module that records auxiliary outputs while preserving the incoming main flow."""

    @classmethod
    def main_flow_output_specs(
        cls,
        main_flow_candidates: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        del cls, main_flow_candidates
        return ()


class BlankObjectGateIgnoredSettingsModule(CellProfilerModule):
    """Module that ignores its object gate setting when its value is blank."""

    object_gate_setting: ClassVar[SettingNameFamily]

    @classmethod
    def ignored_settings_for(
        cls, module: ModuleBlock
    ) -> tuple[str | SettingNameFamily, ...]:
        ignored = tuple(cls.ignored_settings)
        value = cls.setting_value(module, cls.object_gate_setting, include_blank=True)
        if value is not None and (not value.strip() or is_blank_symbol_name(value)):
            return (*ignored, cls.object_gate_setting)
        return ignored


class MeasurementArtifactOutputModule(CellProfilerModule):
    """Parent for modules that emit the standard measurement artifact."""

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Preserve all dependencies while inheriting the invocation domain."""

        inherited = super().measurement_output_relations(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        provenance_relations = tuple(
            ArtifactSpecRelation(source=artifact_input.ref())
            for artifact_input in artifact_inputs.specs
        )
        invocation_domain_inputs = cls.invocation_domain_inputs(
            CallableProjection.from_callable(
                cls.require_callable(invocation_key.function_name)
            ).declared_contract(),
            artifact_inputs.specs,
        )
        return (
            *provenance_relations,
            *(
                GroupLineageSourceRelation(source=artifact_input.ref())
                for artifact_input in invocation_domain_inputs
            ),
            *inherited,
        )

    @classmethod
    def artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        inherited_outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        return (
            *inherited_outputs,
            cls.measurement_output_artifact(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
        )


class ImageMeasurementInputModule(
    MeasurementArtifactOutputModule,
):
    """Parent for measurement modules that consume image measurement inputs."""

    image_measurement_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select images to measure",
        aliases=(
            "Select an image to measure",
            "Select the image to measure",
            "Select the images to measure",
        ),
    )
    image_measurement_binding = SettingToKeywordBinding.input(
        image_measurement_setting,
        ImageArtifactType,
        repeated=True,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        image_measurement_binding,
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
        """Bind measured object sets to exactly the selected input image contexts."""
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        image_contexts = tuple(
            InputImageSetContextSourceRelation(spec.ref())
            for spec in inputs.of_artifact_type(ImageArtifactType)
        )
        return tuple(
            spec.artifact_type.attach_image_context_relations(spec, image_contexts)
            for spec in inputs
        )

    @classmethod
    def input_source_for_contract(
        cls,
        callable_contract: CallableContract,
        *,
        step_context: ArtifactDeclarationStepContext,
    ) -> type[InputSource]:
        """Keep original measurement images alongside produced image subjects."""
        produced_refs = frozenset(
            producer.spec.ref().for_plan_type(ArtifactInputPlan)
            for producer in step_context.available_artifact_producers
        )
        if any(
            spec.ref() not in produced_refs
            and step_context.source_bindings.binding_for_artifact_ref(spec.ref()) is not None
            for spec in callable_contract.artifact_inputs.of_artifact_type(ImageArtifactType)
        ):
            return ReadPipelineStart
        return super().input_source_for_contract(
            callable_contract,
            step_context=step_context,
        )

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Declare exact image subjects for image-scoped measurements."""

        object_inputs = artifact_inputs.of_artifact_type(ObjectLabelsArtifactType)
        image_subjects = (
            ()
            if cls.executes_per_object_measurements(object_inputs)
            else tuple(
                ImageMeasurementSubjectRelation(source=spec.ref())
                for spec in artifact_inputs.of_artifact_type(ImageArtifactType)
            )
        )
        return (
            *super().measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
            *image_subjects,
        )

    @classmethod
    def executes_per_image_measurements(
        cls,
        func: Callable[..., RuntimeFunctionOutput],
        object_inputs: tuple[ArtifactSpec, ...],
        *,
        callable_contract: CallableContract,
    ) -> bool:
        """Execute natural image measurements once per declared image input."""

        del func
        return (
            not cls.executes_per_object_measurements(object_inputs)
            and not any(
                spec.has_bound_parameter()
                for spec in callable_contract.artifact_inputs
            )
            and callable_contract.image_payload_consumption
            is not ImagePayloadConsumption.COMPOSED
        )


class ObjectMeasurementArtifactOutputModule(MeasurementArtifactOutputModule):
    """Compose object subjects independently of input settings and splitting."""

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Declare exact object subjects for object-scoped measurements."""

        return (
            *super().measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
            *(
                ObjectMeasurementSubjectRelation(source=spec.ref())
                for spec in artifact_inputs.of_artifact_type(ObjectLabelsArtifactType)
            ),
        )


class ObjectMeasurementInputModule(
    ObjectMeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
):
    """Parent for measurement modules that consume object-label measurement inputs."""

    object_measurement_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select object sets to measure",
        aliases=("Select objects to measure", "Select an object to measure"),
    )
    object_measurement_binding = SettingToKeywordBinding.input(
        object_measurement_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
        repeated=True,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        object_measurement_binding,
    )

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks: tuple[ModuleBlock, ...],
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleBlock, ...]:
        """Require selection intent before reconstructing multiple object subjects."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks, invocation=invocation, step_context=step_context,
        )
        binding = cls.object_measurement_binding
        selector = binding.require_parameter_name()
        if selector not in invocation.kwargs_dict:
            for block in blocks:
                subjects = cls.artifact_names_for_binding(block, binding)
                if len(subjects) > 1:
                    return ()
        return blocks

    @classmethod
    def processing_group_scope_inputs(
        cls,
        callable_contract: CallableContract,
    ) -> tuple[ArtifactSpec, ...]:
        """Keep all declared measurement subjects in one logical module batch."""
        source_refs = frozenset(
            spec.ref() for spec in (
                *super().processing_group_scope_inputs(callable_contract),
                *callable_contract.group_scope_inputs,
            )
        )
        return tuple(
            spec
            for spec in callable_contract.artifact_inputs
            if spec.ref() in source_refs
        )


class ScopedMeasurementModule(
    ImageMeasurementInputModule, ObjectMeasurementInputModule
):
    """Module declaration parent for CellProfiler modules with target-scope settings."""

    measurement_scope_binding: ClassVar[SettingToKeywordBinding]
    measurement_scope_default: ClassVar[CellProfilerMeasurementTargetScope] = (
        CellProfilerMeasurementTargetScope.IMAGE
    )

    @classmethod
    def object_measurement_invocation_kwargs(
        cls,
        runtime_kwargs: RuntimeCallableKwargs,
        *,
        include_image_measurements: bool,
    ) -> RuntimeCallableKwargs:
        """Emit image-scope rows once while measuring every declared object set."""


        parameter_name = cls.measurement_scope_binding.require_parameter_name()
        scope = coerce_cellprofiler_measurement_target_scope(
            runtime_kwargs.get(parameter_name),
            cls.measurement_scope_default,
        )
        if (
            include_image_measurements
            or scope is not CellProfilerMeasurementTargetScope.BOTH
        ):
            return runtime_kwargs
        return {
            **runtime_kwargs,
            parameter_name: CellProfilerMeasurementTargetScope.OBJECT,
        }

    @classmethod
    def declared_setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        """Compose the public measurement-scope behavior binding."""

        return (cls.measurement_scope_binding, *super().declared_setting_bindings())

    @classmethod
    def measurement_scope(
        cls, module: ModuleBlock
    ) -> CellProfilerMeasurementTargetScope:
        """Return the declaration-owned typed scope from the parsed setting."""


        raw_value = optional_setting_value(
            module, cls.measurement_scope_binding.setting_name
        )
        if raw_value is None:
            return cls.measurement_scope_default
        parser = cls.measurement_scope_binding.parse
        if parser is None:
            raise TypeError(
                f"{cls.__name__}.measurement_scope_binding must declare a parser."
            )
        return coerce_cellprofiler_measurement_target_scope(
            parser(raw_value), cls.measurement_scope_default
        )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Declare object inputs only for scopes that measure objects."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        if not cls.measurement_scope(module).measurement_scope_selection.includes(
            MeasurementScope.OBJECT
        ):
            return tuple(
                binding
                for binding in bindings
                if not (
                    binding.require_artifact_plan_type() is ArtifactInputPlan
                    and binding.require_artifact_type() is ObjectLabelsArtifactType
                )
            )
        return bindings

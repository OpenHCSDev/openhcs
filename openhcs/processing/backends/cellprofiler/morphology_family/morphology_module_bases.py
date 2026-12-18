from __future__ import annotations

from collections.abc import Callable

from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.dataset_sources.source_bindings_config import StepSourceBindingsConfig

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    DeclaredObjectsInputOutputBindingsMixin,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_callable_abi import CellProfilerModuleCallableABI
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import ObjectLineageTransformContractModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.object_input_policies import LabelsObjectInputPolicy
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import ObjectLabelDrivenPrimaryImageInputPolicy
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily


class ObjectTransformContractModule(
    DeclaredObjectsInputOutputBindingsMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
):
    """Shared declaration for object modules that emit measurements plus objects."""

    input_objects_setting = SettingNameFamily(
        "Select the input objects",
        aliases=("Select the input object", "Select objects to be masked"),
    )
    output_objects_setting = SettingNameFamily(
        "Name the output objects",
        aliases=("Name the output object", "Name the masked objects"),
    )


class ObjectLineageTransformModule(ObjectLineageTransformContractModule):
    """Shared declaration for object transforms that also emit parent-child lineage."""

    input_objects_setting = SettingNameFamily(
        "Select the input object", aliases=("Select the input objects",)
    )
    output_objects_setting = SettingNameFamily(
        "Name the output object", aliases=("Name the output objects",)
    )


class ZStackFunctionVariantModule(CellProfilerModuleCallableABI):
    """Select the declared volumetric callable for a source Z stack."""

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del module, contract
        function_name = (
            cls.function_variants[0]
            if any(
                axis.is_stack_axis()
                for axis in source_bindings.source_stack_components
            )
            else str(cls.function_name)
        )
        return cls.require_callable(function_name)

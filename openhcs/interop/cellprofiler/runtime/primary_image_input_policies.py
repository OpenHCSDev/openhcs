"""CellProfiler primary-image input policy contracts."""

from __future__ import annotations

from dataclasses import replace
from typing import ClassVar

from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.array_steps.function_runtime import RuntimeCallableKwargs

from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerImageRequest
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding


class InputObjectsDomainBindingMixin:
    """Declare primary_image_domain_input_binding from cls.input_objects_binding."""

    input_objects_binding: ClassVar[SettingToKeywordBinding]

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use the declared input-objects binding as the invocation domain."""
        return cls.input_objects_binding


class ObjectLabelDrivenPrimaryImageInputPolicy:
    """Treat declared images as carriers; object labels define the domain."""

    @classmethod
    def primary_image_inputs(
        cls,
        contract: CallableContract,
        declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        del cls, contract, declared_inputs
        return ()

    @classmethod
    def primary_image_domain_specs(
        cls, domain_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Admit the one scalar label binding that owns this domain."""
        if len(domain_inputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one invocation-domain input, "
                f"got {tuple(spec.ref() for spec in domain_inputs)!r}."
            )
        return domain_inputs

    @classmethod
    def primary_image_domain_value(
        cls, runtime_kwargs: RuntimeCallableKwargs,
    ) -> ObjectLabelValue:
        """Resolve the scalar value through the original binding declaration."""
        binding = cls.primary_image_domain_input_binding()
        return runtime_kwargs[binding.require_runtime_parameter_name()]

    @classmethod
    def invocation_domain_inputs(
        cls,
        contract: CallableContract,
        declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Return the exact object-label input that owns one invocation."""

        del contract
        binding = cls.primary_image_domain_input_binding()
        parameter_name = binding.require_runtime_parameter_name()
        artifact_type = binding.require_artifact_type()
        domain_inputs = tuple(
            artifact_input
            for artifact_input in declared_inputs
            if artifact_input.parameter_name == parameter_name
            and artifact_input.artifact_type is artifact_type
        )
        return cls.primary_image_domain_specs(domain_inputs)

    @classmethod
    def project_invocation_image_request(
        cls,
        *,
        image_request: CellProfilerImageRequest,
        runtime_kwargs: RuntimeCallableKwargs,
    ) -> CellProfilerImageRequest:
        """Use the nominally declared label binding as the invocation image domain."""

        domain_binding = cls.primary_image_domain_input_binding()
        parameter_name = domain_binding.require_runtime_parameter_name()
        if parameter_name not in runtime_kwargs:
            raise ValueError(
                f"{cls.__name__} requires bound object-label parameter "
                f"{parameter_name!r} before invocation image projection."
            )
        labels = cls.primary_image_domain_value(runtime_kwargs)
        if not isinstance(labels, ObjectLabelValue):
            raise TypeError(
                f"{cls.__name__} object-label image domain requires "
                f"ObjectLabelValue, got {type(labels).__name__}."
            )
        return replace(
            image_request,
            payload=labels.measurement_reference_image(),
            source_image_name=None,
            source_aliases=(),
            image_count=1,
            plane_projection=labels.declared_plane_projection(),
        )

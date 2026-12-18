"""Intensity-distribution backends for CellProfiler-compatible processing."""

from __future__ import annotations

from dataclasses import replace
from typing import ClassVar

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedMeasurementFeatureModule
from openhcs.interop.cellprofiler.module_measurement_features import IntensityFeature
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    repeating_setting_blocks,
    setting_name_matches,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.measurements.zernike_descriptors import IntensityZernikeFeatureAuthority
from openhcs.processing.backends.cellprofiler.shared._backend import CellProfilerBackendProvider



from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import _HeatmapRelationCollector, IntensityDistributionBinGroup, IntensityDistributionHeatmapMeasurement, IntensityDistributionHeatmapObjectRelation, IntensityDistributionHeatmapSourceRelation, IntensityDistributionSettingSchema, parse_intensity_distribution_center_choice, parse_intensity_distribution_zernike_mode
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import (
    IntensityDistributionHeatmapGroup,
    IntensityDistributionHeatmapRuntimeOutput,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
)


import logging

from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy
from openhcs.interop.cellprofiler.runtime.object_measurement_missing_value_policies import MissingObjectMeasurementValuePolicy


class MeasureObjectIntensityDistributionModule(
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
    SourceQualifiedMeasurementFeatureModule,
    IntensityZernikeFeatureAuthority,
):
    missing_value_policy = (
        MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT
    )
    module_name = "MeasureObjectIntensityDistribution"
    function_name = "measure_object_intensity_distribution"
    zernike_backend_provider = CellProfilerBackendProvider.LEGACY_FAST
    measurement_category_prefixes = (
        ("radial", "distribution"),
        ("intensity", "distribution"),
    )
    measurement_record_excluded_fields = frozenset(
        {MeasurementRowAxisField.OBJECT_ROW_IDENTITY.value}
    )

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Feature families emitted by MeasureObjectIntensityDistribution."""

        FRACTION_AT_DISTANCE = ("FracAtD", (), (IntensityFeature,))
        MEAN_FRACTION = ("MeanFrac", (), (IntensityFeature,))
        RADIAL_CV = ("RadialCV", (), (IntensityFeature,))

        def source_qualified_name(
            self,
            *,
            source_image_name: str,
        ) -> str:
            return (
                MeasureObjectIntensityDistributionModule.source_qualified_feature_name(
                    self.measurement_row_field_name,
                    source_image_name,
                )
            )

    ignored_settings = ("Hidden",)
    zernike_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Calculate intensity Zernikes?"
    )
    zernike_degree_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Maximum Zernike moment", aliases=("Maximum zernike moment",)
    )
    center_choice_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Object to use as center?"
    )
    wants_scaled_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Scale the bins?"
    )
    bin_count_setting: ClassVar[SettingNameFamily] = SettingNameFamily("Number of bins")
    maximum_radius_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Maximum radius"
    )
    center_objects_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select objects to use as centers"
    )
    heatmap_image_setting = "Image"
    heatmap_object_setting = "Objects to display"
    heatmap_measurement_setting = "Measurement"
    heatmap_colormap_setting = "Color map"
    heatmap_save_setting = "Save display as image?"
    heatmap_output_image_setting = "Output image name"
    heatmap_output_image_binding = SettingToKeywordBinding.output(
        heatmap_output_image_setting,
        ImageArtifactType,
        "heatmap_output_names",
        repeated=True,
    )
    setting_bindings = (
        heatmap_output_image_binding,
        SettingToKeywordBinding(
            zernike_setting,
            "wants_zernikes",
            parse_intensity_distribution_zernike_mode,
        ),
        SettingToKeywordBinding(
            zernike_degree_setting,
            "zernike_degree",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            wants_scaled_setting,
            "wants_scaled",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            bin_count_setting,
            "bin_count",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maximum_radius_setting,
            "maximum_radius",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            center_choice_setting,
            "center_choice",
            parse_intensity_distribution_center_choice,
        ),
        SettingToKeywordBinding(
            center_objects_setting,
            "select_objects_to_use_as_centers",
        ),
    )

    @classmethod
    def bin_groups(
        cls,
        module: ModuleBlock,
    ) -> tuple[IntensityDistributionBinGroup, ...]:
        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.wants_scaled_setting,
        )
        if blocks:
            hidden_counts = setting_values(module, "Hidden")
            schema = IntensityDistributionSettingSchema.imported_module(module)
            if schema is not None and len(blocks) != (
                declared_count := schema.declared_bin_group_count(hidden_counts)
            ):
                raise ValueError(
                    "MeasureObjectIntensityDistribution bin groups do not match "
                    f"their declared count: {len(blocks)} != {declared_count}."
                )
            return tuple(
                IntensityDistributionBinGroup(
                    bin_count=int(
                        float(block_setting_value(block, cls.bin_count_setting))
                    ),
                    wants_scaled=parse_cellprofiler_bool(
                        block_setting_value(block, cls.wants_scaled_setting)
                    ),
                    maximum_radius=int(
                        float(
                            block_setting_value(
                                block,
                                cls.maximum_radius_setting,
                                default="100",
                            )
                        )
                    ),
                )
                for block in blocks
            )
        bin_values = setting_values(module, cls.bin_count_setting)
        if not bin_values:
            return ()
        scaled_values = setting_values(module, cls.wants_scaled_setting)
        radius_values = setting_values(module, cls.maximum_radius_setting)
        if len(bin_values) != 1 or len(scaled_values) > 1 or len(radius_values) > 1:
            raise ValueError(
                "MeasureObjectIntensityDistribution mapping-only settings cannot "
                "represent repeated bin groups."
            )
        return (
            IntensityDistributionBinGroup(
                bin_count=int(float(bin_values[0])),
                wants_scaled=(
                    parse_cellprofiler_bool(scaled_values[0]) if scaled_values else True
                ),
                maximum_radius=(int(float(radius_values[0])) if radius_values else 100),
            ),
        )

    @classmethod
    def heatmap_groups(
        cls,
        module: ModuleBlock,
    ) -> tuple[IntensityDistributionHeatmapGroup, ...]:
        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.heatmap_image_setting,
        )
        hidden_counts = setting_values(module, "Hidden")
        schema = IntensityDistributionSettingSchema.imported_module(module)
        if schema is not None and len(blocks) != (
            declared_count := schema.declared_heatmap_group_count(hidden_counts)
        ):
            raise ValueError(
                "MeasureObjectIntensityDistribution heatmap groups do not match "
                f"their declared count: {len(blocks)} != {declared_count}."
            )
        bin_groups_by_count: dict[int, IntensityDistributionBinGroup] = {}
        for bin_group in cls.bin_groups(module):
            if bin_group.bin_count in bin_groups_by_count:
                raise ValueError(
                    "MeasureObjectIntensityDistribution heatmap selection is "
                    "ambiguous for duplicate bin count "
                    f"{bin_group.bin_count}."
                )
            bin_groups_by_count[bin_group.bin_count] = bin_group
        groups: list[IntensityDistributionHeatmapGroup] = []
        for group_index, block in enumerate(blocks):
            source_name = normalized_symbol_name(
                block_setting_value(block, cls.heatmap_image_setting)
            )
            object_name = normalized_symbol_name(
                block_setting_value(block, cls.heatmap_object_setting)
            )
            output_name = normalized_symbol_name(
                block_setting_value(block, cls.heatmap_output_image_setting)
            )
            if source_name is None or object_name is None or output_name is None:
                raise ValueError(
                    "MeasureObjectIntensityDistribution heatmap group "
                    f"{group_index + 1} requires exact image, object, and output "
                    "names."
                )
            bin_count = int(float(block_setting_value(block, cls.bin_count_setting)))
            try:
                bin_group = bin_groups_by_count[bin_count]
            except KeyError as exc:
                raise ValueError(
                    "MeasureObjectIntensityDistribution heatmap group "
                    f"{group_index + 1} selects undeclared bin count {bin_count}."
                ) from exc
            measurement = coerce_cellprofiler_enum(
                IntensityDistributionHeatmapMeasurement,
                block_setting_value(block, cls.heatmap_measurement_setting),
            )
            groups.append(
                IntensityDistributionHeatmapGroup(
                    source_image_name=source_name,
                    object_name=object_name,
                    intensity_distribution_bin_group=bin_group,
                    measurement=measurement,
                    colormap=block_setting_value(
                        block,
                        cls.heatmap_colormap_setting,
                        default="Default",
                    ),
                    save_display=parse_cellprofiler_bool(
                        block_setting_value(
                            block,
                            cls.heatmap_save_setting,
                            default="No",
                        )
                    ),
                    output_image_name=output_name,
                )
            )
        return tuple(groups)

    @classmethod
    def saved_heatmap_groups(
        cls,
        module: ModuleBlock,
    ) -> tuple[IntensityDistributionHeatmapGroup, ...]:
        return tuple(
            group for group in cls.heatmap_groups(module) if group.save_display
        )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        return tuple(
            binding
            for binding in bindings
            if cls.saved_heatmap_groups(module)
            or binding is not cls.heatmap_output_image_binding
        )

    @classmethod
    def artifact_names_for_binding(cls, module, binding):
        if binding is cls.heatmap_output_image_binding:
            return tuple(
                group.output_image_name for group in cls.saved_heatmap_groups(module)
            )
        return super().artifact_names_for_binding(module, binding)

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
        del invocation_key, step_context, binding
        groups = cls.saved_heatmap_groups(module)
        if (
            output_position >= len(groups)
            or groups[output_position].output_image_name != name
        ):
            raise ValueError(
                "MeasureObjectIntensityDistribution output order does not match "
                f"its saved heatmaps: position={output_position}, name={name!r}, "
                f"groups={groups!r}."
            )
        group = groups[output_position]
        source = artifact_inputs.require_by_name_and_artifact_type(
            group.source_image_name,
            ImageArtifactType,
        )
        objects = artifact_inputs.require_by_name_and_artifact_type(
            group.object_name,
            ObjectLabelsArtifactType,
        )
        return (
            IntensityDistributionHeatmapSourceRelation(
                source=source.ref(),
                bin_count=group.intensity_distribution_bin_group.bin_count,
                wants_scaled=group.intensity_distribution_bin_group.wants_scaled,
                maximum_radius=group.intensity_distribution_bin_group.maximum_radius,
                measurement=group.measurement,
                colormap=group.colormap,
            ),
            IntensityDistributionHeatmapObjectRelation(source=objects.ref()),
        )

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        kwargs.pop(cls.heatmap_output_image_binding.require_parameter_name(), None)
        heatmap_groups = cls.heatmap_groups(module)
        if heatmap_groups:
            kwargs["heatmap_groups"] = heatmap_groups
        return bound.with_replaced_kwargs(kwargs).with_consumed_settings(
            cls.heatmap_image_setting,
            cls.heatmap_object_setting,
            cls.heatmap_measurement_setting,
            cls.heatmap_colormap_setting,
            cls.heatmap_save_setting,
            cls.heatmap_output_image_setting,
        )

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation,
        step_context,
    ) -> tuple[ModuleBlock, ...]:
        """Reconstruct all heatmap rows from the public callable declaration."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        groups = IntensityDistributionHeatmapGroup.coerce_tuple(
            invocation.kwargs_dict.get("heatmap_groups", ())
        )
        return tuple(cls._block_with_heatmap_groups(block, groups) for block in blocks)

    @classmethod
    def _block_with_heatmap_groups(
        cls,
        block: ModuleBlock,
        groups: tuple[IntensityDistributionHeatmapGroup, ...],
    ) -> ModuleBlock:
        records: list[ModuleSetting] = []
        heatmap_rows_started = False
        for record in block.iter_settings():
            if setting_name_matches(record.name, cls.heatmap_image_setting):
                heatmap_rows_started = True
            if heatmap_rows_started or setting_name_matches(record.name, "Hidden"):
                continue
            records.append(record)
        image_count = len(
            cls.artifact_names_for_binding(
                block,
                cls.image_measurement_binding,
            )
        )
        object_count = len(
            cls.artifact_names_for_binding(
                block,
                cls.object_measurement_binding,
            )
        )
        bin_count = len(cls.bin_groups(block))
        if image_count <= 0 or object_count <= 0 or bin_count <= 0:
            raise ValueError(
                "MeasureObjectIntensityDistribution public reconstruction requires "
                "at least one declared image, object, and bin group."
            )
        records[1:1] = (
            IntensityDistributionSettingSchema.REVISION_6.hidden_count_records(
                image_count=image_count,
                object_count=object_count,
                bin_count=bin_count,
                heatmap_count=len(groups),
            )
        )
        for group in groups:
            records.extend(
                (
                    ModuleSetting(cls.heatmap_image_setting, group.source_image_name),
                    ModuleSetting(cls.heatmap_object_setting, group.object_name),
                    ModuleSetting(
                        cls.bin_count_setting.canonical, str(group.intensity_distribution_bin_group.bin_count)
                    ),
                    ModuleSetting(
                        cls.heatmap_measurement_setting,
                        group.measurement.value,
                    ),
                    ModuleSetting(cls.heatmap_colormap_setting, group.colormap),
                    ModuleSetting(
                        cls.heatmap_save_setting,
                        "Yes" if group.save_display else "No",
                    ),
                    ModuleSetting(
                        cls.heatmap_output_image_setting,
                        group.output_image_name,
                    ),
                )
            )
        return replace(
            block,
            setting_records=records,
        )

    @classmethod
    def bind_runtime_inputs(cls, request: RuntimeInputBindingRequest):
        return {
            **super().bind_runtime_inputs(request),
            _IntensityDistributionHeatmapOutputsRuntimeParameter.require_parameter_name(): cls._runtime_heatmap_outputs(
                request
            ),
        }

    @classmethod
    def _runtime_heatmap_outputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> tuple[IntensityDistributionHeatmapRuntimeOutput, ...]:
        inputs = request.declared_inputs
        image_outputs = request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
            ImageArtifactType
        )
        outputs: list[IntensityDistributionHeatmapRuntimeOutput] = []
        for output in image_outputs:
            collector = _HeatmapRelationCollector()
            for relation in output.relations:
                relation.collect_into(collector)
            source_relations = tuple(collector.sources)
            object_relations = tuple(collector.objects)
            if len(source_relations) != 1 or len(object_relations) != 1:
                raise ValueError(
                    "MeasureObjectIntensityDistribution heatmap output requires "
                    "one exact source and object relation, got "
                    f"{source_relations!r} and {object_relations!r}."
                )
            source_relation = source_relations[0]
            source_spec = inputs.by_ref(source_relation.source)
            object_spec = inputs.by_ref(object_relations[0].source)
            if source_spec is None or object_spec is None:
                raise ValueError(
                    "MeasureObjectIntensityDistribution heatmap relation refers "
                    "to an input absent from the compiled contract."
                )
            outputs.append(
                IntensityDistributionHeatmapRuntimeOutput(
                    group=IntensityDistributionHeatmapGroup(
                        source_image_name=source_spec.name,
                        object_name=object_spec.name,
                        intensity_distribution_bin_group=source_relation,
                        measurement=source_relation.measurement,
                        colormap=source_relation.colormap,
                        save_display=True,
                        output_image_name=output.name,
                    ),
                    object_labels=request.label_payload_for(object_spec),
                )
            )
        return tuple(outputs)


logger = logging.getLogger(__name__)











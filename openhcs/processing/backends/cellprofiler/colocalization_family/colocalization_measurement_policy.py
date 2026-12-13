"""Threshold-mask artifact policy and row-projection mixins for MeasureColocalization."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from dataclasses import replace
from types import MappingProxyType
from typing import ClassVar, cast

from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import ArtifactSpecRelation
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.pipeline.function_contracts import resolved_callable_parameter
from arraypipe.steps.function_runtime import RuntimeCallableKwargs

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    BlankObjectGateIgnoredSettingsModule,
    ScopedMeasurementModule,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import (
    SourceQualifiedMeasurementFeatureModule,
)
from openhcs.interop.cellprofiler.module_object_lineage_declarations import (
    PerObjectMeasurementExecutionModule,
)
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.invocation import CellProfilerSourceImagePair
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import (
    CellProfilerMeasurementImage,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    CellProfilerObjectMeasurementRowPolicy,
    ObjectMeasurementInvocation,
    SourcePairObjectMeasurementInvocation,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import (
    CellProfilerOutputRecordRequest,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    optional_setting_value,
    repeating_setting_blocks,
    setting_name_matches,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_batch import (
    ColocalizationCostesThresholdBatch,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationThresholdMaskGroup,
    ColocalizationThresholdMaskRuntimeOutput,
    ColocalizationThresholdMaskSourceRelation,
    _ColocalizationThresholdMaskOutputsRuntimeParameter,
    _ThresholdMaskRelationCollector,
)


class MeasureColocalizationMeasurementRowPolicy(
    CellProfilerObjectMeasurementRowPolicy
):
    """Project image and object results to declared source-pair features."""

    @classmethod
    @abstractmethod
    def _project_source_pair_columnar_rows(
        cls,
        rows: ColumnarRows,
        source_pair: CellProfilerSourceImagePair,
        *,
        metric_kwargs: Mapping[str, object] = MappingProxyType({}),
    ) -> ColumnarRows:
        """Project columnar colocalization fields to exact source-pair names."""

    @classmethod
    def complete_table_measurement_rows(
        cls, request: CellProfilerOutputRecordRequest, rows: ColumnarRows
    ) -> ColumnarRows:
        """Record image results through the same declared source-pair features."""
        func = request.callable_contract.resolve_canonical_raw_callable()
        source_names = request.source.source_aliases
        channel_indexes = tuple(
            int(
                request.kwargs.get(
                    name, resolved_callable_parameter(func, name).default
                )
            )
            for name in ("channel_1", "channel_2")
        )
        first_index, second_index = channel_indexes
        source_pair = CellProfilerSourceImagePair.from_parts(
            first_index=first_index,
            second_index=second_index,
            first_name=source_names[first_index],
            second_name=source_names[second_index],
        )
        return cls._project_source_pair_columnar_rows(
            rows, source_pair, metric_kwargs=request.kwargs
        )

    def invocations(
        self,
        measurement_image: CellProfilerMeasurementImage,
        kwargs: RuntimeCallableKwargs,
    ) -> tuple[ObjectMeasurementInvocation, ...]:
        source_pairs = measurement_image.source_image_pairs()
        if not source_pairs:
            raise ValueError(
                "MeasureColocalization requires one exact declared source-image pair."
            )
        return tuple(
            (
                SourcePairObjectMeasurementInvocation(
                    kwargs={
                        **kwargs,
                        **source_pair.invocation_kwargs(
                            first_channel_kwarg="channel_1",
                            second_channel_kwarg="channel_2",
                        ),
                    },
                    source_pair=source_pair,
                )
                for source_pair in source_pairs
            )
        )

    def project_rows(
        self, rows: ColumnarRows, invocation: ObjectMeasurementInvocation
    ) -> ColumnarRows:
        return self._project_source_pair_columnar_rows(
            rows,
            invocation.require_source_pair("MeasureColocalization row projection"),
            metric_kwargs=invocation.kwargs,
        )

    def table_source_image_name(
        self,
        measurement_images: tuple[CellProfilerMeasurementImage, ...],
        source_image_name: str | None,
    ) -> str | None:
        if not measurement_images:
            return super().table_source_image_name(
                measurement_images,
                source_image_name,
            )
        source_pairs = tuple(
            (
                source_pair
                for measurement_image in measurement_images
                for source_pair in measurement_image.source_image_pairs()
            )
        )
        match source_pairs:
            case (source_pair,):
                return source_pair.source_image_name
            case _:
                return None


class MeasureColocalizationThresholdMaskMixin(
    BlankObjectGateIgnoredSettingsModule,
    NoObjectNameMeasurementRecordMixin,
    MeasureColocalizationMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    SourceQualifiedMeasurementFeatureModule,
    ScopedMeasurementModule,
):
    """Threshold-mask settings, artifact bindings, and runtime Costes batch wiring."""

    threshold_percent_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Set threshold as percentage of maximum intensity for the images"
    )
    channel_thresholds_enabled_setting = "Enable image specific thresholds?"
    channel_threshold_count_setting = "Threshold count"
    channel_threshold_image_setting = "Select the image"
    channel_threshold_percent_setting = (
        "Set threshold as percentage of maximum intensity of selected image"
    )
    save_masks_setting = "Save thresholded mask?"
    save_mask_count_setting = "Save mask count"
    save_mask_source_image_setting = "Which image mask would you like to save"
    save_mask_uses_objects_setting = "Use object for thresholding?"
    save_mask_object_setting = SettingNameFamily(
        "Select an Object for threhsolding",
        aliases=("Select an Object for thresholding",),
    )
    save_mask_output_image_setting = "Name the output image"
    save_mask_output_image_binding = SettingToKeywordBinding.output(
        save_mask_output_image_setting,
        ImageArtifactType,
        "threshold_mask_output_names",
        repeated=True,
    )
    save_mask_object_binding = SettingToKeywordBinding.input(
        save_mask_object_setting,
        ObjectLabelsArtifactType,
        repeated=True,
    )

    @classmethod
    def shared_object_measurement_runtime_kwargs(
        cls, adapter: CellProfilerRuntimeAdapter
    ) -> RuntimeCallableKwargs:
        """Share exact Costes image-pair thresholds across object sets in one step."""
        del cls
        return cast(
            RuntimeCallableKwargs,
            {
                "costes_threshold_batch": adapter.request.context.runtime_step_value(
                    ColocalizationCostesThresholdBatch
                )
            },
        )

    @classmethod
    def _threshold_mask_groups(
        cls,
        module: ModuleBlock,
    ) -> tuple[ColocalizationThresholdMaskGroup, ...]:
        """Parse every active save-mask group from ordered setting records."""

        save_literal = optional_setting_value(module, cls.save_masks_setting)
        if save_literal is None or not parse_cellprofiler_bool(save_literal):
            return ()
        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.save_mask_source_image_setting,
        )
        count_literal = optional_setting_value(module, cls.save_mask_count_setting)
        if count_literal is not None:
            declared_count = int(float(count_literal))
            if len(blocks) != declared_count:
                raise ValueError(
                    "MeasureColocalization save-mask groups do not match their "
                    f"declared count: {len(blocks)} != {declared_count}."
                )
        thresholds = cls._channel_thresholds(module)
        default_threshold = float(
            optional_setting_value(module, cls.threshold_percent_setting) or 15.0
        )
        groups: list[ColocalizationThresholdMaskGroup] = []
        for group_index, block in enumerate(blocks):
            source_name = normalized_symbol_name(
                block_setting_value(block, cls.save_mask_source_image_setting)
            )
            output_name = normalized_symbol_name(
                block_setting_value(block, cls.save_mask_output_image_setting)
            )
            if source_name is None or output_name is None:
                raise ValueError(
                    "MeasureColocalization save-mask group "
                    f"{group_index + 1} requires exact source and output image names."
                )
            uses_objects_literal = block_setting_value(
                block,
                cls.save_mask_uses_objects_setting,
                default="No",
            )
            uses_objects = parse_cellprofiler_bool(uses_objects_literal)
            object_name = (
                normalized_symbol_name(
                    block_setting_value(block, cls.save_mask_object_setting)
                )
                if uses_objects
                else None
            )
            if uses_objects and object_name is None:
                raise ValueError(
                    "MeasureColocalization save-mask group "
                    f"{group_index + 1} enables object thresholding without an "
                    "object name."
                )
            groups.append(
                ColocalizationThresholdMaskGroup(
                    source_image_name=source_name,
                    output_image_name=output_name,
                    threshold_percent=(
                        thresholds[source_name]
                        if source_name in thresholds
                        else default_threshold
                    ),
                    object_name=object_name,
                )
            )
        return tuple(groups)

    @classmethod
    def _channel_thresholds(cls, module: ModuleBlock) -> Mapping[str, float]:
        enabled_literal = optional_setting_value(
            module,
            cls.channel_thresholds_enabled_setting,
        )
        if enabled_literal is None or not parse_cellprofiler_bool(enabled_literal):
            return MappingProxyType({})
        blocks = repeating_setting_blocks(
            module.iter_settings(),
            start_name=cls.channel_threshold_image_setting,
        )
        count_literal = optional_setting_value(
            module,
            cls.channel_threshold_count_setting,
        )
        if count_literal is not None and len(blocks) != int(float(count_literal)):
            raise ValueError(
                "MeasureColocalization channel-threshold groups do not match "
                f"their declared count: {len(blocks)} != {count_literal}."
            )
        thresholds: dict[str, float] = {}
        for block in blocks:
            image_name = normalized_symbol_name(
                block_setting_value(block, cls.channel_threshold_image_setting)
            )
            if image_name is None:
                raise ValueError(
                    "MeasureColocalization channel threshold requires an image name."
                )
            if image_name in thresholds:
                raise ValueError(
                    "MeasureColocalization declares duplicate channel thresholds "
                    f"for {image_name!r}."
                )
            thresholds[image_name] = float(
                block_setting_value(block, cls.channel_threshold_percent_setting)
            )
        return MappingProxyType(thresholds)

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        groups = cls._threshold_mask_groups(module)
        uses_objects = any(
            group.for_group_active_artifact_bindings() for group in groups
        )
        if uses_objects and cls.save_mask_object_binding not in bindings:
            bindings = (*bindings, cls.save_mask_object_binding)
        return tuple(
            binding
            for binding in bindings
            if groups or binding is not cls.save_mask_output_image_binding
            if uses_objects or binding is not cls.save_mask_object_binding
        )

    @classmethod
    def artifact_names_for_binding(cls, module, binding):
        if binding is cls.save_mask_output_image_binding:
            return tuple(
                group.output_image_name for group in cls._threshold_mask_groups(module)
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
        groups = cls._threshold_mask_groups(module)
        if (
            output_position >= len(groups)
            or groups[output_position].output_image_name != name
        ):
            raise ValueError(
                "MeasureColocalization output order does not match its save-mask "
                f"groups: position={output_position}, name={name!r}, groups={groups!r}."
            )
        group = groups[output_position]
        source = artifact_inputs.require_by_name_and_artifact_type(
            group.source_image_name,
            ImageArtifactType,
        )
        object_relation: tuple[ArtifactSpecRelation, ...] = ()
        object_relation = group.for_group_artifact_output_relations(
            artifact_inputs, object_relation
        )
        return (
            ColocalizationThresholdMaskSourceRelation(
                source=source.ref(),
                threshold_percent=group.threshold_percent,
            ),
            *object_relation,
        )

    @classmethod
    def bind_runtime_inputs(cls, request: RuntimeInputBindingRequest):
        return {
            **super().bind_runtime_inputs(request),
            _ColocalizationThresholdMaskOutputsRuntimeParameter.require_parameter_name(): cls._runtime_threshold_mask_outputs(
                request,
                tuple(
                    request.adapter.request.require_callable_contract().artifact_outputs.of_artifact_type(
                        ImageArtifactType
                    )
                ),
            ),
        }

    @classmethod
    def _runtime_threshold_mask_outputs(
        cls,
        request: RuntimeInputBindingRequest,
        image_outputs,
    ) -> tuple[ColocalizationThresholdMaskRuntimeOutput, ...]:
        inputs = request.declared_inputs
        image_inputs = inputs.of_artifact_type(ImageArtifactType)
        channel_index_by_ref = {
            spec.ref(): channel_index for channel_index, spec in enumerate(image_inputs)
        }
        outputs: list[ColocalizationThresholdMaskRuntimeOutput] = []
        for output in image_outputs:
            collector = _ThresholdMaskRelationCollector()
            for relation in output.relations:
                relation.collect_into(collector)
            source_relations = tuple(collector.sources)
            object_relations = tuple(collector.objects)
            if len(source_relations) != 1 or len(object_relations) > 1:
                raise ValueError(
                    "MeasureColocalization threshold-mask output requires one "
                    "source relation and at most one object relation, got "
                    f"{source_relations!r} and {object_relations!r}."
                )
            source_relation = source_relations[0]
            source_spec = inputs.by_ref(source_relation.source)
            if source_spec is None:
                raise ValueError(
                    "MeasureColocalization threshold-mask source is absent from "
                    "the declared inputs."
                )
            try:
                source_channel_index = channel_index_by_ref[source_relation.source]
            except KeyError as exc:
                raise ValueError(
                    "MeasureColocalization threshold-mask source is absent from "
                    f"the declared image inputs: {source_relation.source!r}."
                ) from exc
            object_labels = None
            object_name = None
            if object_relations:
                object_spec = inputs.by_ref(object_relations[0].source)
                if object_spec is None:
                    raise ValueError(
                        "MeasureColocalization threshold-mask object source is "
                        "absent from the declared inputs."
                    )
                object_name = object_spec.name
                object_labels = request.label_payload_for(object_spec)
            outputs.append(
                ColocalizationThresholdMaskRuntimeOutput(
                    group=ColocalizationThresholdMaskGroup(
                        source_image_name=source_spec.name,
                        output_image_name=output.name,
                        threshold_percent=source_relation.threshold_percent,
                        object_name=object_name,
                    ),
                    source_channel_index=source_channel_index,
                    object_labels=object_labels,
                )
            )
        return tuple(outputs)

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        bound = cls._bind_declared_settings(module, binder=binder)
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        kwargs.pop(
            cls.save_mask_output_image_binding.require_parameter_name(),
            None,
        )
        threshold_mask_groups = cls._threshold_mask_groups(module)
        if threshold_mask_groups:
            kwargs["threshold_mask_groups"] = threshold_mask_groups
        bound = BoundModuleSettings(kwargs, unmapped_kwargs).with_consumed_settings(
            cls.channel_thresholds_enabled_setting,
            cls.channel_threshold_count_setting,
            cls.channel_threshold_image_setting,
            cls.channel_threshold_percent_setting,
            cls.save_masks_setting,
            cls.save_mask_count_setting,
            cls.save_mask_source_image_setting,
            cls.save_mask_uses_objects_setting,
            cls.save_mask_object_setting,
            cls.save_mask_output_image_setting,
        )
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=cls.postprocess_bound_settings(module, bound),
        )

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation,
        step_context,
    ) -> tuple[ModuleBlock, ...]:
        """Reconstruct saved-mask rows from the public callable declaration."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        groups = ColocalizationThresholdMaskGroup.coerce_tuple(
            invocation.kwargs_dict.get("threshold_mask_groups", ())
        )
        reconstructed = tuple(
            cls._block_with_threshold_mask_groups(block, groups) for block in blocks
        )
        return reconstructed

    @classmethod
    def _block_with_threshold_mask_groups(
        cls,
        block: ModuleBlock,
        groups: tuple[ColocalizationThresholdMaskGroup, ...],
    ) -> ModuleBlock:
        owned_settings = (
            cls.channel_thresholds_enabled_setting,
            cls.channel_threshold_count_setting,
            cls.channel_threshold_image_setting,
            cls.channel_threshold_percent_setting,
            cls.save_masks_setting,
            cls.save_mask_count_setting,
            cls.save_mask_source_image_setting,
            cls.save_mask_uses_objects_setting,
            cls.save_mask_object_setting,
            cls.save_mask_output_image_setting,
        )
        records = [
            record
            for record in block.iter_settings()
            if not any(
                setting_name_matches(record.name, setting) for setting in owned_settings
            )
        ]
        unique_thresholds: dict[str, float] = {}
        for group in groups:
            previous = unique_thresholds.get(group.source_image_name)
            if previous is not None and previous != group.threshold_percent:
                raise ValueError(
                    "MeasureColocalization public mask groups declare conflicting "
                    f"thresholds for {group.source_image_name!r}."
                )
            unique_thresholds[group.source_image_name] = group.threshold_percent
        records.extend(
            (
                ModuleSetting(
                    cls.channel_thresholds_enabled_setting,
                    "Yes" if unique_thresholds else "No",
                ),
                ModuleSetting(
                    cls.channel_threshold_count_setting,
                    str(len(unique_thresholds)),
                ),
            )
        )
        for source_name, threshold_percent in unique_thresholds.items():
            records.extend(
                (
                    ModuleSetting(cls.channel_threshold_image_setting, source_name),
                    ModuleSetting(
                        cls.channel_threshold_percent_setting,
                        str(threshold_percent),
                    ),
                )
            )
        records.extend(
            (
                ModuleSetting(cls.save_masks_setting, "Yes" if groups else "No"),
                ModuleSetting(cls.save_mask_count_setting, str(len(groups))),
            )
        )
        for group in groups:
            records.extend(
                (
                    ModuleSetting(
                        cls.save_mask_source_image_setting,
                        group.source_image_name,
                    ),
                    ModuleSetting(
                        cls.save_mask_uses_objects_setting,
                        group.uses_objects_setting_value(),
                    ),
                    *group.object_setting_records(
                        cls.save_mask_object_setting.canonical
                    ),
                    ModuleSetting(
                        cls.save_mask_output_image_setting,
                        group.output_image_name,
                    ),
                )
            )
        return replace(
            block,
            setting_records=records,
        )

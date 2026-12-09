"""Intensity-distribution backends for CellProfiler-compatible processing."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from types import MappingProxyType
from typing import ClassVar

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
    RuntimeMeasurementIndexedDescriptorDeclaration,
)
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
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
from openhcs.interop.cellprofiler.runtime.object_measurement_row_completion import (
    MissingObjectMeasurementValueRequest,
    MissingObjectMeasurementValueStrategy,
)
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
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_backend import (
    RadialDistributionBackendStrategy,
    radial_distribution_backend,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.measurements.zernike_descriptors import (
    IntensityZernikeFeatureAuthority,
    SourceImageNameSliceIndexMixin,
)
from openhcs.processing.backends.cellprofiler.shared._backend import CellProfilerBackendProvider



from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import (
    IndexedRadialDistributionFeature,
    IntensityDistributionBinGroup,
    IntensityDistributionHeatmapMeasurement,
    IntensityDistributionHeatmapObjectRelation,
    IntensityDistributionHeatmapSourceRelation,
    IntensityDistributionSettingSchema,
    MeasureObjectIntensityDistributionObjectMeasurementRowPolicy,
    parse_intensity_distribution_center_choice,
    parse_intensity_distribution_zernike_mode,
)
from openhcs.core.callable.object_label_execution_modes import SliceAlignedLabels
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_distribution_module import (
    BinCountWantsScaledMixin,
    CenterChoice,
    IntensityDistributionHeatmapGroup,
    IntensityDistributionHeatmapRuntimeOutput,
    RadialDistributionArrays,
    ZernikeMode,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
)
from openhcs.core.payload.field_spec import FieldSpec


from dataclasses import dataclass
import logging
import time
from types import MappingProxyType

from openhcs.processing.backends.cellprofiler.measurements.zernike import IntensityZernikeMeasurementRowsRequest
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
)
import numpy as np

from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import (object_label_input_execution_mode, runtime_bound_parameters, special_inputs)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from openhcs.core.payload.runtime_image_values import (
    ImagePayloadMetadata,
    project_image_mask_to_data_domain,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
)
from openhcs.core.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    dense_object_label_id_domain,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_image_values import ImagePayload


class RadialDistributionFeatureDeclaration(
    RuntimeMeasurementIndexedDescriptorDeclaration
):
    """Radial bin suffix ownership shared by production columns and lookup."""

    declaration_key = "cellprofiler_radial_distribution_bin"

    @classmethod
    def from_feature_name(
        cls, feature_name: str
    ) -> IndexedRadialDistributionFeature | None:
        tokens = tuple(normalize_runtime_identifier(feature_name).split("_"))
        suffix_width = cls.bin_suffix_width(tokens)
        if suffix_width is None:
            return None
        source_end = len(tokens) - suffix_width
        for feature in MeasureObjectIntensityDistributionModule.MeasurementFeature:
            prefix = tuple(
                normalize_runtime_identifier(
                    feature.source_qualified_name(source_image_name="")
                ).split("_")
            )
            if source_end <= len(prefix) or tokens[: len(prefix)] != prefix:
                continue
            return IndexedRadialDistributionFeature(
                feature=feature,
                source_image_name="_".join(tokens[len(prefix) : source_end]),
                bin_index=int(tokens[-suffix_width]),
                bin_count=int(tokens[-1]),
            )
        return None

    @classmethod
    def feature_name(cls, identity: object) -> str:
        if not isinstance(identity, IndexedRadialDistributionFeature):
            raise TypeError(
                "Radial feature rendering requires IndexedRadialDistributionFeature."
            )
        return CELLPROFILER_MEASUREMENT_DIALECT.projected_feature_name(
            identity.feature.source_qualified_name(
                source_image_name=identity.source_image_name
            ),
            (
                (MeasurementRowAxisField.BIN_INDEX.value, identity.bin_index),
                (MeasurementRowAxisField.BIN_COUNT.value, identity.bin_count),
            ),
        )

    @classmethod
    def indexed_suffix_token_width(cls, feature_tokens: tuple[str, ...]) -> int | None:
        if cls.from_feature_name("_".join(feature_tokens)) is None:
            return None
        return cls.bin_suffix_width(feature_tokens)

    @staticmethod
    def bin_suffix_width(feature_tokens: tuple[str, ...]) -> int | None:
        qualifier = next(
            qualifier
            for qualifier in CELLPROFILER_MEASUREMENT_DIALECT.row_qualifiers
            if qualifier.field_names
            == (
                MeasurementRowAxisField.BIN_INDEX.value,
                MeasurementRowAxisField.BIN_COUNT.value,
            )
        )
        return qualifier.suffix_token_width(feature_tokens, len(feature_tokens))


class MeasureObjectIntensityDistributionModule(
    MeasureObjectIntensityDistributionObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
    SourceQualifiedMeasurementFeatureModule,
    IntensityZernikeFeatureAuthority,
):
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


@dataclass(slots=True, kw_only=True)
class ObjectIntensityDistributionMeasurementColumnarRows(
    SourceImageNameSliceIndexMixin,
    ObjectMeasurementColumnarRows,
):
    """Columnar radial intensity-distribution rows."""

    object_row_identity = MeasurementObjectRowIdentity.LABEL_ID

    radial_arrays: RadialDistributionArrays
    object_ids: tuple[int, ...]
    bin_count: int
    _columns: Mapping[str, np.ndarray] = field(init=False, repr=False, compare=False)

    @classmethod
    def empty(
        cls,
        *,
        source_image_name: str,
        slice_index: int | None = None,
    ) -> ObjectIntensityDistributionMeasurementColumnarRows:
        return cls(
            radial_arrays=RadialDistributionArrays.empty(
                bin_count=0, wants_scaled=True
            ),
            object_ids=(),
            source_image_name=source_image_name,
            bin_count=0,
            slice_index=slice_index,
        )

    def __post_init__(self) -> None:
        object_ids = np.asarray(
            tuple((int(object_id) for object_id in self.object_ids)), dtype=np.int64
        )
        field_columns: list[tuple[FieldSpec, np.ndarray]] = [
            (FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int), object_ids),
            (
                FieldSpec(MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, str),
                np.full(object_ids.size, self.source_image_name, dtype=object),
            ),
        ]
        object_has_pixels_by_index = self.radial_arrays.object_has_pixels
        fraction_at_distance = self.radial_arrays.fraction_at_distance
        mean_pixel_fraction = self.radial_arrays.mean_pixel_fraction
        radial_cv_by_bin = self.radial_arrays.radial_cv_by_bin
        radial_cv_missing_values = RadialCVMissingValueAuthority.values(
            object_ids,
            object_has_pixels_by_index,
        )
        source_indices = object_ids - 1
        valid_objects = (source_indices >= 0) & (
            source_indices < object_has_pixels_by_index.size
        )
        valid_positions = np.flatnonzero(valid_objects)
        valid_objects[valid_positions] = object_has_pixels_by_index[
            source_indices[valid_positions]
        ]
        measured_positions = np.flatnonzero(valid_objects)
        measured_indices = source_indices[measured_positions]
        for bin_idx in range(self.radial_arrays.n_bins):
            bin_index = bin_idx + 1
            radial_cv = radial_cv_by_bin[bin_idx]
            fraction_values = np.full(object_ids.size, np.nan, dtype=np.float64)
            mean_values = np.full(object_ids.size, np.nan, dtype=np.float64)
            cv_values = np.asarray(
                [radial_cv_missing_values[int(label)] for label in object_ids],
                dtype=np.float64,
            )
            fraction_values[measured_positions] = fraction_at_distance[
                measured_indices, bin_idx
            ]
            mean_values[measured_positions] = mean_pixel_fraction[
                measured_indices, bin_idx
            ]
            measured_cv = np.asarray(radial_cv[measured_indices], dtype=np.float64)
            cv_values[measured_positions] = np.where(
                np.isfinite(measured_cv), measured_cv, 0.0
            )
            for feature, feature_values in (
                (
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.FRACTION_AT_DISTANCE,
                    fraction_values,
                ),
                (
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.MEAN_FRACTION,
                    mean_values,
                ),
                (
                    MeasureObjectIntensityDistributionModule.MeasurementFeature.RADIAL_CV,
                    cv_values,
                ),
            ):
                field_columns.append(
                    (
                        FieldSpec(
                            RadialDistributionFeatureDeclaration.feature_name(
                                IndexedRadialDistributionFeature(
                                    feature=feature,
                                    source_image_name=self.source_image_name,
                                    bin_index=bin_index,
                                    bin_count=self.bin_count,
                                )
                            ),
                            float,
                        ),
                        feature_values,
                    )
                )
        if self.slice_index is not None:
            field_columns.append(
                (
                    FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                    np.full(object_ids.size, int(self.slice_index), dtype=np.int32),
                )
            )
        self._fields = tuple(field_spec for field_spec, _values in field_columns)
        self._columns = MappingProxyType(
            {field_spec.name: values for field_spec, values in field_columns}
        )
        self.validate_fields()


@dataclass(frozen=True)
class DeclaredRadialDistributionObjectRow:
    """Array row for a declared object ID, including absent measured objects."""

    object_label: int
    measured_object_count: int

    @property
    def array_index(self) -> int | None:
        index = int(self.object_label) - 1
        if index < 0 or index >= int(self.measured_object_count):
            return None
        return index


class RadialCVMissingValueAuthority:
    """CellProfiler missing-row values for RadialCV over a dense object domain."""

    @classmethod
    def values(
        cls,
        object_ids: np.ndarray,
        object_has_pixels_by_index: np.ndarray,
    ) -> Mapping[int, float]:
        measured_positive_extent = cls.measured_positive_extent(
            object_ids,
            object_has_pixels_by_index,
        )
        strategy = MissingObjectMeasurementValueStrategy.for_enum_member(
            MeasureObjectIntensityDistributionModule.missing_value_policy
        )
        return {
            int(object_id): strategy.missing_value(
                MissingObjectMeasurementValueRequest(
                    object_id=int(object_id),
                    label_payload=(),
                    field_name=(
                        MeasureObjectIntensityDistributionModule.MeasurementFeature.RADIAL_CV.value
                    ),
                    positive_label_extent=measured_positive_extent,
                )
            )
            for object_id in object_ids
        }

    @staticmethod
    def measured_positive_extent(
        object_ids: np.ndarray,
        object_has_pixels_by_index: np.ndarray,
    ) -> int:
        measured_ids: list[int] = []
        for object_id in object_ids:
            object_row = DeclaredRadialDistributionObjectRow(
                int(object_id),
                object_has_pixels_by_index.size,
            )
            obj_idx = object_row.array_index
            if obj_idx is not None and bool(object_has_pixels_by_index[obj_idx]):
                measured_ids.append(int(object_id))
        if not measured_ids:
            return 0
        return max(measured_ids)


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class IntensityDistributionProfiler:
    """Bound profiler for object intensity-distribution measurement phases."""

    function_name: str

    def record(self, label: str, started_at: float, **fields: object) -> None:
        runtime_profiler.log(
            label,
            time.perf_counter() - started_at,
            function=self.function_name,
            **fields,
        )

    def record_rows(self, label: str, started_at: float, row_count: int) -> None:
        self.record(label, started_at, rows=row_count)


@dataclass(frozen=True, kw_only=True)
class ImageLabelsMixin:
    """Shared image, labels, slice_index declarations."""

    __slots__ = ()

    image: np.ndarray
    labels: np.ndarray
    slice_index: int


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionSliceInput(ImageLabelsMixin):
    """One aligned 2D image/label slice."""

    image_mask: np.ndarray | None
    object_domain: tuple[int, ...]

    @classmethod
    def from_aligned_arrays(
        cls,
        *,
        image: np.ndarray,
        image_mask: np.ndarray | None = None,
        labels: ObjectLabelValue,
        slice_index: int,
        object_domain: tuple[int, ...] | None = None,
    ) -> IntensityDistributionSliceInput:
        image_array = np.asarray(image)
        label_array = np.asarray(object_label_dense_array(labels, dtype=np.int32))
        if image_array.ndim != 2 or label_array.ndim != 2:
            raise ValueError(
                "MeasureObjectIntensityDistribution requires image and labels "
                "already projected to one 2-D plane; got image "
                f"{image_array.shape!r} and labels {label_array.shape!r}."
            )
        if image_array.shape != label_array.shape:
            raise ValueError(
                "MeasureObjectIntensityDistribution image and projected labels "
                f"must share a shape; got image {image_array.shape!r} and labels "
                f"{label_array.shape!r}."
            )
        return cls(
            image=image_array,
            image_mask=image_mask,
            labels=label_array,
            slice_index=slice_index,
            object_domain=(
                intensity_distribution_object_domain(labels)
                if object_domain is None
                else object_domain
            ),
        )

    @property
    def radial_labels(self) -> np.ndarray:
        if self.image_mask is None:
            return self.labels
        mask = project_image_mask_to_data_domain(self.image_mask, self.labels)
        if mask is None:
            raise ValueError(
                "MeasureObjectIntensityDistribution image mask cannot be "
                f"projected into label domain; got mask {np.shape(self.image_mask)!r} "
                f"for labels {self.labels.shape!r}."
            )
        return np.where(np.asarray(mask, dtype=bool), self.labels, 0).astype(
            np.int32,
            copy=False,
        )


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionMeasurementRequest(BinCountWantsScaledMixin):
    """Executable intensity-distribution request for one aligned slice."""

    slice_input: IntensityDistributionSliceInput
    source_image_name: str
    wants_zernikes: ZernikeMode
    zernike_degree: int
    radial_backend: RadialDistributionBackendStrategy
    zernike_backend_provider: BackendProviderInput
    profiler: IntensityDistributionProfiler

    def rows(self) -> ColumnarRows:
        labels_2d = self.slice_input.radial_labels
        object_ids = self.slice_input.object_domain
        if not object_ids:
            return ObjectIntensityDistributionMeasurementColumnarRows.empty(
                source_image_name=self.source_image_name,
                slice_index=self.slice_input.slice_index,
            )
        phase_started_at = time.perf_counter()
        radial_arrays = self.radial_backend.measure_self_centered(
            self.slice_input.image,
            labels_2d,
            bin_count=self.bin_count,
            wants_scaled=self.wants_scaled,
            maximum_radius=self.maximum_radius,
        )
        self.profiler.record(
            "idist_radial_backend",
            phase_started_at,
            nobjects=len(object_ids),
            bins=radial_arrays.n_bins,
        )
        phase_started_at = time.perf_counter()
        measurements = ObjectIntensityDistributionMeasurementColumnarRows(
            radial_arrays=radial_arrays,
            object_ids=object_ids,
            source_image_name=self.source_image_name,
            bin_count=self.bin_count,
            slice_index=self.slice_input.slice_index,
        )
        self.profiler.record_rows(
            "idist_radial_rows", phase_started_at, len(measurements)
        )
        if self.wants_zernikes != ZernikeMode.NONE:
            phase_started_at = time.perf_counter()
            zernike_measurements = IntensityZernikeMeasurementRowsRequest(
                image=self.slice_input.image,
                labels=self.slice_input.labels,
                image_mask=self.slice_input.image_mask,
                max_order=self.zernike_degree,
                object_ids=object_ids,
                source_image_name=self.source_image_name,
                include_phase=self.wants_zernikes == ZernikeMode.MAGNITUDES_AND_PHASE,
                slice_index=self.slice_input.slice_index,
                row_identity=MeasurementObjectRowIdentity.LABEL_ID,
                backend_provider=self.zernike_backend_provider,
            ).rows()
            measurements = MeasurementProjectedColumnarRows(
                MappingProxyType(
                    {**measurements.columns, **zernike_measurements.columns}
                ),
                fields=FieldSpec.merge_exact(
                    (measurements.fields, zernike_measurements.fields)
                ),
                declared_object_measurement_domain_covered=True,
                object_row_identity=MeasurementObjectRowIdentity.LABEL_ID,
            )
            self.profiler.record_rows(
                "idist_zernike_rows", phase_started_at, len(measurements)
            )
        return measurements


@numpy(contract=Pure2DContract)
@special_inputs("labels")
@object_label_input_execution_mode(SliceAlignedLabels)
@runtime_bound_parameters(
    SliceIndexRuntimeParameter,
    _IntensityDistributionHeatmapOutputsRuntimeParameter,
)
def measure_object_intensity_distribution(
    image: ImagePayload,
    labels: ObjectLabelValue,
    bin_count: int = 4,
    wants_scaled: bool = True,
    maximum_radius: int = 100,
    wants_zernikes: ZernikeMode = ZernikeMode.NONE,
    zernike_degree: int = 9,
    center_choice: CenterChoice = CenterChoice.SELF,
    radial_distribution_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    zernike_backend_provider: BackendProviderInput = (
        MeasureObjectIntensityDistributionModule.zernike_backend_provider
    ),
    slice_index: int | None = None,
    heatmap_groups: tuple[IntensityDistributionHeatmapGroup, ...] = (),
    heatmap_outputs: tuple[IntensityDistributionHeatmapRuntimeOutput, ...] = (),
) -> tuple[np.ndarray | AlignedImageStack, ColumnarRows]:
    """Measure CellProfiler-compatible object intensity distribution rows.

    Args:
        labels: Object-label plane defining the regions for radial-distribution
            and Zernike measurements.
        heatmap_groups: Ordered heatmap declarations selecting the source image,
            object set, radial bin or measurement, colormap, and output name for
            each retained heatmap.
    """
    total_started_at = time.perf_counter()
    profiler = IntensityDistributionProfiler(
        function_name="measure_object_intensity_distribution"
    )
    del center_choice
    source_image_names = image.metadata.source_image_names
    if len(source_image_names) != 1:
        raise ValueError(
            "MeasureObjectIntensityDistribution requires exactly one declared "
            f"source image name, got {source_image_names!r}."
        )
    source_image_name = source_image_names[0]
    radial_backend = radial_distribution_backend(
        backend_provider=radial_distribution_backend_provider
    )
    image_array = np.asarray(image.data)
    image_mask = image.mask
    projected_mask = image.mask_for_data(image_array)
    if image_mask is not None and projected_mask is None:
        raise ValueError(
            "MeasureObjectIntensityDistribution image mask must already match "
            f"the projected image domain; got mask {np.shape(image_mask)!r} for "
            f"image {image_array.shape!r}."
        )
    slice_input = IntensityDistributionSliceInput.from_aligned_arrays(
        image=image_array,
        image_mask=(
            None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
        ),
        labels=labels,
        slice_index=0 if slice_index is None else int(slice_index),
    )
    measurements = IntensityDistributionMeasurementRequest(
        slice_input=slice_input,
        source_image_name=source_image_name,
        bin_count=bin_count,
        wants_scaled=wants_scaled,
        maximum_radius=maximum_radius,
        wants_zernikes=wants_zernikes,
        zernike_degree=zernike_degree,
        radial_backend=radial_backend,
        zernike_backend_provider=zernike_backend_provider,
        profiler=profiler,
    ).rows()
    profiler.record_rows("idist_total", total_started_at, len(measurements))
    active_heatmap_groups = tuple(
        group for group in heatmap_groups if group.save_display
    )
    runtime_heatmap_groups = tuple(output.group for output in heatmap_outputs)
    if active_heatmap_groups != runtime_heatmap_groups:
        raise ValueError(
            "MeasureObjectIntensityDistribution runtime heatmaps do not match "
            "the public saved-heatmap groups: "
            f"{runtime_heatmap_groups!r} != {active_heatmap_groups!r}."
        )
    output = (
        pack_aligned_image_outputs(
            tuple(
                _intensity_distribution_heatmap(
                    image,
                    request,
                    radial_backend=radial_backend,
                )
                for request in heatmap_outputs
            )
        )
        if heatmap_outputs
        else image
    )
    return (output, measurements)


def _intensity_distribution_heatmap(
    image: RuntimeArrayData,
    request: IntensityDistributionHeatmapRuntimeOutput,
    *,
    radial_backend: RadialDistributionBackendStrategy,
) -> RuntimeArrayData:
    """Render one CellProfiler radial-distribution heatmap."""

    group = request.group
    source_names = image.metadata.source_image_names
    if source_names != (group.source_image_name,):
        raise ValueError(
            "MeasureObjectIntensityDistribution heatmap source does not match "
            f"the active image payload: {group.source_image_name!r} not in "
            f"{source_names!r}."
        )
    image_array = np.asarray(image.data)
    image_mask = image.mask
    projected_mask = image.mask_for_data(image_array)
    if image_mask is not None and projected_mask is None:
        raise ValueError(
            "MeasureObjectIntensityDistribution heatmap image mask must match "
            f"the source image domain: {np.shape(image_mask)!r} for "
            f"{image_array.shape!r}."
        )
    slice_input = IntensityDistributionSliceInput.from_aligned_arrays(
        image=image_array,
        image_mask=(
            None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
        ),
        labels=request.object_labels,
        slice_index=0,
    )
    labels = slice_input.radial_labels
    radial_arrays = radial_backend.measure_self_centered(
        slice_input.image,
        labels,
        bin_count=group.intensity_distribution_bin_group.bin_count,
        wants_scaled=group.intensity_distribution_bin_group.wants_scaled,
        maximum_radius=group.intensity_distribution_bin_group.maximum_radius,
    )
    heatmap = np.zeros(labels.shape, dtype=float)
    if labels.size and int(labels.max()) > 0:
        geometry = radial_backend.label_geometry(labels)
        center_fields = geometry.center_fields
        valid = (labels > 0) & (center_fields.center_labels > 0)
        normalized_distance = np.zeros(labels.shape, dtype=float)
        if group.intensity_distribution_bin_group.wants_scaled:
            total_distance = center_fields.d_from_center + geometry.d_to_edge
            normalized_distance[valid] = center_fields.d_from_center[valid] / (
                total_distance[valid] + 0.001
            )
        else:
            normalized_distance[valid] = (
                center_fields.d_from_center[valid] / group.intensity_distribution_bin_group.maximum_radius
            )
        bin_indices = (normalized_distance * group.intensity_distribution_bin_group.bin_count).astype(int)
        bin_indices[bin_indices > group.intensity_distribution_bin_group.bin_count] = group.intensity_distribution_bin_group.bin_count
        object_indices = labels - 1
        renderable = (
            valid
            & (object_indices >= 0)
            & (object_indices < radial_arrays.object_has_pixels.size)
            & (bin_indices >= 0)
            & (bin_indices < radial_arrays.n_bins)
        )
        rows, columns = np.nonzero(renderable)
        object_values = object_indices[rows, columns]
        bin_values = bin_indices[rows, columns]
        values = group.measurement.extract_values(
            radial_arrays, object_values, bin_values
        )
        heatmap[rows, columns] = values
    colormap_name = group.colormap
    if colormap_name == "gray":
        return image.with_pixels(heatmap,
            metadata=image.metadata.without_axis(ColourAxis),)
    if colormap_name == "Default":
        colormap_name = "viridis"
    import matplotlib
    from matplotlib.cm import ScalarMappable

    rgb = ScalarMappable(cmap=matplotlib.colormaps[colormap_name]).to_rgba(heatmap)[
        :, :, :3
    ]
    rgb[labels == 0] = 0
    return image.with_pixels(rgb,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)


def intensity_distribution_object_domain(labels: object) -> tuple[int, ...]:
    """Return the object domain for CP intensity-distribution rows."""
    return dense_object_label_id_domain(labels)


def _prepare_measure_object_intensity_distribution() -> None:
    """Compile radial-distribution and intensity-Zernike kernels before execution."""
    image = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32).reshape((64, 64))
    labels = np.zeros((64, 64), dtype=np.int32)
    labels[8:24, 8:24] = 1
    labels[32:56, 32:56] = 2
    measure_object_intensity_distribution.__wrapped__(
        ImagePayloadMetadata(source_image_names=("prepare_image",)).attach_to(image),
        ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=labels),
            domain=ObjectLabelDomain(declared_object_ids=(1, 2)),
        ),
        bin_count=4,
        wants_scaled=True,
        maximum_radius=100,
        wants_zernikes=ZernikeMode.MAGNITUDES_AND_PHASE,
        zernike_degree=9,
    )


measure_object_intensity_distribution.__openhcs_prepare__ = (
    _prepare_measure_object_intensity_distribution
)











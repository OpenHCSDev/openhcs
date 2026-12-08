from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from enum import Enum
from types import MappingProxyType
from typing import ClassVar

import numpy as np
from metaclass_registry.strategies import enum_member_with_payload

from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.artifacts.relations import (
    ImageOutputObjectRelation,
    ImageOutputSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.measurements.measurement_row_materialization import ObjectMeasurementColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
    RuntimeMeasurementIndexedDescriptorDeclaration,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_plane_projection import RuntimeSliceIndexedValue
from openhcs.core.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
    PerObjectMeasurementExecutionModule,
    SourceQualifiedMeasurementFeatureModule,
)
from openhcs.interop.cellprofiler.module_measurement_features import IntensityFeature
from openhcs.interop.cellprofiler.module_settings import BoundModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.runtime.object_measurement_row_completion import (
    MissingObjectMeasurementValuePolicy,
    MissingObjectMeasurementValueRequest,
    MissingObjectMeasurementValueStrategy,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
    DenseColumnarObjectMeasurementRowsMixin,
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
from openhcs.processing.backends.cellprofiler.measurements.zernike import (
    IntensityZernikeFeatureAuthority,
    SourceImageNameSliceIndexMixin,
)
from openhcs.processing.backends.cellprofiler.shared._backend import CellProfilerBackendProvider


class IntensityDistributionHeatmapMeasurement(Enum):
    """CellProfiler heatmap value families."""

    FRACTION_AT_DISTANCE = "Fraction at Distance"
    MEAN_FRACTION = "Mean Fraction"
    RADIAL_CV = "Radial CV"

    def extract_values(self, radial_arrays, object_values, bin_values):
        if self is IntensityDistributionHeatmapMeasurement.FRACTION_AT_DISTANCE:
            return radial_arrays.fraction_at_distance[object_values, bin_values]
        if self is IntensityDistributionHeatmapMeasurement.MEAN_FRACTION:
            return radial_arrays.mean_pixel_fraction[object_values, bin_values]
        if self is IntensityDistributionHeatmapMeasurement.RADIAL_CV:
            return radial_arrays.radial_cv_by_bin[bin_values, object_values]
        raise ValueError(
            "Unsupported intensity-distribution heatmap measurement "
            f"{self!r}."
        )


@dataclass(frozen=True, kw_only=True)
class BinCountWantsScaledMixin:
    """Shared bin_count, wants_scaled, maximum_radius declarations."""

    bin_count: int
    wants_scaled: bool
    maximum_radius: int


@dataclass(frozen=True, kw_only=True)
class IntensityDistributionBinGroup(BinCountWantsScaledMixin):
    """One radial bin configuration selected by heatmap rows."""


@dataclass(frozen=True)
class IntensityDistributionHeatmapGroup:
    """One serialized heatmap group, including its conditional image output."""

    source_image_name: str
    object_name: str
    intensity_distribution_bin_group: IntensityDistributionBinGroup
    measurement: IntensityDistributionHeatmapMeasurement
    colormap: str
    save_display: bool
    output_image_name: str

    def __post_init__(self) -> None:
        for field_name, value in (
            ("source_image_name", self.source_image_name),
            ("object_name", self.object_name),
            ("output_image_name", self.output_image_name),
        ):
            if not value.strip() or value != value.strip():
                raise ValueError(
                    f"IntensityDistributionHeatmapGroup.{field_name} must be a "
                    "normalized non-empty string."
                )
        if self.intensity_distribution_bin_group.bin_count <= 0:
            raise ValueError(
                "Intensity-distribution heatmap bin_count must be positive."
            )

    @classmethod
    def coerce_tuple(cls, raw: object) -> tuple[IntensityDistributionHeatmapGroup, ...]:
        """Validate a sequence of serialized heatmap groups."""
        if not isinstance(raw, (tuple, list)) or any(
            not isinstance(group, cls) for group in raw
        ):
            raise TypeError(
                "MeasureObjectIntensityDistribution heatmap_groups must contain "
                "only IntensityDistributionHeatmapGroup values."
            )
        return tuple(raw)


class IntensityDistributionSettingSchema(Enum):
    """Exact repeating-group count layout for one CellProfiler revision."""

    def __new__(
        cls,
        revision: int,
        bin_group_count_index: int,
        heatmap_group_count_index: int,
        records_image_group_count: bool,
    ) -> IntensityDistributionSettingSchema:
        member = object.__new__(cls)
        member._value_ = revision
        member.bin_group_count_index = bin_group_count_index
        member.heatmap_group_count_index = heatmap_group_count_index
        member.records_image_group_count = records_image_group_count
        return member

    REVISION_5 = (5, 2, 3, True)
    REVISION_6 = (6, 1, 2, False)

    @classmethod
    def imported_module(
        cls, module: ModuleBlock
    ) -> IntensityDistributionSettingSchema | None:
        """Return the exact serialized schema for an imported module."""
        revision = module.variable_revision_number
        return None if revision is None else cls(revision)

    def declared_bin_group_count(self, hidden_counts: tuple[str, ...]) -> int:
        return int(float(hidden_counts[self.bin_group_count_index]))

    def declared_heatmap_group_count(self, hidden_counts: tuple[str, ...]) -> int:
        return int(float(hidden_counts[self.heatmap_group_count_index]))

    def hidden_count_records(
        self,
        *,
        image_count: int,
        object_count: int,
        bin_count: int,
        heatmap_count: int,
    ) -> tuple[ModuleSetting, ...]:
        counts = (
            (image_count, object_count, bin_count, heatmap_count)
            if self.records_image_group_count
            else (object_count, bin_count, heatmap_count)
        )
        return tuple(ModuleSetting("Hidden", str(count)) for count in counts)


@dataclass(frozen=True)
class IntensityDistributionHeatmapSourceRelation(
    IntensityDistributionBinGroup,
    ImageOutputSourceRelation,
):
    """Declare the exact source and rendering semantics for one heatmap."""

    relation_key: ClassVar[str] = "intensity_distribution_heatmap_source"

    measurement: IntensityDistributionHeatmapMeasurement
    colormap: str


class IntensityDistributionHeatmapObjectRelation(ImageOutputObjectRelation):
    """Declare the exact object-label domain rendered by one heatmap."""

    relation_key: ClassVar[str] = "intensity_distribution_heatmap_object"


@dataclass(slots=True)
class _HeatmapRelationCollector:
    sources: list[IntensityDistributionHeatmapSourceRelation] = field(default_factory=list)
    objects: list[IntensityDistributionHeatmapObjectRelation] = field(default_factory=list)


@dataclass(frozen=True)
class IntensityDistributionHeatmapRuntimeOutput(RuntimeSliceIndexedValue):
    """Runtime heatmap request in compiled image-output order."""

    group: IntensityDistributionHeatmapGroup
    object_labels: ObjectLabelValue

    def project_runtime_slice(
        self, slice_index: int
    ) -> IntensityDistributionHeatmapRuntimeOutput:
        """Project the heatmap object-label domain through its declared axis."""
        return replace(
            self, object_labels=self.object_labels.for_runtime_slice(slice_index)
        )


class _IntensityDistributionHeatmapOutputsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound heatmap requests reconstructed from output relations."""

    parameter_name = "heatmap_outputs"
    annotation_type = tuple[IntensityDistributionHeatmapRuntimeOutput, ...]
    parameter_default = ()


class IntensityDistributionCenterChoice(CellProfilerLiteralEnumMixin, Enum):
    """Nominal CP center choices for radial intensity distribution."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> IntensityDistributionCenterChoice:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    SELF = ("self", "These objects")
    CENTERS_OF_OTHER = ("centers_of_other", "Centers of other objects")
    EDGES_OF_OTHER = ("edges_of_other", "Edges of other objects")


class IntensityDistributionZernikeMode(CellProfilerLiteralEnumMixin, Enum):
    """Nominal CP Zernike output modes for intensity distribution."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> IntensityDistributionZernikeMode:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    NONE = ("none",)
    MAGNITUDES = ("magnitudes", "Magnitudes only")
    MAGNITUDES_AND_PHASE = ("magnitudes_and_phase", "Magnitudes and phase")


def parse_intensity_distribution_zernike_mode(value: str) -> str:
    """Return the absorbed-function Zernike mode literal for a CP setting."""
    return coerce_cellprofiler_enum(IntensityDistributionZernikeMode, value).value


def parse_intensity_distribution_center_choice(value: str) -> str:
    """Return the absorbed-function center-choice literal for a CP setting."""
    return coerce_cellprofiler_enum(IntensityDistributionCenterChoice, value).value


class MeasureObjectIntensityDistributionObjectMeasurementRowPolicy(
    DenseColumnarObjectMeasurementRowsMixin,
    DeclaredDomainCompactMeasuredObjectMeasurementRowPolicy,
):
    """Intensity-distribution rows export CP's compact object row identity."""

    missing_value_policy = (
        MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT
    )


@dataclass(frozen=True)
class IndexedRadialDistributionFeature:
    """Identity of one source-qualified radial feature and its bin."""

    feature: RuntimeMeasurementFeature
    source_image_name: str
    bin_index: int
    bin_count: int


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


CenterChoice = IntensityDistributionCenterChoice


ZernikeMode = IntensityDistributionZernikeMode


@dataclass(frozen=True)
class RadialDistributionArrays:
    """Dense per-object radial intensity-distribution arrays."""

    fraction_at_distance: np.ndarray
    mean_pixel_fraction: np.ndarray
    radial_cv_by_bin: np.ndarray
    object_has_pixels: np.ndarray
    n_bins: int

    @classmethod
    def empty(cls, *, bin_count: int, wants_scaled: bool) -> RadialDistributionArrays:
        n_bins = int(bin_count) if wants_scaled else int(bin_count) + 1
        return cls(
            fraction_at_distance=np.zeros((0, int(bin_count) + 1), dtype=float),
            mean_pixel_fraction=np.zeros((0, int(bin_count) + 1), dtype=float),
            radial_cv_by_bin=np.zeros((n_bins, 0), dtype=float),
            object_has_pixels=np.zeros(0, dtype=bool),
            n_bins=n_bins,
        )

    @classmethod
    def from_components(
        cls,
        *,
        fraction_at_distance: np.ndarray,
        mean_pixel_fraction: np.ndarray,
        radial_cv_by_bin: np.ndarray,
        object_has_pixels: np.ndarray,
        n_bins: int,
    ) -> RadialDistributionArrays:
        return cls(
            fraction_at_distance=fraction_at_distance,
            mean_pixel_fraction=mean_pixel_fraction,
            radial_cv_by_bin=radial_cv_by_bin,
            object_has_pixels=object_has_pixels,
            n_bins=n_bins,
        )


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

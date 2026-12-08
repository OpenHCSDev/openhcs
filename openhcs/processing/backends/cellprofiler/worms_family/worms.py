"""
Converted from CellProfiler: UntangleWorms
Original: UntangleWorms module for untangling overlapping worms

This module untangles overlapping worms using a trained worm model.
It takes a binary image and labels the worms, untangling them and
associating all of a worm's pieces together.
"""
from __future__ import annotations
from openhcs.core.callable.callable_decorators import processing_prepare
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.object_labels.object_label_storage import (
    object_label_dense_array,
    object_label_sparse_ijv_rows,
)
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule



from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
import numpy as np
import re
from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum
from typing import TYPE_CHECKING, Any, Callable, ClassVar, TypeVar
from xml.dom.minidom import parse
from metaclass_registry import AutoRegisterMeta
from scipy.ndimage import (
    binary_dilation,
    binary_erosion,
    binary_opening,
    find_objects,
    label,
)
from python_introspect import set_signature_analysis_target
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.artifacts.plans import ArtifactOutputPlan
from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.measurements.measurement_row_materialization import (
    ConcatenatedColumnarRows,
    MeasurementRowQualifier,
    QualifiedMeasurementColumnarRows,
)
from openhcs.interop.cellprofiler.worm_measurements import (
    WormControlPointMeasurementSchema,
)
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from openhcs.core.callable.processing_contracts import Pure2DContract
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
)
from openhcs.interop.cellprofiler.runtime.measurement_recording import CurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.measurement_rows import measurement_table_rows
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.processing.backends.cellprofiler.object_analysis.object_images import (
    ColorImageModeRenderer,
)
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    branchpoints,
    calculate_cumulative_lengths,
    eight_connectivity,
    skeletonize_worm_mask,
)
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.core.callable.function_patterns import FunctionInvocationKey
from openhcs.interop.cellprofiler.runtime.output_record_request import (
CellProfilerOutputRecordRequest,
)
from openhcs.processing.backends.cellprofiler.worms_family.worm_graph import (
    WormClusterPathSelectionPolicy,
    WormControlPointGeometry,
    WormGraph,
    WormLabelCandidates,
    WormSegmentTrace,
    WormShapeCostRequest,
    _worm_graph_from_branching_areas,
    _worm_label_outputs,
)



class OverlapStyle(str, Enum):
    WITH_OVERLAP = "with_overlap"
    WITHOUT_OVERLAP = "without_overlap"
    BOTH = "both"


WormOutput = TypeVar("WormOutput")


class WormLabelOutputStrategy(
    EnumKeyedStrategyMixin[OverlapStyle], ABC, metaclass=AutoRegisterMeta
):
    """Own the exact UntangleWorms output topology for one overlap style."""

    __registry_key__ = "overlap_style_label"
    __enum_member_attr__ = "overlap_style"
    overlap_style_label: ClassVar[str | None] = None
    overlap_style: ClassVar[OverlapStyle | None] = None
    callable_name: ClassVar[str]

    @classmethod
    def for_overlap_style(
        cls, overlap_style: OverlapStyle
    ) -> WormLabelOutputStrategy:
        return cls.for_enum_member(overlap_style)

    @abstractmethod
    def select(
        self,
        *,
        overlapping: WormOutput,
        nonoverlapping: WormOutput,
    ) -> tuple[WormOutput, ...]:
        """Select ordered values from the two declared object roles."""


class WithOverlapWormLabelOutputStrategy(WormLabelOutputStrategy):
    overlap_style = OverlapStyle.WITH_OVERLAP
    callable_name = "untangle_worms_with_overlap"

    def select(
        self,
        *,
        overlapping: WormOutput,
        nonoverlapping: WormOutput,
    ) -> tuple[WormOutput, ...]:
        del nonoverlapping
        return (overlapping,)


class WithoutOverlapWormLabelOutputStrategy(WormLabelOutputStrategy):
    overlap_style = OverlapStyle.WITHOUT_OVERLAP
    callable_name = "untangle_worms"

    def select(
        self,
        *,
        overlapping: WormOutput,
        nonoverlapping: WormOutput,
    ) -> tuple[WormOutput, ...]:
        del overlapping
        return (nonoverlapping,)


class BothOverlapWormLabelOutputStrategy(WormLabelOutputStrategy):
    overlap_style = OverlapStyle.BOTH
    callable_name = "untangle_worms_both"

    def select(
        self,
        *,
        overlapping: WormOutput,
        nonoverlapping: WormOutput,
    ) -> tuple[WormOutput, ...]:
        return (overlapping, nonoverlapping)


class UntangleWormsModule(
    ValidatedHighConfidenceModule, CurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
):
    module_name = "UntangleWorms"
    function_name = "untangle_worms"

    @classmethod
    def declared_function_names(cls) -> tuple[str, ...]:
        return tuple(
            dict.fromkeys(
                (
                    cls.function_name,
                    *(
                        strategy.callable_name
                        for strategy in WormLabelOutputStrategy.__registry__.values()
                    ),
                )
            )
        )

    calculated_measurement_feature_prefixes = (
        ("worm",),
        ("fat", "regions"),
        ("mean", "fat", "regions"),
    )
    input_image_setting = SettingNameFamily(
        "Select the input binary image", aliases=("Select the input image",)
    )
    overlapping_objects_setting = "Name the output overlapping worm objects"
    nonoverlapping_objects_setting = "Name the output non-overlapping worm objects"
    overlap_style_setting = "Overlap style"
    num_control_points_setting = "Number of control points"
    overlapping_object_output_binding = SettingToKeywordBinding.output(
        overlapping_objects_setting, ObjectLabelsArtifactType
    )
    nonoverlapping_object_output_binding = SettingToKeywordBinding.output(
        nonoverlapping_objects_setting, ObjectLabelsArtifactType
    )
    retain_overlapping_outline_setting = "Retain outlines of the overlapping objects?"
    overlapping_outline_colormap_setting = "Outline colormap?"
    overlapping_outline_name_setting = "Name the overlapped outline image"
    retain_nonoverlapping_outline_setting = (
        "Retain outlines of the non-overlapping worms?"
    )
    nonoverlapping_outline_name_setting = "Name the non-overlapped outlines image"
    overlapping_outline_output_binding = SettingToKeywordBinding.output(
        overlapping_outline_name_setting,
        ImageArtifactType,
        "overlapping_outline_name",
    )
    nonoverlapping_outline_output_binding = SettingToKeywordBinding.output(
        nonoverlapping_outline_name_setting,
        ImageArtifactType,
        "nonoverlapping_outline_name",
    )
    training_file_name_setting = "Training set file name"
    training_file_location_setting = "Training set file location"
    use_training_weights_setting = "Use training set weights?"
    execution_mode_setting = "Train or untangle worms?"
    overlap_weight_setting = "Overlap weight"
    leftover_weight_setting = "Leftover weight"
    minimum_area_percentile_setting = "Minimum area percentile"
    minimum_area_factor_setting = "Minimum area factor"
    maximum_area_percentile_setting = "Maximum area percentile"
    maximum_area_factor_setting = "Maximum area factor"
    minimum_length_percentile_setting = "Minimum length percentile"
    minimum_length_factor_setting = "Minimum length factor"
    maximum_length_percentile_setting = "Maximum length percentile"
    maximum_length_factor_setting = "Maximum length factor"
    maximum_cost_percentile_setting = "Maximum cost percentile"
    maximum_cost_factor_setting = "Maximum cost factor"
    maximum_radius_percentile_setting = "Maximum radius percentile"
    maximum_radius_factor_setting = "Maximum radius factor"
    maximum_complexity_setting = "Maximum complexity"
    custom_complexity_setting = "Custom complexity"
    training_adjustment_settings = (
        minimum_area_percentile_setting,
        minimum_area_factor_setting,
        maximum_area_percentile_setting,
        maximum_area_factor_setting,
        minimum_length_percentile_setting,
        minimum_length_factor_setting,
        maximum_length_percentile_setting,
        maximum_length_factor_setting,
        maximum_cost_percentile_setting,
        maximum_cost_factor_setting,
        maximum_radius_percentile_setting,
        maximum_radius_factor_setting,
    )
    overlap_style_binding = SettingToKeywordBinding(
        overlap_style_setting,
        "overlap_style",
        lambda value: coerce_overlap_style(value),
    )
    num_control_points_binding = SettingToKeywordBinding(
        num_control_points_setting,
        "num_control_points",
        parse_cellprofiler_int,
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        overlapping_object_output_binding,
        nonoverlapping_object_output_binding,
        overlapping_outline_output_binding,
        nonoverlapping_outline_output_binding,
        overlap_style_binding,
        num_control_points_binding,
        SettingToKeywordBinding(
            overlap_weight_setting,
            "overlap_weight",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            leftover_weight_setting,
            "leftover_weight",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            retain_overlapping_outline_setting,
            "retain_overlapping_outline",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            overlapping_outline_colormap_setting,
            "overlapping_outline_colormap",
        ),
        SettingToKeywordBinding(
            retain_nonoverlapping_outline_setting,
            "retain_nonoverlapping_outline",
            parse_cellprofiler_bool,
        ),
    )
    training_parameter_tags: ClassVar[tuple[tuple[str, str, type], ...]] = (
        ("min-area", "min_worm_area", float),
        ("max-area", "max_worm_area", float),
        ("cost-threshold", "cost_threshold", float),
        ("num-control-points", "num_control_points", int),
        ("max-radius", "max_radius", float),
        ("max-skel-length", "max_skel_length", float),
        ("min-path-length", "min_path_length", float),
        ("max-path-length", "max_path_length", float),
        ("median-worm-area", "median_worm_area", float),
        ("overlap-weight", "overlap_weight", float),
        ("leftover-weight", "leftover_weight", float),
    )
    training_vector_tags: ClassVar[tuple[tuple[str, str], ...]] = (
        ("mean-angles", "mean_angles"),
        ("radii-from-training", "radii_from_training"),
    )
    training_matrix_tags: ClassVar[tuple[tuple[str, str], ...]] = (
        ("inv-angles-covariance-matrix", "inv_angles_covariance_matrix"),
    )

    @classmethod
    def overlap_output_strategy(
        cls,
        module: ModuleBlock,
    ) -> WormLabelOutputStrategy:
        """Return the nominal output topology selected by the module settings."""

        return WormLabelOutputStrategy.for_overlap_style(
            coerce_overlap_style(
                required_setting_value(module, cls.overlap_style_setting)
            )
        )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return object and outline outputs active for the overlap style."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        object_outputs = cls.overlap_output_strategy(module).select(
            overlapping=cls.overlapping_object_output_binding,
            nonoverlapping=cls.nonoverlapping_object_output_binding,
        )
        outline_outputs = cls.overlap_output_strategy(module).select(
            overlapping=(
                cls.overlapping_outline_output_binding
                if cls._retains_outline(
                    module,
                    cls.retain_overlapping_outline_setting,
                )
                else None
            ),
            nonoverlapping=(
                cls.nonoverlapping_outline_output_binding
                if cls._retains_outline(
                    module,
                    cls.retain_nonoverlapping_outline_setting,
                )
                else None
            ),
        )
        selected = frozenset(
            (*object_outputs, *(item for item in outline_outputs if item is not None))
        )
        declared_outputs = frozenset(
            cls.declared_artifact_bindings(plan_type=ArtifactOutputPlan)
        )
        return tuple(
            binding
            for binding in bindings
            if binding not in declared_outputs or binding in selected
        )

    @classmethod
    def _retains_outline(
        cls,
        module: ModuleBlock,
        setting_name: str,
    ) -> bool:
        value = optional_setting_value(module, setting_name)
        return value is not None and parse_cellprofiler_bool(value)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ) -> Callable[..., object]:
        """Select the callable whose static label ABI matches the overlap style."""

        del contract, source_bindings
        return cls.require_callable(cls.overlap_output_strategy(module).callable_name)

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        """Expand one training model into ordinary typed callable kwargs."""

        execution_mode = optional_setting_value(module, cls.execution_mode_setting)
        if execution_mode is not None and execution_mode.casefold() != "untangle":
            raise NotImplementedError("UntangleWorms training mode is interactive.")
        use_training_weights = optional_setting_value(
            module,
            cls.use_training_weights_setting,
        )
        if use_training_weights is not None and not parse_cellprofiler_bool(
            use_training_weights
        ):
            raise NotImplementedError(
                "UntangleWorms custom percentile/factor weights are not supported."
            )
        maximum_complexity = optional_setting_value(
            module,
            cls.maximum_complexity_setting,
        )
        if (
            maximum_complexity is not None
            and maximum_complexity.casefold() != "process all clusters"
        ):
            raise NotImplementedError(
                "UntangleWorms custom cluster complexity is not supported."
            )

        training_kwargs = cls.training_parameter_kwargs(module, binder=binder)
        if use_training_weights is not None and not training_kwargs:
            raise FileNotFoundError(
                f"UntangleWorms({module.module_num}) could not load training model "
                f"{optional_setting_value(module, cls.training_file_name_setting)!r}."
            )
        bound = cls._bind_declared_settings(module, binder=binder)
        bound = bound.with_kwargs(training_kwargs).with_consumed_settings(
            cls.execution_mode_setting,
            cls.training_file_location_setting,
            cls.training_file_name_setting,
            cls.use_training_weights_setting,
            cls.maximum_complexity_setting,
            cls.custom_complexity_setting,
            *cls.training_adjustment_settings,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def measurement_record_rows(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ColumnarRows:
        rows = measurement_table_rows(request.output_value)
        object_name_field = MeasurementRowAxisField.OBJECT_NAME.value
        object_number_field = MeasurementRowAxisField.OBJECT_NUMBER.value
        field_names = frozenset(field_spec.name for field_spec in rows.fields)
        row_batches: list[ColumnarRows] = []
        if rows.row_count():
            if (
                object_name_field in field_names
                or object_number_field not in field_names
            ):
                row_batches.append(rows)
            else:
                row_batches.extend(
                    QualifiedMeasurementColumnarRows(
                        rows,
                        (
                            MeasurementRowQualifier(
                                field_name=object_name_field,
                                value=object_name,
                            ),
                        ),
                    )
                    for object_name in (
                        object_spec.name
                        for object_spec in cls.measurement_object_output_specs_for_request(
                            request
                        )
                    )
                )
        row_batches.append(super().measurement_record_rows(request))
        return ConcatenatedColumnarRows(tuple(row_batches))

    @classmethod
    def training_parameter_kwargs(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> dict[str, float | int | tuple[Any, ...]]:
        file_name = optional_setting_value(module, cls.training_file_name_setting)
        if not file_name:
            return {}
        training_path = binder.resolve_source_file(file_name)
        doc = parse(str(training_path))
        kwargs: dict[str, float | int | tuple[Any, ...]] = {}
        for tag_name, parameter_name, coerce in cls.training_parameter_tags:
            elements = doc.documentElement.getElementsByTagName(tag_name)
            if len(elements) != 1:
                continue
            text = "".join(
                (
                    node.data
                    for node in elements[0].childNodes
                    if node.nodeType == doc.TEXT_NODE
                )
            ).strip()
            if text:
                kwargs[parameter_name] = (
                    coerce(float(text)) if coerce is int else coerce(text)
                )
        for tag_name, parameter_name in cls.training_vector_tags:
            values = cls.xml_vector_values(doc, tag_name)
            if values:
                kwargs[parameter_name] = values
        for tag_name, parameter_name in cls.training_matrix_tags:
            rows = cls.xml_matrix_values(doc, tag_name)
            if rows:
                kwargs[parameter_name] = rows
        return kwargs

    @classmethod
    def xml_vector_values(cls, doc: Any, tag_name: str) -> tuple[float, ...]:
        elements = doc.documentElement.getElementsByTagName(tag_name)
        if len(elements) != 1:
            return ()
        return tuple(
            (
                cls.xml_float(value_element, doc)
                for value_element in elements[0].getElementsByTagName("value")
            )
        )

    @classmethod
    def xml_matrix_values(
        cls, doc: Any, tag_name: str
    ) -> tuple[tuple[float, ...], ...]:
        elements = doc.documentElement.getElementsByTagName(tag_name)
        if len(elements) != 1:
            return ()
        return tuple(
            (
                tuple(
                    (
                        cls.xml_float(value_element, doc)
                        for value_element in values_element.getElementsByTagName(
                            "value"
                        )
                    )
                )
                for values_element in elements[0].getElementsByTagName("values")
            )
        )

    @staticmethod
    def xml_float(element: Any, doc: Any) -> float:
        text = "".join(
            (node.data for node in element.childNodes if node.nodeType == doc.TEXT_NODE)
        ).strip()
        return float(text)


def coerce_overlap_style(value: str | OverlapStyle) -> OverlapStyle:
    """Normalize CellProfiler overlap-style literals into the typed enum."""
    if isinstance(value, OverlapStyle):
        return value
    normalized = re.sub("[^a-z0-9]+", "_", str(value).strip().lower()).strip("_")
    for style in OverlapStyle:
        literals = (style.name.lower(), style.value, style.value.replace("_", ""))
        if normalized in literals:
            return style
    raise ValueError(
        f"overlap_style must be one of {', '.join((style.value for style in OverlapStyle))}; got {value!r}."
    )


@dataclass(frozen=True, slots=True)
class UntangleWormsExecution:
    """Shared algorithm result lowered by the three public output ABIs."""

    image: RuntimeArrayData
    measurements: MeasurementSparseColumnarRows
    labels: WormLabelCandidates

    def canonical_image_output(
        self,
        *,
        overlap_style: OverlapStyle,
        retain_overlapping_outline: bool,
        retain_nonoverlapping_outline: bool,
        overlapping_outline_colormap: str,
    ) -> RuntimeArrayData | AlignedImageStack:
        strategy = WormLabelOutputStrategy.for_overlap_style(overlap_style)
        selected = strategy.select(
            overlapping=(
                _overlapping_worm_outline(
                    self.image,
                    self.labels.overlapping,
                    overlapping_outline_colormap,
                )
                if retain_overlapping_outline
                else None
            ),
            nonoverlapping=(
                _nonoverlapping_worm_outline(
                    self.image,
                    self.labels.nonoverlapping,
                )
                if retain_nonoverlapping_outline
                else None
            ),
        )
        retained = tuple(output for output in selected if output is not None)
        return pack_aligned_image_outputs(retained) if retained else self.image


def _execute_untangle_worms(
    image: RuntimeArrayData,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
) -> UntangleWormsExecution:
    """
    Untangle overlapping worms in a binary image.

    This function takes a binary image where foreground indicates worm shapes
    and attempts to identify and separate individual worms, even when they
    overlap or cross each other.

    Args:
        min_worm_area: Minimum accepted worm area in square pixels.
        max_worm_area: Maximum accepted worm area in square pixels.
        num_control_points: Number of points sampled along each candidate worm.
        cost_threshold: Maximum model-assignment cost accepted for a candidate worm.
        min_path_length: Minimum skeleton-path length in pixels.
        max_path_length: Maximum skeleton-path length in pixels.
        overlap_weight: Cost penalty for pixels assigned to overlapping worms.
        leftover_weight: Cost penalty for foreground pixels left unassigned.
        median_worm_area: Training-set median worm area in square pixels.
        max_radius: Maximum training-model radius in pixels.
        max_skel_length: Maximum accepted skeleton length in pixels.
        mean_angles: Training-set mean angle at each interior control point.
        inv_angles_covariance_matrix: Inverse covariance matrix for the training angles.
        radii_from_training: Training-set worm radii sampled at the control points.

    Returns the complete semantic result before output-topology projection.
    """
    mean_angles_array = _coerce_mean_angles(mean_angles, num_control_points)
    inv_angles_covariance_array = _coerce_inverse_covariance(
        inv_angles_covariance_matrix, num_control_points
    )
    radii_array = _coerce_worm_radii(radii_from_training, num_control_points)
    binary = image > 0
    labels, count = label(binary, structure=eight_connectivity())
    if count == 0:
        return UntangleWormsExecution(
            image=image,
            measurements=_worm_descriptor_rows(
                [],
                num_control_points=num_control_points,
            ),
            labels=_worm_label_outputs(
                [],
                source_image=image,
                image_shape=image.shape,
                radii_from_training=radii_array,
            ),
        )
    skeleton = skeletonize_worm_mask(binary)
    eroded = binary_erosion(binary, structure=eight_connectivity())
    skeleton = skeletonize_worm_mask(skeleton & eroded)
    areas = np.bincount(labels.ravel())
    component_slices = find_objects(labels)
    all_path_coords: list[np.ndarray] = []
    for i, object_slice in enumerate(component_slices, start=1):
        if object_slice is None:
            continue
        component_area = areas[i]
        if component_area < min_worm_area:
            continue
        row_slice, column_slice = object_slice
        local_labels = labels[object_slice]
        mask = local_labels == i
        component_skeleton = skeleton[object_slice] & mask
        if not np.any(component_skeleton):
            continue
        if component_area <= max_worm_area:
            path_coords = _longest_worm_graph_path_coords(
                mask, component_skeleton, max_length=max_path_length
            )
            if len(path_coords) < 2:
                continue
            cumul_lengths = calculate_cumulative_lengths(path_coords)
            if not WormShapeCostRequest(
                geometry=WormControlPointGeometry.from_path_coords(
                    path_coords,
                    cumul_lengths,
                    num_control_points=num_control_points,
                ),
                mean_angles=mean_angles_array,
                inv_angles_covariance_matrix=inv_angles_covariance_array,
            ).passes(cost_threshold):
                continue
            all_path_coords.append(
                _offset_path_coords(
                    path_coords,
                    row_offset=row_slice.start,
                    column_offset=column_slice.start,
                )
            )
        else:
            graph = WormGraphFromBinaryRequest(
                binary_image=mask,
                skeleton=component_skeleton,
                max_radius=max_radius,
                max_skel_length=max_skel_length,
            ).build()
            paths = graph.paths_between_lengths(
                min_length=min_path_length, max_length=max_path_length
            )
            all_path_coords.extend(
                (
                    _offset_path_coords(
                        path_coords,
                        row_offset=row_slice.start,
                        column_offset=column_slice.start,
                    )
                    for path_coords in WormClusterPathSelectionPolicy(
                        median_worm_area=median_worm_area,
                        component_area=int(component_area),
                        num_control_points=num_control_points,
                        mean_angles=mean_angles_array,
                        inv_angles_covariance_matrix=inv_angles_covariance_array,
                        cost_threshold=cost_threshold,
                        overlap_weight=overlap_weight,
                        leftover_weight=leftover_weight,
                        min_path_length=min_path_length,
                        max_path_length=max_path_length,
                    ).select(graph, paths)
                )
            )
    worm_geometries = tuple(
        WormControlPointGeometry.from_path_coords(
            path_coords,
            calculate_cumulative_lengths(path_coords),
            num_control_points=num_control_points,
        )
        for path_coords in all_path_coords
    )
    return UntangleWormsExecution(
        image=image,
        measurements=_worm_descriptor_rows(
            worm_geometries,
            num_control_points=num_control_points,
        ),
        labels=_worm_label_outputs(
            worm_geometries,
            source_image=image,
            image_shape=image.shape,
            radii_from_training=radii_array,
        ),
    )


def _untangle_worms_output(
    image: RuntimeArrayData,
    *,
    expected_style: OverlapStyle,
    overlap_style: OverlapStyle,
    min_worm_area: float,
    max_worm_area: float,
    num_control_points: int,
    cost_threshold: float,
    min_path_length: float,
    max_path_length: float,
    overlap_weight: float,
    leftover_weight: float,
    median_worm_area: float | None,
    max_radius: float | None,
    max_skel_length: float | None,
    mean_angles: tuple[float, ...],
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...],
    radii_from_training: tuple[float, ...],
    retain_overlapping_outline: bool,
    retain_nonoverlapping_outline: bool,
    overlapping_outline_colormap: str,
) -> tuple[
    RuntimeArrayData
    | AlignedImageStack
    | MeasurementSparseColumnarRows
    | ObjectLabelValue,
    ...,
]:
    """Execute once and lower through the statically selected public ABI."""

    resolved_style = coerce_overlap_style(overlap_style)
    if resolved_style is not expected_style:
        raise ValueError(
            f"{WormLabelOutputStrategy.for_overlap_style(expected_style).callable_name} "
            f"requires overlap_style={expected_style.value!r}, got "
            f"{resolved_style.value!r}."
        )
    execution = _execute_untangle_worms(
        image,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
    )
    labels = WormLabelOutputStrategy.for_overlap_style(resolved_style).select(
        overlapping=execution.labels.overlapping,
        nonoverlapping=execution.labels.nonoverlapping,
    )
    return (
        execution.canonical_image_output(
            overlap_style=resolved_style,
            retain_overlapping_outline=retain_overlapping_outline,
            retain_nonoverlapping_outline=retain_nonoverlapping_outline,
            overlapping_outline_colormap=overlapping_outline_colormap,
        ),
        execution.measurements,
        *labels,
    )


@numpy(contract=Pure2DContract)
def untangle_worms(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.WITHOUT_OVERLAP,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelPayload,
]:
    """Untangle worms while excluding pixels shared by multiple worms."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.WITHOUT_OVERLAP,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2])


@numpy(contract=Pure2DContract)
def untangle_worms_with_overlap(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.WITH_OVERLAP,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelValue,
]:
    """Untangle worms while retaining pixels shared by multiple worms."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.WITH_OVERLAP,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2])


@numpy(contract=Pure2DContract)
def untangle_worms_both(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.BOTH,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelValue,
    ObjectLabelPayload,
]:
    """Untangle worms and return both overlapping and exclusive object sets."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.BOTH,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2], output[3])


for _function_name in UntangleWormsModule.declared_function_names():
    set_signature_analysis_target(
        UntangleWormsModule.require_callable(_function_name),
        _execute_untangle_worms,
    )
del _function_name


@dataclass(frozen=True, slots=True)
class WormGraphFromBinaryRequest:
    """Inputs for CP-style worm branch-area/segment graph construction."""

    binary_image: np.ndarray
    skeleton: np.ndarray
    max_radius: float | None
    max_skel_length: float | None

    def build(self) -> WormGraph:
        branch_areas = branchpoints(self.skeleton)
        if self.max_radius is not None:
            far = binary_erosion(
                self.binary_image, structure=_cellprofiler_strel_disk(self.max_radius)
            )
            far = binary_opening(far, structure=eight_connectivity())
            far_labels, _count = label(far)
            if far_labels.size:
                far_counts = np.bincount(
                    far_labels.ravel(), weights=branch_areas.ravel().astype(float)
                )
                far[far_counts[far_labels] < 2] = False
                branch_areas |= far
        branch_areas = binary_dilation(branch_areas, structure=eight_connectivity())
        segments = self.skeleton & ~branch_areas
        if self.max_skel_length is not None and np.any(segments):
            segments, branch_areas = _insert_long_segment_breakpoints(
                segments,
                branch_areas,
                max_skel_length=max(int(self.max_skel_length), 2),
            )
        return _worm_graph_from_branching_areas(branch_areas, segments)


def _insert_long_segment_breakpoints(
    segments: np.ndarray, branch_areas: np.ndarray, *, max_skel_length: int
) -> tuple[np.ndarray, np.ndarray]:
    trace = WormSegmentTrace.from_segments(segments)
    if trace.segment_count == 0:
        return (segments, branch_areas)
    max_order = np.zeros(trace.segment_count + 1, dtype=int)
    for label_id in range(1, trace.segment_count + 1):
        label_orders = trace.order[trace.labels == label_id]
        if len(label_orders):
            max_order[label_id] = int(np.max(label_orders))
    big_segment = max_order >= max_skel_length
    segment_count_per_label = np.maximum(
        ((max_order + max_skel_length - 1) / max_skel_length).astype(int), 1
    )
    segment_length = np.maximum(
        ((max_order + 1) / segment_count_per_label).astype(int), 1
    )
    new_breakpoints = (
        (trace.order % segment_length[trace.labels] == segment_length[trace.labels] - 1)
        & (trace.order != max_order[trace.labels])
        & big_segment[trace.labels]
    )
    if not np.any(new_breakpoints):
        return (segments, branch_areas)
    new_branch_areas = np.zeros(segments.shape, dtype=bool)
    new_branch_areas[trace.rows[new_breakpoints], trace.columns[new_breakpoints]] = True
    new_branch_areas = binary_dilation(new_branch_areas, structure=eight_connectivity())
    return (segments & ~new_branch_areas, branch_areas | new_branch_areas)


def _cellprofiler_strel_disk(radius: float) -> np.ndarray:
    """Return CellProfiler/centrosome's disk footprint semantics."""
    integer_radius = int(radius)
    rows, columns = np.mgrid[
        -integer_radius : integer_radius + 1, -integer_radius : integer_radius + 1
    ]
    return rows * rows + columns * columns <= radius * radius


def _offset_path_coords(
    coords: np.ndarray, *, row_offset: int, column_offset: int
) -> np.ndarray:
    if len(coords) == 0:
        return coords
    offset = np.array((row_offset, column_offset), dtype=coords.dtype)
    return coords + offset


def _longest_worm_graph_path_coords(
    binary_image: np.ndarray, skeleton: np.ndarray, *, max_length: float
) -> np.ndarray:
    graph = WormGraphFromBinaryRequest(
        binary_image=binary_image,
        skeleton=skeleton,
        max_radius=None,
        max_skel_length=None,
    ).build()
    longest_coords = np.zeros((0, 2), dtype=int)
    longest_length = 0.0
    for path in graph.paths_between_lengths(min_length=0.0, max_length=max_length):
        coords = path.to_pixel_coords(graph)
        path_length = float(calculate_cumulative_lengths(coords)[-1])
        if path_length >= longest_length:
            longest_coords = coords
            longest_length = path_length
    return longest_coords


def _overlapping_worm_outline(
    source_image: RuntimeArrayData,
    labels: ObjectLabelValue,
    colormap_name: str,
) -> RuntimeArrayData:
    """Render per-worm inner outlines without erasing sparse overlaps."""

    from skimage.segmentation import find_boundaries

    rows = object_label_sparse_ijv_rows(labels)
    row_array = rows.as_array()
    image_shape = tuple(np.asarray(source_image).shape[-2:])
    max_label = int(np.max(row_array[:, rows.label_column])) if row_array.size else 0
    resolved_colormap = (
        "viridis" if colormap_name.strip().casefold() == "default" else colormap_name
    )
    colors = ColorImageModeRenderer.palette(resolved_colormap, max_label)
    output = np.zeros((*image_shape, 3), dtype=np.float32)
    label_ids = row_array[:, rows.label_column].astype(int, copy=False)
    for label_id in np.unique(label_ids[label_ids > 0]):
        label_rows = row_array[label_ids == label_id]
        label_y = label_rows[:, rows.y_column].astype(int, copy=False)
        label_x = label_rows[:, rows.x_column].astype(int, copy=False)
        y_start = max(int(np.min(label_y)) - 1, 0)
        y_stop = min(int(np.max(label_y)) + 2, image_shape[0])
        x_start = max(int(np.min(label_x)) - 1, 0)
        x_stop = min(int(np.max(label_x)) + 2, image_shape[1])
        local_mask = np.zeros((y_stop - y_start, x_stop - x_start), dtype=bool)
        local_mask[label_y - y_start, label_x - x_start] = True
        local_outline = find_boundaries(local_mask, mode="inner")
        output[y_start:y_stop, x_start:x_stop][local_outline] = colors[label_id]
    return source_image.with_pixels(output,
        metadata=source_image.metadata.with_axis(ColourSampleAxisSpec(), -1),)


def _nonoverlapping_worm_outline(
    source_image: RuntimeArrayData,
    labels: ObjectLabelValue,
) -> RuntimeArrayData:
    """Render the binary inner outline of exclusive worm labels."""

    from skimage.segmentation import find_boundaries

    outline = find_boundaries(
        object_label_dense_array(labels, dtype=np.int32),
        mode="inner",
    )
    return source_image.with_pixels(outline,
        metadata=source_image.metadata.without_axis(ColourAxis),)


def _coerce_mean_angles(
    mean_angles: tuple[float, ...], num_control_points: int
) -> np.ndarray:
    if not mean_angles:
        return np.zeros(max(num_control_points - 1, 0), dtype=float)
    return np.asarray(mean_angles, dtype=float)


def _coerce_inverse_covariance(
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...],
    num_control_points: int,
) -> np.ndarray:
    if not inv_angles_covariance_matrix:
        return np.eye(max(num_control_points - 1, 0), dtype=float)
    return np.asarray(inv_angles_covariance_matrix, dtype=float)


def _coerce_worm_radii(
    radii_from_training: tuple[float, ...], num_control_points: int
) -> np.ndarray:
    if not radii_from_training:
        return np.ones(num_control_points, dtype=float)
    radii = np.asarray(radii_from_training, dtype=float)
    if len(radii) == num_control_points:
        return radii
    if len(radii) == 0:
        return np.ones(num_control_points, dtype=float)
    if len(radii) < num_control_points:
        return np.pad(radii, (0, num_control_points - len(radii)), mode="edge")
    return radii[:num_control_points]


def _worm_descriptor_rows(
    worm_geometries: Sequence[WormControlPointGeometry],
    *,
    num_control_points: int,
) -> MeasurementSparseColumnarRows:
    """Return CellProfiler-compatible per-object worm descriptor rows."""
    schema = WormControlPointMeasurementSchema(num_control_points=num_control_points)
    control_point_fields = tuple(
        schema.row_fields(np.zeros((num_control_points, 2), dtype=float))
    )
    return MeasurementSparseColumnarRows.from_rows(
        tuple(
            _worm_descriptor_row(
                geometry,
                object_number=object_number,
            )
            for object_number, geometry in enumerate(worm_geometries, start=1)
        ),
        fields=(
            FieldSpec(MeasurementRowAxisField.OBJECT_NUMBER.value, int),
            FieldSpec("worm_length", float),
            *(
                FieldSpec(f"worm_angle_{index}", float)
                for index in range(1, max(num_control_points - 2, 0) + 1)
            ),
            *(FieldSpec(field_name, float) for field_name in control_point_fields),
        ),
    )


def _worm_descriptor_row(
    geometry: WormControlPointGeometry,
    *,
    object_number: int,
) -> dict[str, float | int]:
    row: dict[str, float | int] = {
        "object_number": object_number,
        "worm_length": geometry.path_length,
    }
    for index, angle in enumerate(geometry.angles, start=1):
        row[f"worm_angle_{index}"] = float(angle)
    row.update(
        WormControlPointMeasurementSchema(
            num_control_points=len(geometry.control_coords)
        ).row_fields(geometry.control_coords)
    )
    return row


@processing_prepare(untangle_worms, untangle_worms_with_overlap, untangle_worms_both)
def prepare_untangle_worms() -> None:
    """Compile the ordered-thinning kernel before a worm pipeline runs."""
    mask = np.zeros((16, 16), dtype=bool)
    mask[4:12, 3:13] = True
    skeletonize_worm_mask(mask)

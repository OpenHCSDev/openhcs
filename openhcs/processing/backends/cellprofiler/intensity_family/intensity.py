"""Intensity-measurement backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.callable.runtime_batch_executors import (
    measurement_image_batch_executor,
    pure_2d_batch_executor,
)
from arraypipe.equivalence.measurement_features import TieSensitiveLocationValueFeatureRelation
from arraypipe.measurements.runtime_measurements import (
    RuntimeMeasurementFeature,
    RuntimeMeasurementFeatureRelationDeclaration,
    RuntimeMeasurementFeatureSemanticMarker,
)



from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedWideMeasurementRowsModule
from openhcs.interop.cellprofiler.module_measurement_features import (
    IntensityFeature,
    ObjectLocationFeature,
)
from openhcs.interop.cellprofiler.module_object_lineage_declarations import PerObjectMeasurementExecutionModule
from openhcs.interop.cellprofiler.runtime.object_measurement_row_policies import (
    DeclaredObjectMeasurementRowPolicy,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_completion import (
    MissingObjectMeasurementValuePolicy,
)

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_execution import (
    measure_object_intensity,
    measure_object_intensity_batch,
    measure_object_intensity_measurement_image_batch,
    prepare_measure_object_intensity,
)


import logging

logger = logging.getLogger(__name__)


class MaxIntensityLocationFeature(ObjectLocationFeature):
    """Location feature tied to the corresponding maximum-intensity value."""


measure_object_intensity.__arraypipe_prepare__ = prepare_measure_object_intensity
measurement_image_batch_executor(measure_object_intensity_measurement_image_batch)(
    measure_object_intensity
)
pure_2d_batch_executor(measure_object_intensity_batch)(measure_object_intensity)


class MeasureObjectIntensityObjectMeasurementRowPolicy(
    DeclaredObjectMeasurementRowPolicy
):
    """Object-intensity rows are dense columnar rows over the declared domain."""

    missing_value_policy = (
        MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT
    )


class MeasureObjectIntensityModule(
    MeasureObjectIntensityObjectMeasurementRowPolicy,
    PerObjectMeasurementExecutionModule,
    ImageMeasurementInputModule,
    ObjectMeasurementInputModule,
    SourceQualifiedWideMeasurementRowsModule,
    IntensityFeature,
):
    module_name = "MeasureObjectIntensity"
    function_name = "measure_object_intensity"
    measurement_category_prefixes = (("intensity",), ("location",))

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Feature families emitted by MeasureObjectIntensity."""

        INTEGRATED_INTENSITY = ("IntegratedIntensity", (), (IntensityFeature,))
        MEAN_INTENSITY = ("MeanIntensity", (), (IntensityFeature,))
        STD_INTENSITY = ("StdIntensity", (), (IntensityFeature,))
        MIN_INTENSITY = ("MinIntensity", (), (IntensityFeature,))
        MAX_INTENSITY = ("MaxIntensity", (), (IntensityFeature,))
        INTEGRATED_INTENSITY_EDGE = (
            "IntegratedIntensityEdge",
            (),
            (IntensityFeature,),
        )
        MEAN_INTENSITY_EDGE = ("MeanIntensityEdge", (), (IntensityFeature,))
        STD_INTENSITY_EDGE = ("StdIntensityEdge", (), (IntensityFeature,))
        MIN_INTENSITY_EDGE = ("MinIntensityEdge", (), (IntensityFeature,))
        MAX_INTENSITY_EDGE = ("MaxIntensityEdge", (), (IntensityFeature,))
        MASS_DISPLACEMENT = ("MassDisplacement", (), (IntensityFeature,))
        LOWER_QUARTILE_INTENSITY = (
            "LowerQuartileIntensity",
            (),
            (IntensityFeature,),
        )
        MEDIAN_INTENSITY = ("MedianIntensity", (), (IntensityFeature,))
        MAD_INTENSITY = ("MADIntensity", (), (IntensityFeature,))
        UPPER_QUARTILE_INTENSITY = (
            "UpperQuartileIntensity",
            (),
            (IntensityFeature,),
        )
        CENTER_MASS_INTENSITY_X = (
            "CenterMassIntensity_X",
            (),
            (ObjectLocationFeature,),
        )
        CENTER_MASS_INTENSITY_Y = (
            "CenterMassIntensity_Y",
            (),
            (ObjectLocationFeature,),
        )
        CENTER_MASS_INTENSITY_Z = (
            "CenterMassIntensity_Z",
            (),
            (ObjectLocationFeature,),
        )
        MAX_INTENSITY_X = (
            "MaxIntensity_X",
            (),
            (MaxIntensityLocationFeature,),
        )
        MAX_INTENSITY_Y = (
            "MaxIntensity_Y",
            (),
            (MaxIntensityLocationFeature,),
        )
        MAX_INTENSITY_Z = (
            "MaxIntensity_Z",
            (),
            (MaxIntensityLocationFeature,),
        )

        def source_qualified_name(self, source_image_name: str) -> str:
            """Return this member's exact CellProfiler source-qualified name."""
            category_qualifiers = tuple(
                dict.fromkeys(
                    qualifier
                    for marker_type in self.semantic_markers
                    for qualifier in marker_type.family_qualifiers
                )
            )
            if len(category_qualifiers) != 1:
                raise ValueError(
                    f"{type(self).__name__}.{self.name} requires exactly one "
                    f"measurement category, got {category_qualifiers!r}."
                )
            category = "".join(
                part[:1].upper() + part[1:]
                for part in category_qualifiers[0].split("_")
            )
            return "_".join((category, self.value, source_image_name))

    ignored_settings = (
        "Select images to measure",
        "Select objects to measure",
        "Hidden",
    )

    @classmethod
    def source_qualified_feature_name(
        cls,
        field_name: str,
        source_image_name: str,
    ) -> str:
        """Resolve a raw row field through its nominal feature declaration."""
        matches = tuple(
            feature
            for feature in cls.MeasurementFeature
            if feature.measurement_row_field_name == field_name
        )
        if len(matches) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one measurement feature for raw "
                f"field {field_name!r}, got {[feature.value for feature in matches]!r}."
            )
        return matches[0].source_qualified_name(source_image_name)

    @classmethod
    def derived_measurement_feature_relation_declarations(
        cls,
    ) -> tuple[RuntimeMeasurementFeatureRelationDeclaration, ...]:
        """Return marker-derived max-location to max-intensity relations."""
        features = tuple(cls.MeasurementFeature)
        return tuple(
            RuntimeMeasurementFeatureRelationDeclaration(
                source_feature,
                TieSensitiveLocationValueFeatureRelation(
                    target_feature=cls._single_target_feature_for_source(
                        source_feature,
                        features,
                        source_marker=MaxIntensityLocationFeature,
                        target_marker=IntensityFeature,
                    ),
                    source_marker=MaxIntensityLocationFeature,
                    target_marker=IntensityFeature,
                ),
            )
            for source_feature in features
            if MaxIntensityLocationFeature.matches_feature(source_feature)
        )

    @classmethod
    def _single_target_feature_for_source(
        cls,
        source_feature: RuntimeMeasurementFeature,
        features: tuple[RuntimeMeasurementFeature, ...],
        *,
        source_marker: type[RuntimeMeasurementFeatureSemanticMarker],
        target_marker: type[RuntimeMeasurementFeatureSemanticMarker],
    ) -> RuntimeMeasurementFeature:
        """Return the single marker-owned value target for an axis-suffixed source."""
        if not source_marker.matches_feature(source_feature):
            raise ValueError(
                f"{cls.__name__}.{source_feature.name} must carry "
                f"{source_marker.__name__}."
            )
        source_stem, separator, _axis_token = (
            source_feature.feature_family().rpartition("_")
        )
        if not separator:
            raise ValueError(
                f"{cls.__name__}.{source_feature.name} must have an axis suffix."
            )
        matches = tuple(
            target_feature
            for target_feature in features
            if target_marker.matches_feature(target_feature)
            and target_feature.feature_family() == source_stem
        )
        if len(matches) != 1:
            raise ValueError(
                f"{cls.__name__}.{source_feature.name} relation requires exactly "
                f"one {target_marker.__name__} target with family {source_stem!r}, "
                f"got {[feature.name for feature in matches]!r}."
            )
        return matches[0]


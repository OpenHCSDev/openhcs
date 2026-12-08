from __future__ import annotations


from openhcs.core.measurements.runtime_measurements import (
    RuntimeMeasurementFeature,
    RuntimeMeasurementFeatureSemanticMarker,
)
from openhcs.interop.cellprofiler.module_measurement_features import (
    MeasuredObjectAnchorFeature,
    ObjectLocationFeature,
    ShapeDescriptorFeature,
)
from openhcs.processing.backends.cellprofiler.measurements.zernike_descriptors import ShapeZernikeFeatureAuthority


class ZeroFilledShapeFeature(RuntimeMeasurementFeatureSemanticMarker):
    """Shape feature that is zero, not missing, for an empty label below the
    largest measured label."""


class ShapeMeasurementFeatureSchema(ShapeZernikeFeatureAuthority):
    """Declared AreaShape measurement features and Zernike schema."""

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Feature families emitted by MeasureObjectSizeShape."""

        AREA = (
            "Area",
            (),
            (MeasuredObjectAnchorFeature, ShapeDescriptorFeature),
        )
        PERIMETER = ("Perimeter", (), (ShapeDescriptorFeature,))
        VOLUME = ("Volume", (), (ShapeDescriptorFeature,))
        SURFACE_AREA = ("SurfaceArea", (), (ShapeDescriptorFeature,))
        ECCENTRICITY = ("Eccentricity", (), (ShapeDescriptorFeature,))
        SOLIDITY = ("Solidity", (), (ShapeDescriptorFeature,))
        CONVEX_AREA = ("ConvexArea", (), (ShapeDescriptorFeature,))
        EXTENT = ("Extent", (), (ShapeDescriptorFeature,))
        CENTER_X = (
            "Center_X",
            (),
            (
                MeasuredObjectAnchorFeature,
                ShapeDescriptorFeature,
                ObjectLocationFeature,
            ),
        )
        CENTER_Y = (
            "Center_Y",
            (),
            (
                MeasuredObjectAnchorFeature,
                ShapeDescriptorFeature,
                ObjectLocationFeature,
            ),
        )
        CENTER_Z = ("Center_Z", (), (ShapeDescriptorFeature, ObjectLocationFeature))
        BOUNDING_BOX_AREA = ("BoundingBoxArea", (), (ShapeDescriptorFeature,))
        BOUNDING_BOX_VOLUME = ("BoundingBoxVolume", (), (ShapeDescriptorFeature,))
        BOUNDING_BOX_MINIMUM_X = (
            "BoundingBoxMinimum_X",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MAXIMUM_X = (
            "BoundingBoxMaximum_X",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MINIMUM_Y = (
            "BoundingBoxMinimum_Y",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MAXIMUM_Y = (
            "BoundingBoxMaximum_Y",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MINIMUM_Z = (
            "BoundingBoxMinimum_Z",
            (),
            (ShapeDescriptorFeature,),
        )
        BOUNDING_BOX_MAXIMUM_Z = (
            "BoundingBoxMaximum_Z",
            (),
            (ShapeDescriptorFeature,),
        )
        EULER_NUMBER = ("EulerNumber", (), (ShapeDescriptorFeature,))
        FORM_FACTOR = ("FormFactor", (), (ShapeDescriptorFeature,))
        MAJOR_AXIS_LENGTH = ("MajorAxisLength", (), (ShapeDescriptorFeature,))
        MINOR_AXIS_LENGTH = ("MinorAxisLength", (), (ShapeDescriptorFeature,))
        ORIENTATION = ("Orientation", (), (ShapeDescriptorFeature,))
        COMPACTNESS = ("Compactness", (), (ShapeDescriptorFeature,))
        MAXIMUM_RADIUS = (
            "MaximumRadius",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MEDIAN_RADIUS = (
            "MedianRadius",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MEAN_RADIUS = (
            "MeanRadius",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MIN_FERET_DIAMETER = (
            "MinFeretDiameter",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        MAX_FERET_DIAMETER = (
            "MaxFeretDiameter",
            (),
            (ShapeDescriptorFeature, ZeroFilledShapeFeature),
        )
        EQUIVALENT_DIAMETER = ("EquivalentDiameter", (), (ShapeDescriptorFeature,))
        SPATIAL_MOMENT = ("SpatialMoment", (), (ShapeDescriptorFeature,))
        CENTRAL_MOMENT = ("CentralMoment", (), (ShapeDescriptorFeature,))
        NORMALIZED_MOMENT = ("NormalizedMoment", (), (ShapeDescriptorFeature,))
        HU_MOMENT = ("HuMoment", (), (ShapeDescriptorFeature,))
        INERTIA_TENSOR = ("InertiaTensor", (), (ShapeDescriptorFeature,))
        INERTIA_TENSOR_EIGENVALUES = (
            "InertiaTensorEigenvalues",
            (),
            (ShapeDescriptorFeature,),
        )

        def indexed_name(self, *indices: int) -> str:
            if not indices:
                return self.value
            return "_".join((self.value, *(str(int(index)) for index in indices)))

    zernike_max_order = 9
    standard_2d_features = (
        MeasurementFeature.AREA,
        MeasurementFeature.PERIMETER,
        MeasurementFeature.MAJOR_AXIS_LENGTH,
        MeasurementFeature.MINOR_AXIS_LENGTH,
        MeasurementFeature.ECCENTRICITY,
        MeasurementFeature.ORIENTATION,
        MeasurementFeature.CENTER_X,
        MeasurementFeature.CENTER_Y,
        MeasurementFeature.BOUNDING_BOX_AREA,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_Y,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y,
        MeasurementFeature.FORM_FACTOR,
        MeasurementFeature.EXTENT,
        MeasurementFeature.SOLIDITY,
        MeasurementFeature.COMPACTNESS,
        MeasurementFeature.EULER_NUMBER,
        MeasurementFeature.MAXIMUM_RADIUS,
        MeasurementFeature.MEAN_RADIUS,
        MeasurementFeature.MEDIAN_RADIUS,
        MeasurementFeature.CONVEX_AREA,
        MeasurementFeature.MIN_FERET_DIAMETER,
        MeasurementFeature.MAX_FERET_DIAMETER,
        MeasurementFeature.EQUIVALENT_DIAMETER,
    )
    standard_3d_features = (
        MeasurementFeature.VOLUME,
        MeasurementFeature.SURFACE_AREA,
        MeasurementFeature.MAJOR_AXIS_LENGTH,
        MeasurementFeature.MINOR_AXIS_LENGTH,
        MeasurementFeature.CENTER_X,
        MeasurementFeature.CENTER_Y,
        MeasurementFeature.CENTER_Z,
        MeasurementFeature.BOUNDING_BOX_VOLUME,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_X,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_Y,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_Y,
        MeasurementFeature.BOUNDING_BOX_MINIMUM_Z,
        MeasurementFeature.BOUNDING_BOX_MAXIMUM_Z,
        MeasurementFeature.EXTENT,
        MeasurementFeature.EULER_NUMBER,
        MeasurementFeature.EQUIVALENT_DIAMETER,
    )
    advanced_2d_feature_specs = (
        (MeasurementFeature.SPATIAL_MOMENT, range(3), range(4)),
        (MeasurementFeature.CENTRAL_MOMENT, range(3), range(4)),
        (MeasurementFeature.NORMALIZED_MOMENT, range(4), range(4)),
        (MeasurementFeature.HU_MOMENT, range(7), None),
        (MeasurementFeature.INERTIA_TENSOR, range(2), range(2)),
        (MeasurementFeature.INERTIA_TENSOR_EIGENVALUES, range(2), None),
    )

    @classmethod
    def indexed_feature_names(
        cls,
        specs: tuple[tuple[MeasurementFeature, range, range | None], ...],
    ) -> tuple[str, ...]:
        fields: list[str] = []
        for feature, rows, columns in specs:
            if columns is None:
                fields.extend(feature.indexed_name(row) for row in rows)
            else:
                fields.extend(
                    feature.indexed_name(row, column)
                    for row in rows
                    for column in columns
                )
        return tuple(fields)

    @classmethod
    def measurement_field_names(
        cls,
        *,
        dimensions: int = 2,
        calculate_advanced: bool = True,
        calculate_zernikes: bool = True,
        object_id_field: str = "object_label",
        slice_index_field: str = "slice_index",
    ) -> tuple[str, ...]:
        if dimensions not in (2, 3):
            raise ValueError(
                f"Object shape measurements support 2D/3D, got {dimensions}D."
            )
        fields: list[str] = [slice_index_field, object_id_field]
        if dimensions == 2:
            fields.extend(feature.value for feature in cls.standard_2d_features)
            if calculate_advanced:
                fields.extend(cls.indexed_feature_names(cls.advanced_2d_feature_specs))
            if calculate_zernikes:
                fields.extend(
                    cls.shape_zernike_feature_names(max_order=cls.zernike_max_order)
                )
        else:
            fields.extend(feature.value for feature in cls.standard_3d_features)
            if calculate_advanced:
                fields.append(cls.MeasurementFeature.SOLIDITY.value)
        return tuple(dict.fromkeys(fields))

    @classmethod
    def measurement_all_field_names(
        cls,
        *,
        calculate_advanced: bool = True,
        calculate_zernikes: bool = True,
        object_id_field: str = "object_label",
        slice_index_field: str = "slice_index",
    ) -> tuple[str, ...]:
        return tuple(
            dict.fromkeys(
                (
                    *cls.measurement_field_names(
                        dimensions=2,
                        calculate_advanced=calculate_advanced,
                        calculate_zernikes=calculate_zernikes,
                        object_id_field=object_id_field,
                        slice_index_field=slice_index_field,
                    ),
                    *cls.measurement_field_names(
                        dimensions=3,
                        calculate_advanced=calculate_advanced,
                        calculate_zernikes=calculate_zernikes,
                        object_id_field=object_id_field,
                        slice_index_field=slice_index_field,
                    ),
                )
            )
        )

"""Spatial graph and point-ROI writers for materialization."""

from __future__ import annotations

from collections.abc import Mapping, Sequence

import numpy as np

from openhcs.core.io.roi_point_metadata import ROIFractionalZ
from openhcs.core.io.roi_source_metadata import ROIArchiveSourceMetadata
from openhcs.core.materialization.core import (
    MaterializationContext,
    MaterializationInput,
    writer_for,
)
from openhcs.core.materialization.options import (
    PointROIOptions,
    SpatialGraphROIOptions,
    SWCOptions,
)
from openhcs.core.materialization.outputs import (
    MaterializationValue,
    Output,
    PointROIOutput,
    TextOutput,
)
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.measurements.runtime_spatial_graph import (
    SpatialGraph,
    SpatialGraphNode,
)
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata


def _swc_xyz(
    coordinates: Sequence[float],
    spacing: Sequence[float],
) -> tuple[float, float, float]:
    """Project array-order coordinates into physical SWC x/y/z coordinates."""

    physical = tuple(
        float(coordinate) * float(axis_spacing)
        for coordinate, axis_spacing in zip(coordinates, spacing, strict=True)
    )
    if len(physical) == 2:
        y, x = physical
        return x, y, 0.0
    z, y, x = physical
    return x, y, z


def _swc_sample_type(node: SpatialGraphNode, default: int) -> int:
    """Return an imported sample type or the projection's declared default."""

    features = node.feature_mapping()
    if SpatialGraph.SWC_TYPE_FEATURE not in features:
        return default
    sample_type = features[SpatialGraph.SWC_TYPE_FEATURE]
    if isinstance(sample_type, bool) or not isinstance(
        sample_type,
        (int, np.integer),
    ):
        raise TypeError(
            f"SpatialGraphNode {node.node_id} "
            f"{SpatialGraph.SWC_TYPE_FEATURE!r} must be an "
            "integer."
        )
    if sample_type < 0:
        raise ValueError(
            f"SpatialGraphNode {node.node_id} "
            f"{SpatialGraph.SWC_TYPE_FEATURE!r} cannot be negative."
        )
    return int(sample_type)


@writer_for(
    SWCOptions,
)
def _write_spatial_graph_swc(
    data: MaterializationValue,
    options: SWCOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    """Write a directed spatial forest as standard SWC sample rows."""

    materialization_input = MaterializationInput.from_value(data, options)
    graph = materialization_input.data
    if not isinstance(graph, SpatialGraph):
        raise TypeError(
            "SWCOptions expects a SpatialGraph payload, " f"got {type(graph).__name__}."
        )
    graph.require_directed_forest()

    physical_spacing = graph.coordinate_spacing.require_physical_coordinates()

    outgoing = {node.node_id: [] for node in graph.nodes}
    for edge in graph.edges:
        outgoing[edge.source.node_id].append(edge)
    for edges in outgoing.values():
        edges.sort(key=lambda edge: edge.edge_id)

    rows: list[str] = []
    next_sample_id = 1

    def append_sample(
        coordinates: Sequence[float],
        *,
        sample_type: int,
        radius: float,
        parent_sample_id: int,
    ) -> int:
        nonlocal next_sample_id
        sample_id = next_sample_id
        next_sample_id += 1
        x, y, z = _swc_xyz(coordinates, physical_spacing)
        rows.append(
            f"{sample_id} {sample_type} {x:.9g} {y:.9g} {z:.9g} "
            f"{radius:.9g} {parent_sample_id}"
        )
        return sample_id

    def append_descendants(node, parent_sample_id: int) -> None:
        pending = [
            (edge, parent_sample_id) for edge in reversed(outgoing[node.node_id])
        ]
        while pending:
            edge, source_sample_id = pending.pop()
            edge_parent_id = source_sample_id
            for coordinates in edge.coordinates[1:]:
                edge_parent_id = append_sample(
                    coordinates,
                    sample_type=_swc_sample_type(
                        edge.target,
                        options.process_type,
                    ),
                    radius=edge.target.radius,
                    parent_sample_id=edge_parent_id,
                )
            pending.extend(
                (child_edge, edge_parent_id)
                for child_edge in reversed(outgoing[edge.target.node_id])
            )

    for root in graph.roots():
        root_sample_id = append_sample(
            root.coordinates,
            sample_type=_swc_sample_type(root, options.root_type),
            radius=root.radius,
            parent_sample_id=-1,
        )
        append_descendants(root, root_sample_id)

    content = (
        f"# OpenHCS spatial graph: {graph.name}\n"
        "# id type x y z radius parent\n" + ("\n".join(rows) + "\n" if rows else "")
    )
    return [
        TextOutput(
            path=ctx.paths(options).primary_output_path(options),
            content=content,
        )
    ]


@writer_for(PointROIOptions)
def _write_point_roi_zip(
    data: MaterializationValue,
    options: PointROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    """Write 3D measurement centres through the native ROI ZIP backend."""
    from math import isfinite
    from polystore.roi import PointShape, ROI

    payload = MaterializationInput.from_value(data, options).data
    if not isinstance(payload, MeasurementTable):
        raise TypeError("PointROIOptions requires a MeasurementTable payload.")
    id_field = payload.subject.object_id_field
    if id_field is None:
        raise ValueError("PointROIOptions requires an object-measurement subject.")
    features = (options.z_feature, options.y_feature, options.x_feature)
    foreign = payload.unowned_feature_names(feature.value for feature in features)
    if foreign:
        raise ValueError(
            f"Point coordinate features are not owned by the table: {foreign!r}."
        )
    coordinate_fields = tuple(
        feature.measurement_row_field_name for feature in features
    )
    missing = {id_field, *coordinate_fields} - {field.name for field in payload.fields}
    if missing:
        raise ValueError(f"Point measurement fields are missing: {sorted(missing)!r}.")
    provenance = payload.source_provenance.with_common_scalar_identity_from_planes()
    source_planes = provenance.source_image_provenance_planes
    if not (provenance.source_identity.has_path() or source_planes.names_every_path()):
        raise ValueError(
            "Point ROI ZIP requires a source-image path or exact paths for every "
            "source plane."
        )
    rois: list[ROI] = []
    seen_labels: set[int] = set()
    for row in payload.iter_row_mappings():
        label = row[id_field]
        if (
            isinstance(label, bool)
            or not isinstance(label, (int, np.integer))
            or label <= 0
        ):
            raise ValueError("Point ROI object labels must be positive integers.")
        if int(label) in seen_labels:
            raise ValueError(f"Duplicate point ROI object label: {label!r}.")
        seen_labels.add(int(label))
        coordinates: list[float] = []
        for field_name in coordinate_fields:
            value = row[field_name]
            if isinstance(value, bool) or not isinstance(
                value, (int, float, np.number)
            ):
                raise ValueError(f"Point coordinate {field_name!r} must be numeric.")
            coordinate = float(value)
            if not isfinite(coordinate):
                raise ValueError(f"Point coordinate {field_name!r} must be finite.")
            coordinates.append(coordinate)
        z, y, x = coordinates
        rois.append(
            ROIFractionalZ(z).bind(
                ROI(
                    shapes=[PointShape(y=y, x=x)],
                    metadata={**row, "label": int(label)},
                )
            )
        )
    if not rois:
        raise ValueError("Point ROI ZIP requires at least one measured object.")
    metadata = ImagePayloadMetadata(source_provenance=provenance)
    output = PointROIOutput(
        path=ctx.paths(options).primary_output_path(options),
        content=ROIArchiveSourceMetadata.bind(rois, metadata),
        metadata=metadata,
    )
    # Admit the domain before any persistence or publication uses this output.
    output.source_component_domain
    return [output]


@writer_for(
    SpatialGraphROIOptions,
)
def _write_spatial_graph_roi_zip(
    data: MaterializationValue,
    options: SpatialGraphROIOptions,
    ctx: MaterializationContext,
) -> list[Output]:
    """Write graph edges as feature-bearing polyline ROIs."""

    from polystore.roi import ROI, PolylineShape


    materialization_input = MaterializationInput.from_value(data, options)
    graph = materialization_input.data
    if not isinstance(graph, SpatialGraph):
        raise TypeError(
            "SpatialGraphROIOptions expects a SpatialGraph payload, "
            f"got {type(graph).__name__}."
        )

    source_metadata = ImagePayloadMetadata(
        source_provenance=graph.source_provenance,
        source_voxel_spacing=graph.source_voxel_spacing,
    )
    rois = []
    for edge in graph.edges:
        coordinates = np.asarray(edge.coordinates, dtype=float)
        if coordinates.shape[1] != 2:
            raise ValueError(
                "SpatialGraphROIOptions requires 2D edge coordinates because "
                "ImageJ polyline ROI archives are 2D. Use SWCOptions for 3D graphs."
            )
        segment_lengths = np.linalg.norm(np.diff(coordinates, axis=0), axis=1)
        edge_features = edge.feature_mapping()
        object_subject_metadata: Mapping[str, object] = {}
        object_subject_binding = ctx.output_plan.object_subject_binding()
        if object_subject_binding is not None:
            object_subject_metadata = object_subject_binding.feature_metadata(
                edge_features,
                producer_step_scope_id=ctx.output_plan.producer_step_scope_id,
                producer_step_index=ctx.output_plan.producer_step_index,
            )
        metadata = {
            "label": edge.edge_id,
            "area": 0.0,
            "perimeter": float(np.sum(segment_lengths)),
            "centroid": tuple(float(value) for value in coordinates.mean(axis=0)),
            "graph": graph.name,
            "edge_id": edge.edge_id,
            "source_node_id": edge.source_node_id,
            "target_node_id": edge.target_node_id,
            **edge_features,
            **object_subject_metadata,
        }
        rois.append(
            ROI(
                shapes=[PolylineShape(coordinates=coordinates)],
                metadata=metadata,
            )
        )

    return [
        Output(
            path=ctx.paths(options).primary_output_path(options),
            content=ROIArchiveSourceMetadata.bind(rois, source_metadata),
            metadata=source_metadata,
        )
    ]

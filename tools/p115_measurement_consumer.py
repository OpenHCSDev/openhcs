"""Exercise the migrated benchmark with physical CSV/TIFF and nominal label values."""

from __future__ import annotations

import argparse
import csv
from pathlib import Path

import openhcs
import numpy as np
import tifffile

from arraypipe.equivalence.cells import measurement_numeric_runtime_value, runtime_measurement_cell_signature
from arraypipe.equivalence.feature_projection import (
    RuntimeMeasurementFeatureProjection, RuntimeLongFormMeasurementFeatureProjection,
)
from arraypipe.equivalence.keys import RuntimeMeasurementSubjectKey
from arraypipe.equivalence.policy import RuntimeEquivalencePolicy
from arraypipe.materialization.runtime_export_models import RuntimeExportObservation
from arraypipe.measurements.measurement_declarations import MeasurementScope
from arraypipe.measurements.measurement_row_values import measurement_row_has_long_form_measurement_fields
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField, MeasurementRowValueField
from arraypipe.object_labels.runtime_object_label_domains import (
    ExplicitObjectLabelDomainDeclaration, ObjectLabelDomain, ObjectLabelDomainMetadataStrategy,
)
from arraypipe.object_labels.runtime_object_labels import object_label_value_with_dense_labels
from benchmark.equivalence.measurement_rows import RuntimeMeasurementCellFactProjection
from benchmark.equivalence.outputs import RuntimeOutputSnapshot


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-root', type=Path, required=True)
    args = parser.parse_args()
    root = args.output_root
    root.mkdir(parents=True, exist_ok=True)
    policy = RuntimeEquivalencePolicy()
    subject = RuntimeMeasurementSubjectKey(scope=MeasurementScope.OBJECT, name='cells')
    feature_field = MeasurementRowAxisField.feature_name_field_names_ordered()[0]
    value_field = sorted(MeasurementRowValueField.field_names())[0]
    path = root / 'Cells.csv'
    with path.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=(feature_field, value_field))
        writer.writeheader()
        writer.writerows((
            {feature_field: 'AreaShape_Area', value_field: '1.23456789'},
            {feature_field: 'Intensity_MeanIntensity_DNA', value_field: '-0.0'},
            {feature_field: 'Intensity_MeanIntensity_DNA', value_field: 'nan'},
        ))
    facts = []
    with path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            assert measurement_row_has_long_form_measurement_fields(row)
            assert not measurement_row_has_long_form_measurement_fields({feature_field: row[feature_field]})
            key = RuntimeLongFormMeasurementFeatureProjection(
                row[feature_field], subject, policy=policy, source_name='DNA',
                qualifiers=('scale_3',), known_source_names=('DNA',),
            ).key()
            assert key is not None and 'scale_3' in key.feature_name
            projected = RuntimeMeasurementCellFactProjection().project(key, row[value_field], policy)
            for actual_key, value in projected:
                assert actual_key == key
                assert value == runtime_measurement_cell_signature(row[value_field], policy)
                facts.append((key.to_cache_payload(), value.to_cache_payload()))
            print('CSV FACT', key, projected, 'numeric',
                  measurement_numeric_runtime_value(row[value_field], policy), flush=True)
    field = 'Location_Center_X_Cells'
    wide = RuntimeMeasurementFeatureProjection(
        field, subject, policy=policy, source_name=None, qualifiers=(), known_source_names=(),
    ).key()
    long = RuntimeLongFormMeasurementFeatureProjection(
        field, subject, policy=policy, source_name=None, qualifiers=(), known_source_names=(),
    ).key()
    assert wide is not None and long is not None
    assert not wide.feature_name.endswith('_cells') and long.feature_name.endswith('_cells')
    nested = RuntimeMeasurementCellFactProjection().project(wide, {'AreaShape_Area': np.float32(1.2345678)}, policy)
    assert len(nested) == 1
    exported = RuntimeExportObservation.from_output_paths((path,))
    snapshot = RuntimeOutputSnapshot.from_export_observation(exported)
    assert len(snapshot.tables) == 1 and exported.table_row_counts_by_path[path] == 3
    labels_path = root / 'labels.tif'
    tifffile.imwrite(labels_path, np.array([[0, 1], [3, 0]], dtype=np.uint16))
    pixels = tifffile.imread(labels_path)
    for values, domain, expected in (
        (pixels, ObjectLabelDomain(declared_object_ids=(1, 3)), ((1, 3),)),
        (np.zeros_like(pixels), ObjectLabelDomain(declared_object_count=0), ((),)),
    ):
        nominal = object_label_value_with_dense_labels(
            values, values, domain_declaration=ExplicitObjectLabelDomainDeclaration(domain),
        )
        actual = ObjectLabelDomainMetadataStrategy.for_value(nominal).declared_plane_domains()
        assert actual == expected, (actual, expected)
        print('DECLARED NOMINAL LABEL DOMAIN', type(nominal), actual, flush=True)
    print('PASS actual CSV facts, qualifiers, long/wide suffix distinction, nested NumPy value, '
          'export snapshot, sparse/empty TIFF label domains; bootstrap', openhcs.__file__, flush=True)


if __name__ == '__main__':
    main()

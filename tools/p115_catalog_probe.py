"""Prepare the real candidate catalog and exercise its repaired measurement users."""

import openhcs

import inspect
import json
import numpy as np
from pathlib import Path

from arraypipe.array_callable.registry_service import RegistryService
from arraypipe.agent.services.config_declarations import agent_config_declarations
from arraypipe.agent.services.config_service import ConfigService
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from openhcs.processing.backends.cellprofiler.segmentation.grid_shapes import GridDefinition

print('SOURCE', openhcs.__file__, flush=True)
grid = GridDefinition.from_runtime(
    image_shape=(16, 16), grid=None, grid_rows=2, grid_columns=3,
    x_spacing=4.0, y_spacing=6.0, x_origin=2.0, y_origin=3.0,
)
labels = grid.filled_labels()
if labels.shape != (16, 16) or int(labels.max()) != 6:
    raise RuntimeError('Grid consumer changed its shape or object identities')
print('GRID_CONSUMER', inspect.signature(GridDefinition), np.unique(labels).tolist(), flush=True)
config_receipts = []
service = ConfigService()
for declaration in agent_config_declarations():
    types = declaration.reflected_types()
    if any(issubclass(t, ColumnarRows) for t in types):
        raise RuntimeError('A columnar payload belongs to the admitted config-schema domain')
    schema = service.describe_schema(declaration.config_name)
    config_receipts.append({'declaration': declaration.display_name(), 'fields': len(schema.fields), 'reflected_types': [f'{t.__module__}.{t.__qualname__}' for t in types]})
print('CONFIG_READER_DOMAIN', json.dumps(config_receipts), flush=True)
Path(__file__).with_name('p115-config-reader-domain.json').write_text(json.dumps(config_receipts, indent=2) + '\n')
metadata = RegistryService.prepare_in_current_process(status_callback=lambda text: print('CATALOG', text, flush=True))
print('CATALOG_READY', len(metadata), flush=True)

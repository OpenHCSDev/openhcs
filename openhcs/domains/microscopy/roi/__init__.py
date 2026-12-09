"""ImageJ ROI materialization: archives, point/spatial-graph ROIs, their path and target policies.

The generic materialization core knows nothing about ROIs; these modules register
their options, outputs and writers into its families. Imported from
``openhcs/__init__.py``.
"""
from openhcs.domains.microscopy.roi import writers as writers

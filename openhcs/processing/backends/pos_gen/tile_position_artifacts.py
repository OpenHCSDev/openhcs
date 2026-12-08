"""Shared artifact declaration for ordered, host-valued tile positions.

Positions are signed floating-point (X, Y) pixel offsets in incoming tile order.
The JSON materialization preserves that runtime payload without scaling,
rounding, grid inference, or changing the positions consumed by assemblers.
"""

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.kinds import SpecialArtifactType
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.materialization.options import JsonOptions, NameByArtifactName

TILE_POSITIONS_OUTPUT = ArtifactSpec.output(
    "positions",
    SpecialArtifactType,
    materialization=MaterializationSpec(
        JsonOptions(filename_identity=NameByArtifactName)
    ),
)

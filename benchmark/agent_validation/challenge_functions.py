"""Importable functions used only by complete diagnostic pipeline fixtures."""

from __future__ import annotations

import numpy as np
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.memory import numpy
from skimage.segmentation import expand_labels



@numpy(contract=Pure2DContract)
def expand_labels_without_overlap(
    label_image: np.ndarray,
    radius: int = 1,
) -> np.ndarray:
    """Expand labels by ``radius`` pixels without assigning overlap twice."""

    return expand_labels(label_image, distance=radius)

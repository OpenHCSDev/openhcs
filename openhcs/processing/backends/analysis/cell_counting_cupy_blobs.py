from openhcs.processing.backends.analysis.cell_counting_common import (
    AreaFilter,
    AreaFilterRequest,
    CellCountResult,
    CellDetectionParams,
    DetectionMethod,
)
from arraypipe.util.import_utils import optional_import_placeholder

cp = optional_import_placeholder('cupy')
cucim_feature = optional_import_placeholder('cucim.skimage.feature')


blob_log = cucim_feature.blob_log


blob_dog = cucim_feature.blob_dog


blob_doh = cucim_feature.blob_doh


def _detect_cells_blob_log(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Laplacian of Gaussian blob detection."""
    blobs = blob_log(
        image,
        min_sigma=params.min_sigma,
        max_sigma=params.max_sigma,
        num_sigma=params.num_sigma,
        threshold=params.threshold,
        overlap=params.overlap,
    )

    # Extract positions, areas, and intensities
    positions = []
    areas = []
    intensities = []
    confidences = []

    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))

        # Estimate area from sigma (blob radius ≈ sigma * sqrt(2))
        radius = sigma * cp.sqrt(2)
        area = cp.pi * radius**2
        areas.append(float(area))

        # Sample intensity at blob center
        intensity = float(image[int(y), int(x)])
        intensities.append(intensity)

        # Use sigma as confidence measure (larger blobs = higher confidence)
        confidence = float(sigma / params.max_sigma)
        confidences.append(confidence)

    # Filter by area constraints
    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_LOG.value, *filtered_data, params.as_mapping()
    )


def _detect_cells_blob_dog(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Difference of Gaussian blob detection."""
    blobs = blob_dog(
        image,
        min_sigma=params.min_sigma,
        max_sigma=params.max_sigma,
        threshold=params.threshold,
        overlap=params.overlap,
    )

    # Process similar to blob_log
    positions = []
    areas = []
    intensities = []
    confidences = []

    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))

        radius = sigma * cp.sqrt(2)
        area = cp.pi * radius**2
        areas.append(float(area))

        intensity = float(image[int(y), int(x)])
        intensities.append(intensity)

        confidence = float(sigma / params.max_sigma)
        confidences.append(confidence)

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_DOG.value, *filtered_data, params.as_mapping()
    )


def _detect_cells_blob_doh(
    image: cp.ndarray, slice_idx: int, params: CellDetectionParams
) -> CellCountResult:
    """Detect cells using Determinant of Hessian blob detection."""
    blobs = blob_doh(
        image,
        min_sigma=params.min_sigma,
        max_sigma=params.max_sigma,
        num_sigma=params.num_sigma,
        threshold=params.threshold,
        overlap=params.overlap,
    )

    # Process similar to other blob methods
    positions = []
    areas = []
    intensities = []
    confidences = []

    for blob in blobs:
        y, x, sigma = blob
        positions.append((float(x), float(y)))

        radius = sigma * cp.sqrt(2)
        area = cp.pi * radius**2
        areas.append(float(area))

        intensity = float(image[int(y), int(x)])
        intensities.append(intensity)

        confidence = float(sigma / params.max_sigma)
        confidences.append(confidence)

    filtered_data = (
        AreaFilter()
        .apply(
            AreaFilterRequest.from_measurements(
                positions,
                areas,
                intensities,
                confidences,
                min_area=params.min_cell_area,
                max_area=params.max_cell_area,
            )
        )
        .as_measurement_args()
    )

    return CellCountResult.from_measurements(
        slice_idx, DetectionMethod.BLOB_DOH.value, *filtered_data, params.as_mapping()
    )

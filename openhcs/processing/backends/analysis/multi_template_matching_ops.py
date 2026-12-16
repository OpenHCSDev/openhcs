from __future__ import annotations

from dataclasses import asdict, dataclass, fields
from enum import Enum, IntEnum
from typing import Any, Dict, List, Optional, Tuple

import MTM
import cv2
import numpy as np
from arraypipe.artifacts.main_flow_specs import MainFlowStackOutputSpec
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.specs import ArtifactSpec

from arraypipe.artifacts.kinds import SpecialArtifactType
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import (
    CsvOptions,
    NameByArtifactName,
    TiffStackOptions,
)



class TemplatePaddingMode(Enum):
    """NumPy padding modes supported when stacking template crops."""

    CONSTANT = "constant"
    EDGE = "edge"
    REFLECT = "reflect"
    SYMMETRIC = "symmetric"
    WRAP = "wrap"


class OpenCVTemplateMatchMethod(IntEnum):
    """OpenCV template matching methods accepted by Multi-Template-Matching."""

    SQDIFF = cv2.TM_SQDIFF
    SQDIFF_NORMED = cv2.TM_SQDIFF_NORMED
    CCORR = cv2.TM_CCORR
    CCORR_NORMED = cv2.TM_CCORR_NORMED
    CCOEFF = cv2.TM_CCOEFF
    CCOEFF_NORMED = cv2.TM_CCOEFF_NORMED


@dataclass(frozen=True, slots=True)
class TemplateMatchCsvRow:
    """One materialized template-match observation."""

    slice_index: int
    match_id: str
    bbox_x: int
    bbox_y: int
    bbox_width: int
    bbox_height: int
    confidence_score: float
    template_name: str
    is_best_match: bool
    was_cropped: bool

    @classmethod
    def from_match(
        cls,
        result: TemplateMatchResult,
        match_index: int,
        match,
    ) -> TemplateMatchCsvRow:
        """Project one MTM hit through the declared CSV row shape."""

        if len(match) >= 3:
            template_name, bbox, confidence_score = match[:3]
            bbox_x, bbox_y, bbox_width, bbox_height = (
                bbox if len(bbox) >= 4 else (0, 0, 0, 0)
            )
            is_best_match = match == result.best_match
        else:
            template_name = "malformed_match"
            confidence_score = 0.0
            bbox_x, bbox_y, bbox_width, bbox_height = (0, 0, 0, 0)
            is_best_match = False
        return cls(
            slice_index=result.slice_index,
            match_id=f"slice_{result.slice_index}_match_{match_index}",
            bbox_x=bbox_x,
            bbox_y=bbox_y,
            bbox_width=bbox_width,
            bbox_height=bbox_height,
            confidence_score=confidence_score,
            template_name=template_name,
            is_best_match=is_best_match,
            was_cropped=result.was_cropped,
        )


def _mtm_row_unpacker(result: TemplateMatchResult) -> List[Dict[str, Any]]:
    """Expand one TemplateMatchResult into multiple CSV rows."""
    return [
        asdict(TemplateMatchCsvRow.from_match(result, index, match))
        for index, match in enumerate(result.matches or [])
    ]


@dataclass
class TemplateMatchResult:
    """Results for a single slice template matching operation."""

    slice_index: int
    matches: List[Dict[str, Any]]  # List of hits from MTM.matchTemplates
    best_match: Optional[Dict[str, Any]]  # Best scoring match
    crop_bbox: Optional[Tuple[int, int, int, int]]  # (x, y, width, height) if cropped
    match_score: float
    num_matches: int
    best_rotation_angle: float  # Angle of best matching template
    error_message: Optional[str] = None

    @property
    def was_cropped(self) -> bool:
        """Whether this match produced a crop bounding box."""
        return self.crop_bbox is not None

    def apply_crop(
        self,
        slice_img: np.ndarray,
        *,
        crop_enabled: bool,
        rotate_result: bool,
    ) -> np.ndarray:
        """Apply this match's crop and optional upright rotation to ``slice_img``."""
        if not crop_enabled or self.crop_bbox is None:
            return slice_img
        x, y, w, h = self.crop_bbox
        cropped_slice = slice_img[y : y + h, x : x + w]
        if rotate_result and self.best_rotation_angle != 0:
            cropped_slice = _rotate_image(cropped_slice, -self.best_rotation_angle)
        return cropped_slice

    def applied_from_reference(
        self,
        *,
        slice_index: int,
        reference_channel: int,
    ) -> TemplateMatchResult:
        """Build a derived slice result carrying this reference match's crop."""
        return TemplateMatchResult(
            slice_index=slice_index,
            matches=[],
            best_match=self.best_match,
            crop_bbox=self.crop_bbox,
            match_score=self.match_score,
            num_matches=0,
            best_rotation_angle=self.best_rotation_angle,
            error_message=f"Crop applied from reference channel {reference_channel}",
        )


_TEMPLATE_MATCH_OUTPUTS = (
    MainFlowStackOutputSpec.output(
        "cropped_stack",
        ImageArtifactType,
        materialization=MaterializationSpec(
            TiffStackOptions(
                filename_identity=NameByArtifactName
            )
        ),
    ),
    ArtifactSpec.output(
        "match_results",
        SpecialArtifactType,
        materialization=MaterializationSpec(
            CsvOptions(
                filename_suffix="_mtm_matches.csv",
                filename_identity=NameByArtifactName,
                fields=[field.name for field in fields(TemplateMatchCsvRow)],
                row_unpacker=_mtm_row_unpacker,
            )
        ),
    ),
)


def _create_rotated_templates(
    template: np.ndarray, rotation_range: float, rotation_step: float
) -> List[Tuple[str, np.ndarray]]:
    """Create rotated versions of a template."""
    templates = []

    # Generate rotation angles
    if rotation_range >= 360:
        # Full rotation
        angles = np.arange(0, 360, rotation_step)
    else:
        # Symmetric range around 0
        half_range = rotation_range / 2
        angles = np.arange(-half_range, half_range + rotation_step, rotation_step)

    for angle in angles:
        rotated_template = _rotate_image(template, angle)
        templates.append((f"template_{angle:.1f}", rotated_template))

    return templates


def _rotate_image(image: np.ndarray, angle: float) -> np.ndarray:
    """Rotate an image by the specified angle in degrees."""
    if angle == 0:
        return image

    # Get image center
    center = (image.shape[1] // 2, image.shape[0] // 2)

    # Create rotation matrix
    rotation_matrix = cv2.getRotationMatrix2D(center, angle, 1.0)

    # Calculate new bounding dimensions
    cos_val = np.abs(rotation_matrix[0, 0])
    sin_val = np.abs(rotation_matrix[0, 1])
    new_width = int((image.shape[0] * sin_val) + (image.shape[1] * cos_val))
    new_height = int((image.shape[0] * cos_val) + (image.shape[1] * sin_val))

    # Adjust rotation matrix for new center
    rotation_matrix[0, 2] += (new_width / 2) - center[0]
    rotation_matrix[1, 2] += (new_height / 2) - center[1]

    # Perform rotation
    rotated = cv2.warpAffine(
        image,
        rotation_matrix,
        (new_width, new_height),
        borderMode=cv2.BORDER_CONSTANT,
        borderValue=0,
    )

    return rotated


def _process_single_slice(
    slice_img: np.ndarray,
    template_list: List[Tuple[str, np.ndarray]],
    z_idx: int,
    score_threshold: float,
    max_matches: int,
    crop_margin: int,
    use_best_match_only: bool,
    normalize_input: bool,
    method: OpenCVTemplateMatchMethod = OpenCVTemplateMatchMethod.CCOEFF_NORMED,
) -> TemplateMatchResult:
    """Process a single slice for template matching."""

    # Prepare slice for MTM.
    if normalize_input and slice_img.dtype != np.uint8:
        # Normalize to 0-255 range
        slice_min, slice_max = slice_img.min(), slice_img.max()
        if slice_max > slice_min:
            slice_normalized = (
                (slice_img - slice_min) / (slice_max - slice_min) * 255
            ).astype(np.uint8)
        else:
            slice_normalized = np.zeros_like(slice_img, dtype=np.uint8)
    else:
        slice_normalized = slice_img.astype(np.uint8)

    # Perform template matching - FIXED ARGUMENT ORDER
    hits = MTM.matchTemplates(
        template_list,  # First parameter: listTemplates
        slice_normalized,  # Second parameter: image
        score_threshold=score_threshold,
        maxOverlap=0.25,  # Prevent overlapping matches
        N_object=max_matches,
        method=int(method),
    )

    # Process results
    best_match = None
    crop_bbox = None
    best_rotation_angle = 0.0

    if hits:
        # Sort by score (hits format: [label, bbox, score])
        hits_sorted = sorted(hits, key=lambda x: x[2])
        best_match = hits_sorted[0] if hits_sorted else None

        if best_match and use_best_match_only:
            # Extract rotation angle from template label
            template_label = best_match[0]
            if template_label.startswith("template_"):
                try:
                    best_rotation_angle = float(template_label.split("_")[1])
                except (IndexError, ValueError):
                    best_rotation_angle = 0.0

            # Extract bounding box (x, y, width, height)
            bbox = best_match[1]
            x, y, w, h = bbox

            # Apply margin and clamp to image bounds
            x_start = max(0, x - crop_margin)
            y_start = max(0, y - crop_margin)
            x_end = min(slice_img.shape[1], x + w + crop_margin)
            y_end = min(slice_img.shape[0], y + h + crop_margin)

            crop_bbox = (x_start, y_start, x_end - x_start, y_end - y_start)

    # Create result
    return TemplateMatchResult(
        slice_index=z_idx,
        matches=hits,
        best_match=best_match,
        crop_bbox=crop_bbox,
        match_score=best_match[2] if best_match else 0.0,
        num_matches=len(hits),
        best_rotation_angle=best_rotation_angle,
    )


def _stack_with_padding(
    cropped_slices: List[np.ndarray],
    pad_mode: TemplatePaddingMode,
) -> np.ndarray:
    """Stack cropped slices with padding to ensure consistent dimensions."""

    if not cropped_slices:
        raise ValueError("No cropped slices to stack")

    # Find maximum dimensions
    max_h = max(slice_arr.shape[0] for slice_arr in cropped_slices)
    max_w = max(slice_arr.shape[1] for slice_arr in cropped_slices)

    # Pad all slices to same size
    padded_slices = []
    for slice_arr in cropped_slices:
        h, w = slice_arr.shape
        pad_h = max_h - h
        pad_w = max_w - w

        if pad_h > 0 or pad_w > 0:
            # Pad with specified mode
            pad_width = ((0, pad_h), (0, pad_w))
            if pad_mode is TemplatePaddingMode.CONSTANT:
                padded = np.pad(
                    slice_arr,
                    pad_width,
                    mode=pad_mode.value,
                    constant_values=0,
                )
            else:
                padded = np.pad(slice_arr, pad_width, mode=pad_mode.value)
        else:
            padded = slice_arr

        padded_slices.append(padded)

    # Stack into 3D array
    return np.stack(padded_slices, axis=0)


def _load_rotated_templates(
    template_path: Any,
    rotation_range: float,
    rotation_step: float,
) -> List[Tuple[str, np.ndarray]]:
    """Load a grayscale template image and expand it into rotated variants when requested."""
    template = cv2.imread(template_path, cv2.IMREAD_GRAYSCALE)
    if template is None:
        raise ValueError(f"Could not load template image from {template_path}")
    if rotation_range > 0:
        return _create_rotated_templates(template, rotation_range, rotation_step)
    return [("template_0", template)]


def _apply_reference_crop_to_channels(
    image_stack: np.ndarray,
    reference_result: TemplateMatchResult,
    reference_channel: int,
    target_channels: List[int],
    *,
    crop_enabled: bool,
    rotate_result: bool,
    pad_mode: TemplatePaddingMode,
) -> Tuple[np.ndarray, List[TemplateMatchResult]]:
    """Apply a reference channel's match crop across ``target_channels`` and stack."""
    cropped_slices = []
    match_results = []
    for ch in target_channels:
        match_results.append(
            reference_result
            if ch == reference_channel
            else reference_result.applied_from_reference(
                slice_index=ch,
                reference_channel=reference_channel,
            )
        )
        cropped_slices.append(
            reference_result.apply_crop(
                image_stack[ch],
                crop_enabled=crop_enabled,
                rotate_result=rotate_result,
            )
        )
    if crop_enabled and cropped_slices:
        return _stack_with_padding(cropped_slices, pad_mode), match_results
    return image_stack[target_channels], match_results

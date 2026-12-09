from __future__ import annotations

import math
from typing import Dict, List, Optional, Tuple

from arraypipe.payload.vfs_protocol import DatasetInputFile

from arraypipe.util.lazy_gpu_imports import torch
from openhcs.core.memory import torch as torch_backend_func
from openhcs.processing.backends.assemblers.self_supervised_stitcher_models import (
    FeatureEncoder,
    HomographyPredictionNet,
    barlow_twins_loss,
    geometry_consistency_loss,
    get_adjacency_from_layout,
    optimize_pose_graph,
    photometric_loss,
    warp_tile_homography,
)
# --- Helper Modules and Functions (Placeholders or Simplified) ---


# --- Main Stitcher Function ---
@torch_backend_func
def self_supervised_stitcher_func(
    tile_stack: torch.Tensor,  # shape: [Z, Y, X]
    *,
    tile_shape_override: Optional[Tuple[int, int]] = None,  # (tile_height, tile_width)
    layout_shape_override: Optional[Tuple[int, int]] = None,  # (rows, cols)
    learn: bool = False,
    num_train_iterations: int = 100,  # Only if learn=True
    overlap_percent: float = 0.1,  # For global transform normalization
    return_homographies: bool = False,
    # For pre-trained model paths
    encoder_path: Optional[DatasetInputFile] = None,
    homography_net_path: Optional[DatasetInputFile] = None,
) -> torch.Tensor | Tuple[torch.Tensor, torch.Tensor]:
    """
    Self-supervised image stitching module.
    Learns relative alignment of tiles using unsupervised geometry matching.
    Infers pairwise transformations and composes them into global tile offsets (x, y).

    Args:
        tile_shape_override: Optional ``(height, width)`` used for tile geometry; defaults to the observed tile dimensions.
        layout_shape_override: Optional ``(rows, columns)`` layout that must contain every tile; otherwise a near-square layout is inferred.
        learn: Train feature and homography networks from adjacent tiles when true; otherwise use the overlap-based grid layout.
        num_train_iterations: Number of alignment training iterations when ``learn`` is enabled.
        overlap_percent: Fractional tile overlap used to initialise or construct grid translations.
        return_homographies: Include one normalised ``3 x 3`` global homography per tile in the return value.
        encoder_path: Reserved path for pretrained encoder weights; the current implementation does not load it.
        homography_net_path: Reserved path for pretrained homography-network weights; the current implementation does not load it.

    Returns:
        A position tensor of shape ``[1, Z, 2]``. When
        ``return_homographies`` is enabled, returns that tensor together with
        global homographies of shape ``[Z, 3, 3]``.
    """
    device = tile_stack.device
    Z, Y, X = tile_stack.shape

    if Z == 0:
        empty_positions = torch.empty((1, 0, 2), device=device, dtype=torch.float32)
        if return_homographies:
            empty_homographies = torch.empty(
                (0, 3, 3), device=device, dtype=torch.float32
            )
            return empty_positions, empty_homographies
        return empty_positions

    # 1. Input Description & Defaults
    tile_shape: Tuple[int, int] = tile_shape_override if tile_shape_override else (Y, X)
    H_tile, W_tile = tile_shape

    if layout_shape_override:
        layout_rows, layout_cols = layout_shape_override
        if layout_rows * layout_cols < Z:
            raise ValueError(
                f"Provided layout_shape {layout_shape_override} is too small for {Z} tiles."
            )
    else:
        # Infer layout_shape to be as square as possible
        layout_rows = math.ceil(math.sqrt(Z))
        layout_cols = math.ceil(Z / layout_rows)
        # Ensure it's at least Z
        while layout_rows * layout_cols < Z:
            layout_cols += 1  # or layout_rows, depending on preference for aspect ratio

    layout_shape: Tuple[int, int] = (layout_rows, layout_cols)

    print(
        f"Using tile_shape: {tile_shape}, layout_shape: {layout_shape} for {Z} tiles."
    )

    # 2. Tile Reshaping
    # Reshape [Z, Y, X] -> [Z, 1, H_tile, W_tile] for CNN
    tiles_for_cnn = tile_stack.unsqueeze(1).float()  # Add channel dim

    # Create a 2D grid representation of tiles for adjacency
    # Pad tile_stack if Z < layout_rows * layout_cols
    num_layout_slots = layout_rows * layout_cols
    if Z < num_layout_slots:
        padding_count = num_layout_slots - Z
        padding_tensor = torch.zeros(
            padding_count, Y, X, device=device, dtype=tile_stack.dtype
        )
        padded_tile_stack = torch.cat((tile_stack, padding_tensor), dim=0)
    else:
        padded_tile_stack = tile_stack

    tile_grid = padded_tile_stack.view(layout_rows, layout_cols, Y, X)

    # 3. Feature Encoder
    feature_encoder = FeatureEncoder().to(device)
    if learn:
        feature_encoder.train()
    else:
        feature_encoder.eval()

    # 4. Unsupervised Alignment (AltO-inspired)
    # This is a highly complex part. Placeholder logic:

    # Store pairwise homographies, e.g., from tile i to tile j
    pairwise_H_matrices: Dict[Tuple[int, int], torch.Tensor] = {}
    # global_transforms will be populated by pose graph optimization or fallback
    global_transforms: List[torch.Tensor] = [
        torch.eye(3, device=device) for _ in range(Z)
    ]

    if learn:
        print("Starting learning phase for pairwise alignments...")
        dummy_features = feature_encoder(tiles_for_cnn[:1])
        feature_dim_encoder = dummy_features.shape[1]
        homography_net = HomographyPredictionNet(feature_dim_encoder).to(device)
        optimizer = torch.optim.Adam(
            list(feature_encoder.parameters()) + list(homography_net.parameters()),
            lr=1e-4,
        )

        # Get adjacent pairs based on layout
        adjacent_tile_pairs = get_adjacency_from_layout(
            layout_rows, layout_cols, Z, device
        )

        if Z > 1 and not adjacent_tile_pairs:
            print(
                "Warning: No adjacent pairs from layout for training, using sequential pairs as fallback."
            )
            for i_rand_pair in range(Z - 1):  # Create simple chain pairs
                adjacent_tile_pairs.append(
                    tuple(sorted((i_rand_pair, i_rand_pair + 1)))
                )
            adjacent_tile_pairs = sorted(list(set(adjacent_tile_pairs)))

        for iter_idx in range(num_train_iterations):
            optimizer.zero_grad()
            total_loss_iter = torch.tensor(0.0, device=device)

            if not adjacent_tile_pairs or Z < 2:
                print("Not enough tiles or pairs for training iteration.")
                break

            # Create batches from adjacent_tile_pairs
            # For simplicity, process a few pairs per iteration or all if few
            # Ensure num_pairs_batch is at least 1 if adjacent_tile_pairs is not empty
            num_pairs_in_batch = (
                min(len(adjacent_tile_pairs), 8) if adjacent_tile_pairs else 0
            )
            if num_pairs_in_batch == 0:
                print("No pairs to process in this iteration.")
                continue

            # Use randint for memory efficiency (though len(adjacent_tile_pairs) is typically small)
            current_batch_pairs_indices = torch.randint(
                0, len(adjacent_tile_pairs), (num_pairs_in_batch,)
            )

            batch_idx1_list = []
            batch_idx2_list = []
            for perm_idx in current_batch_pairs_indices:
                p1, p2 = adjacent_tile_pairs[perm_idx.item()]
                batch_idx1_list.append(p1)
                batch_idx2_list.append(p2)

            idx1 = torch.tensor(batch_idx1_list, device=device, dtype=torch.long)
            idx2 = torch.tensor(batch_idx2_list, device=device, dtype=torch.long)

            tiles1_batch = tiles_for_cnn[idx1]
            tiles2_batch = tiles_for_cnn[idx2]

            features1 = feature_encoder(tiles1_batch)
            features2 = feature_encoder(tiles2_batch)

            H_12 = homography_net(features1, features2)  # tile2 -> tile1
            H_21 = homography_net(features2, features1)  # tile1 -> tile2

            # Store these for later graph optimization
            for i_pair in range(idx1.shape[0]):
                p_idx1, p_idx2 = idx1[i_pair].item(), idx2[i_pair].item()
                pairwise_H_matrices[(p_idx1, p_idx2)] = H_12[
                    i_pair
                ].detach()  # H mapping p_idx2 to p_idx1 frame
                pairwise_H_matrices[(p_idx2, p_idx1)] = H_21[
                    i_pair
                ].detach()  # H mapping p_idx1 to p_idx2 frame

            loss_bt = barlow_twins_loss(
                features1.mean(dim=[2, 3]), features2.mean(dim=[2, 3])
            )
            loss_geom = geometry_consistency_loss(H_12, H_21)

            # TODO: For photometric loss, consider replacing grid_sample in warp_tile_homography
            # with GPU-efficient tensor tiling (block aggregation) for significant speedup,
            # especially if overlap regions are known or can be estimated.
            tiles2_warped_to_1 = torch.stack(
                [
                    warp_tile_homography(
                        tiles2_batch[i].unsqueeze(0), H_12[i].unsqueeze(0), tile_shape
                    )
                    for i in range(tiles2_batch.shape[0])
                ]
            ).squeeze(1)
            loss_photo = photometric_loss(tiles2_warped_to_1, tiles1_batch)

            loss_total_batch = loss_bt + loss_geom + loss_photo
            loss_total_batch.backward()
            optimizer.step()
            total_loss_iter = total_loss_iter + loss_total_batch.detach()

            if (
                num_pairs_in_batch > 0
                and (iter_idx + 1) % max(1, (num_train_iterations // 10)) == 0
            ):
                print(
                    f"Iter {iter_idx+1}/{num_train_iterations}, Loss: {total_loss_iter.item() / num_pairs_in_batch:.4f}"
                )

        print("Learning phase finished.")
        # 5. Graph-Based Global Alignment (after learning all pairwise)
        # Ensure all necessary pairs for graph are computed if not covered by training batches
        with torch.no_grad():
            feature_encoder.eval()
            homography_net.eval()
            all_tile_features_final = feature_encoder(tiles_for_cnn[:Z])

            all_graph_pairs = get_adjacency_from_layout(
                layout_rows, layout_cols, Z, device
            )
            # Optionally add more pairs (e.g., random, next-nearest) for graph robustness
            # ... (logic for adding more pairs can be inserted here) ...

            for p1_g, p2_g in all_graph_pairs:
                # Only compute if not already in pairwise_H_matrices from training
                if (p1_g, p2_g) not in pairwise_H_matrices:
                    feat1_g = all_tile_features_final[p1_g].unsqueeze(0)
                    feat2_g = all_tile_features_final[p2_g].unsqueeze(0)
                    H_p1_p2 = homography_net(feat1_g, feat2_g).squeeze(
                        0
                    )  # p2 -> p1 frame
                    pairwise_H_matrices[(p1_g, p2_g)] = H_p1_p2
                if (p2_g, p1_g) not in pairwise_H_matrices:  # And the reverse
                    feat1_g = all_tile_features_final[p1_g].unsqueeze(0)
                    feat2_g = all_tile_features_final[p2_g].unsqueeze(0)
                    H_p2_p1 = homography_net(feat2_g, feat1_g).squeeze(
                        0
                    )  # p1 -> p2 frame
                    pairwise_H_matrices[(p2_g, p1_g)] = H_p2_p1

        # Initial global transforms for optimization (e.g., identity or grid-based estimate)
        initial_transforms_for_opt = [torch.eye(3, device=device) for _ in range(Z)]
        # A simple grid layout can be a better start than pure identity for all
        for i_init in range(Z):
            row_idx_init, col_idx_init = i_init // layout_cols, i_init % layout_cols
            dx_init = col_idx_init * W_tile * (1.0 - overlap_percent)
            dy_init = row_idx_init * H_tile * (1.0 - overlap_percent)
            translate_matrix_init = torch.eye(3, device=device)
            translate_matrix_init[0, 2] = dx_init
            translate_matrix_init[1, 2] = dy_init
            initial_transforms_for_opt[i_init] = translate_matrix_init

        global_transforms = optimize_pose_graph(
            pairwise_H_matrices, Z, device, initial_transforms_for_opt
        )

    else:  # learn=False
        print("Inference mode: Using placeholder global transforms (grid layout).")
        # TODO: Load pre-trained feature_encoder and homography_net
        # For now, use a simple grid layout for global transforms
        for i in range(Z):
            row_idx = i // layout_cols
            col_idx = i % layout_cols
            dx = col_idx * W_tile * (1.0 - overlap_percent)  # Assume some overlap
            dy = row_idx * H_tile * (1.0 - overlap_percent)

            translate_matrix = torch.eye(3, device=device)
            translate_matrix[0, 2] = dx
            translate_matrix[1, 2] = dy
            global_transforms[i] = translate_matrix

    # 5. Graph-Based Global Alignment
    # TODO: Implement a proper graph solver (e.g., spring model or least-squares on H_matrices)
    # This step would refine `global_transforms`. The current `global_transforms` are placeholders.
    print("Graph-Based Global Alignment: SKIPPED (using placeholder transforms).")

    # 6. Finalize Global Transforms and Extract Positions
    # The global_transforms list currently holds [3,3] homography matrices for each tile,
    # mapping its local coordinates to a common global frame.
    # We need to ensure the coordinate system's origin (0,0) is sensible,
    # e.g., the top-leftmost point of the stitched layout.

    # Transform corners of all tiles to the current global frame to find bounds
    all_corners_global_frame = []
    # Define corners of a tile in its local coordinate system (homogeneous)
    # (0,0), (W-1,0), (0,H-1), (W-1,H-1)
    tile_local_corners_homog = torch.tensor(
        [
            [0, W_tile - 1, 0, W_tile - 1],  # x-coordinates
            [0, 0, H_tile - 1, H_tile - 1],  # y-coordinates
            [1, 1, 1, 1],  # w-coordinates
        ],
        dtype=torch.float32,
        device=device,
    )  # Shape: [3, 4]

    for i in range(Z):
        H_global_i = global_transforms[i]  # Shape [3, 3]
        # Transform local corners to global frame: H_global @ local_corners
        corners_transformed_homog_i = (
            H_global_i @ tile_local_corners_homog
        )  # Shape [3, 4]

        # Perspective divide (x/w, y/w)
        w_coords_i = corners_transformed_homog_i[2, :]
        # Avoid division by zero for w: if w is close to 0, it's problematic.
        # For affine transforms (like translation used in placeholder), w is always 1.
        # For full homographies, w can vary.
        safe_w_coords_i = torch.where(
            torch.abs(w_coords_i) < 1e-6,
            torch.sign(w_coords_i) * 1e-6 + 1e-9,
            w_coords_i,
        )

        corners_global_frame_i = (
            corners_transformed_homog_i[:2, :] / safe_w_coords_i
        )  # Shape [2, 4] (x,y)
        all_corners_global_frame.append(corners_global_frame_i)

    all_corners_stacked = torch.cat(all_corners_global_frame, dim=1)  # Shape [2, Z*4]

    # Find min x and min y to define the top-left of the bounding box of all tiles
    min_global_coords = torch.min(
        all_corners_stacked, dim=1
    ).values  # Shape [2] (min_x, min_y)

    # Create an offset matrix to shift the entire layout so that min_global_coords becomes (0,0)
    offset_x_to_origin = -min_global_coords[0]
    offset_y_to_origin = -min_global_coords[1]

    normalization_offset_matrix = torch.eye(3, device=device)
    normalization_offset_matrix[0, 2] = offset_x_to_origin
    normalization_offset_matrix[1, 2] = offset_y_to_origin

    # Apply this normalization to all global transforms
    final_global_transforms_list = []
    for i in range(Z):
        final_H_i = normalization_offset_matrix @ global_transforms[i]
        final_global_transforms_list.append(final_H_i)

    # Extract (x, y) positions (top-left corner of each tile) from the final homographies
    # The translation part of H (H[0,2], H[1,2]) gives the position of the tile's origin (0,0)
    # in the global (canvas) frame.
    tile_positions_xy = torch.stack(
        [H[0:2, 2] for H in final_global_transforms_list], dim=0
    )  # Shape [Z, 2]

    # Reshape to [1, Z, 2] as per output spec
    output_positions = tile_positions_xy.unsqueeze(0)

    if return_homographies:
        # Stack the list of [3,3] homography tensors into a single [Z, 3, 3] tensor
        output_homographies = torch.stack(final_global_transforms_list, dim=0)
        return output_positions, output_homographies
    return output_positions

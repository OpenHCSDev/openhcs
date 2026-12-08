from __future__ import annotations

from typing import Dict, List, Optional, Tuple

from openhcs.core.util.lazy_gpu_imports import torch
from openhcs.utils.import_utils import create_placeholder_class, optional_import_or_none

# Import torch modules as optional dependencies
nn = optional_import_or_none("torch.nn") if torch else None


F = optional_import_or_none("torch.nn.functional") if torch else None


models = (
    optional_import_or_none("torchvision.models")
    if optional_import_or_none("torchvision") is not None
    else None
)


nnModule = create_placeholder_class(
    "Module",  # Name for the placeholder if generated
    base_class=nn.Module if nn else None,
    required_library="PyTorch",
)


class FeatureEncoder(nnModule):
    def __init__(self, pretrained: bool = True):
        super().__init__()
        resnet = models.resnet18(
            weights=models.ResNet18_Weights.DEFAULT if pretrained else None
        )
        # Modify ResNet for grayscale input (1 channel)
        self.conv1 = nn.Conv2d(1, 64, kernel_size=7, stride=2, padding=3, bias=False)
        if pretrained:
            # Adapt weights from RGB to grayscale for the first layer if possible
            # Simple averaging of RGB weights:
            rgb_weights = resnet.conv1.weight.data
            self.conv1.weight.data = rgb_weights.mean(dim=1, keepdim=True)

        self.bn1 = resnet.bn1
        self.relu = resnet.relu
        self.maxpool = resnet.maxpool
        self.layer1 = resnet.layer1
        self.layer2 = resnet.layer2
        self.layer3 = resnet.layer3
        # self.layer4 = resnet.layer4 # Often excluded for smaller feature maps in stitching

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x = self.conv1(x)
        x = self.bn1(x)
        x = self.relu(x)
        x = self.maxpool(x)
        x = self.layer1(x)
        x = self.layer2(x)
        x = self.layer3(x)
        # x = self.layer4(x)
        return x


class HomographyPredictionNet(nnModule):
    def __init__(self, feature_dim: int):
        super().__init__()
        # Placeholder: A simple network to predict 8 parameters for homography (last one is 1)
        # Input would be concatenated features of two tiles
        self.fc = nn.Sequential(
            nn.Linear(
                feature_dim * 2, 512
            ),  # Assuming features are flattened and concatenated
            nn.ReLU(),
            nn.Linear(512, 256),
            nn.ReLU(),
            nn.Linear(256, 8),  # For du, dv parameters of homography matrix corners
        )
        # Initialize weights to output near-identity transform initially
        # For du, dv, this means initializing biases to zero.
        # The last layer's weights should also be small.
        for m in self.fc:
            if isinstance(m, nn.Linear):
                nn.init.zeros_(m.bias)
                nn.init.xavier_uniform_(m.weight, gain=0.01)

    def forward(self, features1: torch.Tensor, features2: torch.Tensor) -> torch.Tensor:
        # Assuming features1, features2 are [B, C, Hf, Wf]
        # Flatten and concatenate
        batch_size = features1.shape[0]
        flat_features1 = features1.mean(
            dim=[2, 3]
        )  # Global average pooling as a simple feature vector
        flat_features2 = features2.mean(dim=[2, 3])

        combined_features = torch.cat((flat_features1, flat_features2), dim=1)
        params_8 = self.fc(combined_features)  # [B, 8]

        # Construct 3x3 homography matrix from 8 parameters
        # H = [[h00, h01, h02], [h10, h11, h12], [h20, h21, 1]]
        # params_8 = [h00-1, h01, h02, h10, h11-1, h12, h20, h21] (delta from identity)
        homography = torch.eye(3, device=params_8.device).repeat(batch_size, 1, 1)
        homography[:, 0, 0] += params_8[:, 0]
        homography[:, 0, 1] = params_8[:, 1]
        homography[:, 0, 2] = params_8[:, 2]
        homography[:, 1, 0] = params_8[:, 3]
        homography[:, 1, 1] += params_8[:, 4]
        homography[:, 1, 2] = params_8[:, 5]
        homography[:, 2, 0] = params_8[:, 6]
        homography[:, 2, 1] = params_8[:, 7]
        # homography[:, 2, 2] is already 1
        return homography


def barlow_twins_loss(
    z1: torch.Tensor, z2: torch.Tensor, lambda_coeff: float = 5e-3
) -> torch.Tensor:
    # Placeholder for Barlow Twins loss
    # z1, z2 are [B, FeatureDim]
    # Normalize features
    z1_norm = (z1 - z1.mean(dim=0)) / (z1.std(dim=0) + 1e-5)
    z2_norm = (z2 - z2.mean(dim=0)) / (z2.std(dim=0) + 1e-5)

    N, D = z1_norm.shape
    c = (z1_norm.T @ z2_norm) / N  # Cross-correlation matrix

    on_diag = torch.diagonal(c).add_(-1).pow_(2).sum()
    off_diag = (
        c.masked_fill(torch.eye(D, device=c.device, dtype=torch.bool), 0).pow_(2).sum()
    )
    loss = on_diag + lambda_coeff * off_diag
    return loss


def geometry_consistency_loss(H_ab: torch.Tensor, H_ba: torch.Tensor) -> torch.Tensor:
    # H_ab: transform from b to a, H_ba: transform from a to b
    # H_ab @ H_ba should be close to Identity
    identity = torch.eye(3, device=H_ab.device).unsqueeze(0).repeat(H_ab.shape[0], 1, 1)
    product = H_ab @ H_ba
    loss = F.mse_loss(product, identity)
    return loss


def photometric_loss(
    tile_warped: torch.Tensor, tile_target: torch.Tensor
) -> torch.Tensor:
    return F.l1_loss(tile_warped, tile_target)


def warp_tile_homography(
    tile: torch.Tensor, H: torch.Tensor, output_shape: Tuple[int, int]
) -> torch.Tensor:
    """Warps a tile using a homography.
    tile: [1, 1, H_in, W_in]
    H: [1, 3, 3] homography matrix
    output_shape: (H_out, W_out)
    """
    H_out, W_out = output_shape
    # Create grid for sampling
    grid_y, grid_x = torch.meshgrid(
        torch.linspace(-1, 1, H_out, device=tile.device),
        torch.linspace(-1, 1, W_out, device=tile.device),
        indexing="ij",
    )
    grid = torch.stack(
        (grid_x, grid_y, torch.ones_like(grid_x)), dim=-1
    )  # [H_out, W_out, 3]
    grid = grid.view(1, H_out * W_out, 3)  # [1, H_out*W_out, 3]

    # We need to warp from output grid to input tile's coordinate system.
    # So we need H_inv. If H transforms points from tile_src to tile_dst,
    # grid_sample needs a grid in tile_src's coordinates.
    # If H maps tile_src to tile_dst, then H_inv maps tile_dst (output) to tile_src (input).
    try:
        H_inv = torch.inverse(H)
    except RuntimeError:  # Singular matrix
        H_inv = H  # Fallback, or handle error
        print("Warning: Singular homography matrix encountered during inverse.")

    # Transform grid points
    # grid_transformed = grid @ H_inv.transpose(1, 2) # [1, H_out*W_out, 3]
    # grid_transformed = torch.matmul(grid, H_inv.transpose(1,2))
    grid_transformed = torch.bmm(grid, H_inv.transpose(1, 2))

    # Normalize to [-1, 1] for grid_sample
    # grid_transformed[:, :, 0] = grid_transformed[:, :, 0] / grid_transformed[:, :, 2] # x' = x/w
    # grid_transformed[:, :, 1] = grid_transformed[:, :, 1] / grid_transformed[:, :, 2] # y' = y/w

    # Avoid division by zero or very small w
    w_coords = grid_transformed[:, :, 2].unsqueeze(2)
    safe_w_coords = torch.where(
        torch.abs(w_coords) < 1e-6, torch.sign(w_coords) * 1e-6 + 1e-9, w_coords
    )

    grid_transformed_normalized = (
        grid_transformed[:, :, :2] / safe_w_coords
    )  # [1, H_out*W_out, 2]

    # Reshape for grid_sample
    sampling_grid = grid_transformed_normalized.view(
        1, H_out, W_out, 2
    )  # [B, H_out, W_out, 2] (x,y order)

    warped_tile = F.grid_sample(
        tile, sampling_grid, mode="bilinear", padding_mode="zeros", align_corners=False
    )
    return warped_tile


def get_adjacency_from_layout(
    layout_rows: int, layout_cols: int, num_tiles: int, device: torch.device
) -> List[Tuple[int, int]]:
    """
    Generates a list of adjacent tile index pairs based on a grid layout.
    Considers 4-connectivity (up, down, left, right).
    """
    adjacency_pairs = []
    for r in range(layout_rows):
        for c in range(layout_cols):
            current_idx = r * layout_cols + c
            if current_idx >= num_tiles:
                continue

            # Check right neighbor
            if c + 1 < layout_cols:
                right_idx = r * layout_cols + (c + 1)
                if right_idx < num_tiles:
                    adjacency_pairs.append(tuple(sorted((current_idx, right_idx))))

            # Check bottom neighbor
            if r + 1 < layout_rows:
                bottom_idx = (r + 1) * layout_cols + c
                if bottom_idx < num_tiles:
                    adjacency_pairs.append(tuple(sorted((current_idx, bottom_idx))))

    # Remove duplicates that might arise from sorted tuples if order doesn't matter for pairs
    return sorted(list(set(adjacency_pairs)))


def optimize_pose_graph(
    pairwise_homographies: Dict[Tuple[int, int], torch.Tensor],
    num_tiles: int,
    device: torch.device,
    initial_global_transforms: Optional[List[torch.Tensor]] = None,
) -> List[torch.Tensor]:
    """
    Placeholder for pose graph optimization.
    Takes pairwise homographies and refines global tile transforms.
    Returns a list of [3,3] global homography matrices for each tile.
    """
    print("Pose Graph Optimization: SKIPPED (using initial/placeholder transforms).")
    # TODO: Implement actual pose graph optimization (e.g., using least squares on log-transforms, or a spring model).
    # For now, if initial_global_transforms are provided, use them, otherwise return identity.
    if initial_global_transforms:
        if len(initial_global_transforms) == num_tiles:
            return initial_global_transforms

    # Fallback to identity if no initial transforms or mismatch
    global_transforms = [torch.eye(3, device=device) for _ in range(num_tiles)]
    if num_tiles > 0:  # Anchor the first tile
        global_transforms[0] = torch.eye(3, device=device)

    # Simplistic chaining if pairwise_homographies were available (illustrative, not robust)
    # This part should be replaced by a real graph solver.
    # Example: if H_ij transforms tile j to tile i's frame.
    # for i in range(1, num_tiles):
    #     if (i-1, i) in pairwise_homographies:
    #         H_prev_curr = pairwise_homographies[(i-1,i)] # H that maps tile i to tile i-1 frame
    #         global_transforms[i] = global_transforms[i-1] @ torch.inverse(H_prev_curr)
    #     elif (i, i-1) in pairwise_homographies:
    #         H_curr_prev = pairwise_homographies[(i,i-1)] # H that maps tile i-1 to tile i frame
    #         global_transforms[i] = global_transforms[i-1] @ H_curr_prev

    return global_transforms

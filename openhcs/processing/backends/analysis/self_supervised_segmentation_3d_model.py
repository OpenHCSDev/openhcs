"""3D encoder/decoder networks and contrastive training helpers for self-supervised segmentation."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple, Union

from arraypipe.util.lazy_gpu_imports import torch
from arraypipe.util.import_utils import create_placeholder_class, optional_import_or_none
from openhcs.domains.microscopy.geometry import SpatialExtentYXFields
from openhcs.processing.backends.torch_projections import TorchVolumeProjectionFields

nn = optional_import_or_none("torch.nn") if torch else None


F = optional_import_or_none("torch.nn.functional") if torch else None


nnModule = create_placeholder_class(
    "Module",  # Name for the placeholder if generated
    base_class=nn.Module if nn else None,
    required_library="PyTorch",
)


@dataclass(frozen=True, slots=True)
class SegmentationVolumeProjection(
    SpatialExtentYXFields,
    TorchVolumeProjectionFields,
):
    """Normalize supported 3D/4D/5D volumes to [B, C, D, H, W]."""

    depth: int

    @classmethod
    def from_volume(cls, image_volume: torch.Tensor) -> SegmentationVolumeProjection:
        volume = image_volume.float()
        if volume.ndim == 3:
            depth, height, width = volume.shape
            return cls(
                original_ndim=3,
                depth=depth,
                height=height,
                width=width,
                volume=volume.unsqueeze(0).unsqueeze(0),
            )
        if volume.ndim == 4:
            _, depth, height, width = volume.shape
            return cls(
                original_ndim=4,
                depth=depth,
                height=height,
                width=width,
                volume=volume.unsqueeze(1),
            )
        if volume.ndim == 5:
            _, _, depth, height, width = volume.shape
            return cls(
                original_ndim=5,
                depth=depth,
                height=height,
                width=width,
                volume=volume,
            )
        raise ValueError(f"image_volume must be 3D, 4D or 5D. Got {image_volume.ndim}D")

    def restore_mask_shape(self, segmentation_mask: torch.Tensor) -> torch.Tensor:
        if self.original_ndim == 3:
            return segmentation_mask
        if self.original_ndim == 4:
            return segmentation_mask.unsqueeze(0)
        return segmentation_mask.unsqueeze(0).unsqueeze(0)


class Encoder3D(nnModule):
    def __init__(self, in_channels=1, features=(32, 64), embedding_dim=128):
        super().__init__()
        self.conv1 = nn.Conv3d(in_channels, features[0], kernel_size=3, padding=1)
        self.conv2 = nn.Conv3d(features[0], features[1], kernel_size=3, padding=1)
        # Stride in conv layers can reduce spatial dimensions before pooling
        # For simplicity here, keeping full spatial resolution until pooling
        self.pool = nn.AdaptiveAvgPool3d((1, 1, 1))
        self.fc = nn.Linear(features[1], embedding_dim)
        self.features_channels_before_pool = features[
            1
        ]  # To know feature depth for K-Means

    def forward(
        self, x: torch.Tensor, return_features_before_pool: bool = False
    ) -> Union[torch.Tensor, Tuple[torch.Tensor, torch.Tensor]]:
        # x: [B, 1, D, H, W]
        features_conv1 = F.relu(self.conv1(x))
        features_conv2 = F.relu(self.conv2(features_conv1))  # [B, features[1], D, H, W]

        pooled_features = self.pool(features_conv2)  # [B, features[1], 1, 1, 1]
        flattened_features = torch.flatten(pooled_features, 1)  # [B, features[1]]
        embedding = self.fc(flattened_features)  # [B, embedding_dim]
        normalized_embedding = F.normalize(embedding, p=2, dim=1)

        if return_features_before_pool:
            return (
                normalized_embedding,
                features_conv2,
            )  # Return features from last conv layer
        return normalized_embedding


class Decoder3D(nnModule):
    def __init__(
        self,
        embedding_dim=128,
        features=(64, 32),
        out_channels=1,
        patch_size_dhw=(64, 64, 64),
    ):
        super().__init__()
        self.patch_d, self.patch_h, self.patch_w = patch_size_dhw

        # Determine initial dimensions for unflattening.
        # This depends on the encoder's spatial reduction. If encoder doesn't reduce much,
        # these initial dimensions might need to be larger or upsampling more aggressive.
        # Assuming encoder's convs are padding=1, kernel=3, stride=1, spatial dim is preserved.
        # If encoder had pooling/strides, this would need to match the smallest feature map size.
        # For simplicity, let's assume the decoder reconstructs to the patch size directly
        # from a smaller latent representation.
        # A common strategy is to project embedding to features * D/s * H/s * W/s where s is total downsample factor.
        # Here, let's make it simple: project to features[0] * small_d * small_h * small_w
        self.init_d, self.init_h, self.init_w = (
            patch_size_dhw[0] // 4,
            patch_size_dhw[1] // 4,
            patch_size_dhw[2] // 4,
        )
        if self.init_d < 1:
            self.init_d = 1
        if self.init_h < 1:
            self.init_h = 1
        if self.init_w < 1:
            self.init_w = 1

        self.fc = nn.Linear(
            embedding_dim, features[0] * self.init_d * self.init_h * self.init_w
        )
        self.unflatten_channels = features[0]

        # Upsample to patch_size/2
        self.upconv1 = nn.ConvTranspose3d(
            features[0], features[1], kernel_size=4, stride=2, padding=1
        )
        # Upsample to patch_size
        self.upconv2 = nn.ConvTranspose3d(
            features[1], out_channels, kernel_size=4, stride=2, padding=1
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:  # x: [B, embedding_dim]
        x = self.fc(x)
        x = x.view(-1, self.unflatten_channels, self.init_d, self.init_h, self.init_w)
        x = F.relu(self.upconv1(x))
        x = self.upconv2(x)  # Output reconstruction
        return x


def _extract_random_patches(
    volume: torch.Tensor, patch_size_dhw: Tuple[int, int, int], num_patches: int
) -> torch.Tensor:  # volume: [1, 1, D, H, W] -> output: [num_patches, 1, pD, pH, pW]
    _, _, D, H, W = volume.shape
    pD, pH, pW = patch_size_dhw
    patches = torch.empty(
        (num_patches, 1, pD, pH, pW), device=volume.device, dtype=volume.dtype
    )
    for i in range(num_patches):
        d_start = torch.randint(0, D - pD + 1, (1,)).item() if D > pD else 0
        h_start = torch.randint(0, H - pH + 1, (1,)).item() if H > pH else 0
        w_start = torch.randint(0, W - pW + 1, (1,)).item() if W > pW else 0
        patches[i] = volume[
            0, :, d_start : d_start + pD, h_start : h_start + pH, w_start : w_start + pW
        ]
    return patches


def _affine_augment_patch(
    patch: torch.Tensor,
) -> torch.Tensor:  # patch: [1, pD, pH, pW]
    # Random flips
    if torch.rand(1).item() > 0.5:
        patch = torch.flip(patch, dims=[1])  # D
    if torch.rand(1).item() > 0.5:
        patch = torch.flip(patch, dims=[2])  # H
    if torch.rand(1).item() > 0.5:
        patch = torch.flip(patch, dims=[3])  # W

    # Random 90-degree rotations (example: rotate in DH plane)
    if torch.rand(1).item() > 0.5:
        k = torch.randint(0, 4, (1,)).item()
        patch = torch.rot90(patch, k, dims=[1, 2])  # Rotate D-H plane
    return patch


def _nt_xent_loss(
    z_i: torch.Tensor, z_j: torch.Tensor, temperature: float
) -> torch.Tensor:
    batch_size = z_i.shape[0]
    # z_i, z_j are already normalized by encoder

    # Concatenate embeddings from two views
    z = torch.cat([z_i, z_j], dim=0)  # Shape: [2*B, E]

    # Calculate similarity matrix
    sim_matrix = torch.matmul(z, z.T) / temperature  # Shape: [2*B, 2*B]

    # Create mask to identify positive pairs (i-th sample from view 1 with i-th sample from view 2)
    # And exclude self-similarity (i-th sample with itself)
    identity_mask = torch.eye(2 * batch_size, device=z_i.device, dtype=torch.bool)

    # Positive pairs are (i, i+B) and (i+B, i)
    pos_mask = torch.zeros_like(sim_matrix, dtype=torch.bool)
    pos_mask[torch.arange(batch_size), torch.arange(batch_size) + batch_size] = True
    pos_mask[torch.arange(batch_size) + batch_size, torch.arange(batch_size)] = True

    # Numerator: similarity of positive pairs
    numerator = torch.exp(
        sim_matrix[pos_mask]
    )  # Shape: [2*B] (actually B pairs, repeated)

    # Denominator: sum of similarities with all other samples (excluding self)
    # For each row, sum exp(sim) over all columns except the diagonal (self-similarity)
    exp_sim_no_self = torch.exp(
        sim_matrix.masked_fill(identity_mask, -float("inf"))
    )  # Mask self-similarity
    denominator = exp_sim_no_self.sum(dim=1)  # Shape: [2*B]

    # Calculate log probabilities
    log_probs = torch.log(
        numerator / denominator[pos_mask.any(dim=1)]
    )  # Select relevant denominators

    # Loss is the negative mean of these log probabilities
    loss = -log_probs.mean()
    return loss


def _kmeans_torch(
    X: torch.Tensor, K: int, n_iters: int = 20
) -> Tuple[torch.Tensor, torch.Tensor]:
    N, D_feat = X.shape
    if N == 0:
        return torch.empty(0, dtype=torch.long, device=X.device), torch.empty(
            (K, D_feat), device=X.device, dtype=X.dtype
        )
    if N < K:
        K = N

    # Use randint for memory efficiency (though N is typically small for K-means)
    centroids = X[torch.randint(0, N, (K,), device=X.device)]

    for _ in range(n_iters):
        dists_sq = torch.sum((X[:, None, :] - centroids[None, :, :]) ** 2, dim=2)
        labels = torch.argmin(dists_sq, dim=1)

        new_centroids = torch.zeros_like(centroids)
        for k_idx in range(K):
            assigned_points = X[labels == k_idx]
            if assigned_points.shape[0] > 0:
                new_centroids[k_idx] = assigned_points.mean(dim=0)
            else:
                if N > 0:
                    new_centroids[k_idx] = X[torch.randint(0, N, (1,)).item()]
                else:
                    new_centroids[k_idx] = centroids[k_idx]

        if torch.allclose(centroids, new_centroids, atol=1e-5):
            break
        centroids = new_centroids
    return labels, centroids

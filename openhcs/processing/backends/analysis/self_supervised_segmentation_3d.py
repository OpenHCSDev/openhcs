from __future__ import annotations

import logging
from typing import Optional, Tuple

# Import torch modules as optional dependencies
from arraypipe.memory import torch as torch_func
from arraypipe.util.lazy_gpu_imports import torch
from openhcs.processing.backends.analysis.self_supervised_segmentation_3d_model import (
    Decoder3D,
    Encoder3D,
    F,
    SegmentationVolumeProjection,
    _affine_augment_patch,
    _kmeans_torch,
    _nt_xent_loss,
)
from openhcs.processing.backends.enhance.deconvolution import (
    _extract_random_patches_nd_torch,
)
logger = logging.getLogger(__name__)


# --- PyTorch Models and Helper Functions ---


# --- Main Segmentation Function ---
@torch_func
def self_supervised_segmentation_3d(
    image_volume: torch.Tensor,
    apply_segmentation: bool = True,
    min_val: float = 0.0,
    max_val: float = 1.0,
    patch_size: Optional[Tuple[int, int, int]] = None,
    n_epochs: int = 500,
    embedding_dim: int = 128,
    temperature: float = 0.1,
    batch_size: int = 4,
    learning_rate: float = 1e-4,
    reconstruction_weight: float = 1.0,
    contrastive_weight: float = 1.0,
    cluster_k: int = 2,
    mask_fraction: float = 0.01,
    sigma_noise: float = 0.2,
    lambda_bound: float = 0.1,
    **kwargs,
) -> torch.Tensor:
    """Train a self-supervised 3D encoder and cluster its dense voxel features.

    Args:
        apply_segmentation: Cluster and return dense features after training when true; otherwise return the original volume after training.
        min_val: Lower bound of the intensity interval used for training and reconstruction.
        max_val: Upper bound of the intensity interval used for training and reconstruction.
        patch_size: Optional ``(depth, height, width)`` training patch size; omitted dimensions are derived from and clipped to the input volume.
        n_epochs: Number of self-supervised optimiser epochs.
        embedding_dim: Size of the encoder embedding and decoder input vector.
        temperature: Temperature applied by the NT-Xent contrastive loss.
        batch_size: Number of random volume patches sampled per epoch.
        learning_rate: Adam optimiser learning rate.
        reconstruction_weight: Multiplier for masked-voxel reconstruction loss.
        contrastive_weight: Multiplier for contrastive embedding loss.
        cluster_k: Number of clusters fitted to dense voxel features.
        mask_fraction: Fraction of training voxels replaced by noise for masked reconstruction.
        sigma_noise: Standard deviation of replacement Gaussian noise before clipping to the training interval.
        lambda_bound: Multiplier for reconstruction values outside ``min_val`` and ``max_val``.
    """

    if not isinstance(image_volume, torch.Tensor):
        raise TypeError(
            f"Input image_volume must be a PyTorch Tensor. Got {type(image_volume)}"
        )

    device = image_volume.device
    original_dtype = image_volume.dtype

    volume_projection = SegmentationVolumeProjection.from_volume(image_volume)
    Z_orig = volume_projection.depth
    H_orig = volume_projection.height
    W_orig = volume_projection.width
    img_vol_proc = volume_projection.volume

    min_val_norm = float(min_val)
    max_val_norm = float(max_val)

    img_min_orig, img_max_orig = torch.min(img_vol_proc), torch.max(img_vol_proc)
    if img_max_orig > img_min_orig:
        img_vol_norm = (img_vol_proc - img_min_orig) / (img_max_orig - img_min_orig)
        img_vol_norm = img_vol_norm * (max_val_norm - min_val_norm) + min_val_norm
    else:
        img_vol_norm = torch.full_like(img_vol_proc, min_val_norm)

    # Use provided patch_size or compute default
    if patch_size is None:
        patch_size_dhw = (
            max(16, Z_orig // 8),
            max(16, H_orig // 8),
            max(16, W_orig // 8),
        )  # Ensure min size
    else:
        patch_size_dhw = patch_size

    patch_size_dhw = (
        min(patch_size_dhw[0], Z_orig),
        min(patch_size_dhw[1], H_orig),
        min(patch_size_dhw[2], W_orig),
    )
    if any(p <= 0 for p in patch_size_dhw):
        raise ValueError(
            f"Patch dimensions must be positive. Got {patch_size_dhw} for volume {Z_orig,H_orig,W_orig}"
        )

    encoder = Encoder3D(in_channels=1, embedding_dim=embedding_dim).to(device)
    decoder = Decoder3D(embedding_dim=embedding_dim, patch_size_dhw=patch_size_dhw).to(
        device
    )
    optimizer = torch.optim.Adam(
        list(encoder.parameters()) + list(decoder.parameters()), lr=learning_rate
    )

    for epoch in range(n_epochs):
        encoder.train()
        decoder.train()

        patches_orig_batch = _extract_random_patches_nd_torch(
            img_vol_norm[0, 0], patch_size_dhw, batch_size, device
        )

        patches_mvm_list = []
        patches_affine_list = []
        masks_for_loss_list = []

        for i in range(batch_size):
            current_patch_orig = patches_orig_batch[i]  # [1, pD, pH, pW]

            mask_mvm = (torch.rand_like(current_patch_orig) < mask_fraction).bool()
            masks_for_loss_list.append(mask_mvm.clone())  # Store for loss calculation
            noise = (torch.randn_like(current_patch_orig) * sigma_noise).clamp(
                min_val_norm, max_val_norm
            )
            patch_mvm = torch.where(mask_mvm, noise, current_patch_orig)
            patches_mvm_list.append(patch_mvm)

            patch_affine = _affine_augment_patch(current_patch_orig.clone())
            patches_affine_list.append(patch_affine)

        patches_mvm_batch = torch.stack(patches_mvm_list)
        patches_affine_batch = torch.stack(patches_affine_list)
        masks_batch = torch.stack(masks_for_loss_list)  # [B, 1, pD, pH, pW]

        emb_mvm = encoder(patches_mvm_batch)
        emb_affine = encoder(patches_affine_batch)
        reconstructed_patches = decoder(emb_mvm)

        loss_rec = torch.tensor(0.0, device=device)
        if masks_batch.any():  # Only compute if there are masked voxels
            # Ensure shapes match for masked selection
            masked_reconstruction = reconstructed_patches[masks_batch]
            masked_original = patches_orig_batch[masks_batch]
            if (
                masked_reconstruction.numel() > 0
            ):  # If any elements were actually masked and selected
                loss_rec = F.mse_loss(masked_reconstruction, masked_original)

        loss_contrastive = _nt_xent_loss(emb_mvm, emb_affine, temperature)
        loss_bound = (
            torch.relu(reconstructed_patches - max_val_norm)
            + torch.relu(min_val_norm - reconstructed_patches)
        ).mean()

        total_loss = (
            reconstruction_weight * loss_rec
            + contrastive_weight * loss_contrastive
            + lambda_bound * loss_bound
        )

        optimizer.zero_grad()
        total_loss.backward()
        optimizer.step()

        if epoch % (n_epochs // 10 if n_epochs >= 10 else 1) == 0:
            logger.info(
                f"Epoch {epoch+1}/{n_epochs}, Loss: {total_loss.item():.4f} "
                f"(Rec: {loss_rec.item():.4f}, Contr: {loss_contrastive.item():.4f}, Bound: {loss_bound.item():.4f})"
            )

    if not apply_segmentation:
        return image_volume

    encoder.eval()
    with torch.no_grad():
        _, dense_features_full_vol = encoder(
            img_vol_norm, return_features_before_pool=True
        )

        if dense_features_full_vol.shape[2:] != (Z_orig, H_orig, W_orig):
            dense_features_upsampled = F.interpolate(
                dense_features_full_vol,
                size=(Z_orig, H_orig, W_orig),
                mode="trilinear",
                align_corners=False,
            )
        else:
            dense_features_upsampled = dense_features_full_vol

        features_for_kmeans = (
            dense_features_upsampled.squeeze(0)
            .permute(1, 2, 3, 0)
            .reshape(-1, encoder.features_channels_before_pool)
        )

        if features_for_kmeans.shape[0] == 0:
            logger.warning(
                "No features extracted for K-Means, returning empty segmentation."
            )
            return torch.zeros(
                (Z_orig, H_orig, W_orig), dtype=torch.long, device=device
            )

        voxel_labels_flat, _ = _kmeans_torch(features_for_kmeans, cluster_k)
        segmentation_mask = voxel_labels_flat.reshape(Z_orig, H_orig, W_orig)

    return volume_projection.restore_mask_shape(segmentation_mask).to(original_dtype)

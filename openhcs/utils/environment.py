"""OpenHCS process-mode environment specialization."""

from __future__ import annotations

from openhcs.core.util.process_environment import ProcessEnvironment
from openhcs.resources.brand import BRAND_PRODUCT_NAME


class OpenHCSProcessEnvironment(ProcessEnvironment):
    """OpenHCS-branded process environment inheriting generic ProcessEnvironment."""

    app_name = BRAND_PRODUCT_NAME
    env_prefix = "OPENHCS"

    @classmethod
    def extra_child_process_environment_keys(cls) -> tuple[str, ...]:
        """Return OpenHCS-specific Fiji/ImageJ child process environment keys."""
        from polystore.imagej_distribution import (
            FijiArchiveDistribution,
            ImageJArchiveDownloadPolicy,
        )

        return (
            FijiArchiveDistribution.cache_root_environment_key,
            ImageJArchiveDownloadPolicy.allow_download_environment_key,
        )


OpenHCSProcessEnvironment.activate()

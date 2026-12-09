from __future__ import annotations

from abc import ABC
from enum import Enum

from metaclass_registry import AutoRegisterMeta

from openhcs.core.registry import KeyedAutoRegistry


class ObjectLabelRepresentation(str, Enum):
    """Storage representation used by an object-label artifact payload."""

    DENSE_LABELS = "dense_labels"
    SPARSE_IJV = "sparse_ijv"

    @property
    def is_dense(self) -> bool:
        return self is ObjectLabelRepresentation.DENSE_LABELS

    @property
    def is_sparse_ijv(self) -> bool:
        return self is ObjectLabelRepresentation.SPARSE_IJV


class ObjectLabelVariant(KeyedAutoRegistry, registry_key="name"):
    """A named label array carried beside an object set's final labels.

    The kernel declares only the final labels; a domain declares further
    variants (for example labels before editing) as subclasses.
    """

    @classmethod
    def handle_variant_labels(cls, owner):
        """Dispatch behavior for variant_labels."""
        return owner.variants.get(cls)

    @classmethod
    def require_auxiliary_variant(cls) -> None:
        """Reject variants that belong in primary labels rather than auxiliary variants."""

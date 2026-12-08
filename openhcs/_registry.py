"""Shared AutoRegisterMeta base for keyed nominal families."""

from __future__ import annotations

from abc import ABC
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta


class KeyedAutoRegistry(ABC, metaclass=AutoRegisterMeta):
    """Auto-registered nominal family keyed by one declared ClassVar."""

    __slots__ = ()
    __skip_if_no_key__ = True
    __registry_key__: ClassVar[str]

    def __init_subclass__(
        cls,
        *,
        registry_key: str | None = None,
        **kwargs: object,
    ) -> None:
        super().__init_subclass__(**kwargs)
        if registry_key is not None:
            cls.__registry_key__ = registry_key
            if "__registry__" not in cls.__dict__:
                cls.__registry__ = {}
            if registry_key not in cls.__dict__:
                setattr(cls, registry_key, None)

"""Domain sections of the global pipeline config.

A domain declares a config section as a dataclass inheriting
:class:`GlobalConfigSection`, in a module its axis family lists in
``config_modules``. The kernel config module imports those modules and adds
every declared section as a ``GlobalPipelineConfig`` field before its fields
are injected. Section modules import nothing from the kernel config, so they
may be imported in any order.
"""
from __future__ import annotations


from typing import ClassVar


class GlobalConfigSection:
    """A dataclass that becomes a field of the global pipeline config."""

    @classmethod
    def declared_sections(cls) -> tuple[type[GlobalConfigSection], ...]:
        found: list[type[GlobalConfigSection]] = []
        pending = list(cls.__subclasses__())
        while pending:
            section = pending.pop(0)
            if section not in found:
                found.append(section)
                pending.extend(section.__subclasses__())
        return tuple(found)


__all__ = ["GlobalConfigSection"]

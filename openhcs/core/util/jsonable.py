"""Nominal JSON projection base classes registered once with ``to_jsonable``."""

from __future__ import annotations

from metaclass_registry import AutoRegisterMeta
from python_introspect import JsonValue, to_jsonable


class Jsonable:
    """Mixin for owned values that project themselves into JSON-native data."""

    __slots__ = ()

    def to_jsonable(self) -> JsonValue:
        raise NotImplementedError(
            f"{type(self).__qualname__} must implement to_jsonable()."
        )


class MappingJsonable(Jsonable):
    """Mixin for owned values whose JSON projection is ``self.to_mapping()``."""

    __slots__ = ()

    def to_jsonable(self) -> JsonValue:
        return self.to_mapping()


class JsonableTypeMeta(Jsonable, AutoRegisterMeta):
    """Metaclass for owned declaration classes that project themselves to JSON."""

    def to_jsonable(cls) -> JsonValue:
        raise NotImplementedError(
            f"{cls.__qualname__} metaclass must implement to_jsonable()."
        )


@to_jsonable.register(Jsonable)
def _jsonable_value(value: Jsonable) -> JsonValue:
    return value.to_jsonable()

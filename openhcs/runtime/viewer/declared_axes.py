"""Declared axis metadata types for viewer display settings."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, fields
from typing import ClassVar

from zmqruntime.viewer_protocol import ViewerWireValue

from openhcs.core.axes.axis_declarations import Axis, AxisRole, AxisValueKind

DECLARED_AXES_FIELD = "declared_axes"
"""Display-config wire field carrying the stream's axis declarations."""


def _decode_kind(base: type, name: object, *, context: str) -> type:
    kinds = base.declared_wire_kinds()
    if not isinstance(name, str) or name not in kinds:
        raise ValueError(f"{context} names unknown {base.__name__} {name!r}.")
    return kinds[name]


@dataclass(frozen=True, slots=True)
class DeclaredAxis:
    """One axis of a stream, as declared by the domain that produced it."""

    name: str
    label: str
    roles: tuple[type[AxisRole], ...]
    value_kind: type[AxisValueKind]

    def __post_init__(self) -> None:
        if not self.name:
            raise TypeError(
                f"Declared axis needs nonempty text name, got {self.name!r}."
            )

    @classmethod
    def of(cls, axis: type[Axis]) -> DeclaredAxis:
        return cls(
            name=axis.name,
            label=axis.label,
            roles=tuple(
                base
                for base in axis.__mro__
                if issubclass(base, AxisRole)
                and base is not AxisRole
                and not issubclass(base, Axis)
            ),
            value_kind=next(
                base
                for base in axis.__mro__
                if AxisValueKind in base.__bases__ and not issubclass(base, Axis)
            ),
        )

    def has_role(self, role: type[AxisRole]) -> bool:
        return any(issubclass(declared, role) for declared in self.roles)

    def normalize_value(self, value: object) -> object:
        """Read numeric text of an ordinal axis as its integer value."""

        return self.value_kind.handle_normalize_value(value)

    @staticmethod
    def _decode_roles(value: object, context: str) -> tuple[type[AxisRole], ...]:
        if isinstance(value, str) or not isinstance(value, Sequence):
            raise TypeError(f"{context} roles must be a sequence.")
        return tuple(_decode_kind(AxisRole, role, context=context) for role in value)

    @staticmethod
    def _decode_value_kind(value: object, context: str) -> type[AxisValueKind]:
        return _decode_kind(AxisValueKind, value, context=context)

    _WIRE_TRANSFORMS: ClassVar[dict[str, Callable]] = {
        "roles": lambda roles: [role.__name__ for role in roles],
        "value_kind": lambda vk: vk.__name__,
    }

    _WIRE_DECODERS: ClassVar[dict[str, Callable[[object, str], object]]] = {
        "roles": _decode_roles,
        "value_kind": _decode_value_kind,
    }

    def to_wire(self) -> dict[str, ViewerWireValue]:
        result: dict[str, ViewerWireValue] = {}
        for f in fields(self):
            value = getattr(self, f.name)
            transform = self._WIRE_TRANSFORMS.get(f.name)
            result[f.name] = transform(value) if transform else value
        return result

    @classmethod
    def from_wire(cls, payload: object) -> DeclaredAxis:
        if not isinstance(payload, Mapping):
            raise TypeError("A declared axis must be a mapping.")
        expected = {declared.name for declared in fields(cls)}
        if set(payload) != expected:
            raise ValueError(
                f"Declared axis requires keys {sorted(expected)}, got {sorted(payload)!r}."
            )
        context = f"Declared axis {payload.get('name')!r}"
        decoded: dict[str, object] = {}
        for declared in fields(cls):
            raw_value = payload[declared.name]
            decoder = cls._WIRE_DECODERS.get(declared.name)
            if decoder is not None:
                decoded[declared.name] = decoder(raw_value, context)
            else:
                if not isinstance(raw_value, str):
                    raise TypeError(
                        f"{context} needs text {declared.name}, got {payload!r}."
                    )
                decoded[declared.name] = raw_value
        return cls(**decoded)


@dataclass(frozen=True, slots=True)
class DeclaredAxes:
    """A stream's declared axes, in declaration order."""

    axes: tuple[DeclaredAxis, ...] = ()

    def __post_init__(self) -> None:
        names = [axis.name for axis in self.axes]
        if len(set(names)) != len(names):
            raise ValueError(f"Declared axes repeat a name: {names!r}.")

    @classmethod
    def of(cls, axes: Sequence[type[Axis]]) -> DeclaredAxes:
        return cls(tuple(DeclaredAxis.of(axis) for axis in axes))

    @classmethod
    def from_wire(cls, payload: object) -> DeclaredAxes:
        if isinstance(payload, str) or not isinstance(payload, Sequence):
            raise TypeError(f"{DECLARED_AXES_FIELD!r} must be a sequence of axes.")
        return cls(tuple(DeclaredAxis.from_wire(axis) for axis in payload))

    @classmethod
    def from_display_payload(cls, payload: Mapping[str, ViewerWireValue]) -> DeclaredAxes:
        if DECLARED_AXES_FIELD not in payload:
            raise ValueError(f"Display config is missing {DECLARED_AXES_FIELD!r}.")
        return cls.from_wire(payload[DECLARED_AXES_FIELD])

    def to_wire(self) -> list[dict[str, ViewerWireValue]]:
        return [axis.to_wire() for axis in self.axes]

    def __iter__(self) -> Iterator[DeclaredAxis]:
        return iter(self.axes)

    def __bool__(self) -> bool:
        return bool(self.axes)

    def names(self) -> tuple[str, ...]:
        return tuple(axis.name for axis in self.axes)

    def __contains__(self, name: object) -> bool:
        return name in self.names()

    def named(self, name: str) -> DeclaredAxis:
        for axis in self.axes:
            if axis.name == name:
                return axis
        raise ValueError(f"{name!r} is not a declared axis; declared: {self.names()!r}.")

    def with_role(self, role: type[AxisRole]) -> tuple[DeclaredAxis, ...]:
        return tuple(axis for axis in self.axes if axis.has_role(role))

    def names_with_role(self, role: type[AxisRole]) -> tuple[str, ...]:
        return tuple(axis.name for axis in self.with_role(role))

    def label(self, name: str) -> str:
        """The declared label of an axis; an undeclared component keeps its name."""

        return self.named(name).label if name in self else name

    def normalize_value(self, name: str, value: object) -> object:
        return self.named(name).normalize_value(value) if name in self else value

    def require_names(self, names: Sequence[str], *, context: str) -> None:
        undeclared = tuple(name for name in names if name not in self)
        if undeclared:
            raise ValueError(
                f"{context} names undeclared axes {undeclared!r}; "
                f"the stream declares {self.names()!r}."
            )

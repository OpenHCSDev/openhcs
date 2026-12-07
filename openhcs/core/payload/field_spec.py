from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, fields as dataclass_fields, is_dataclass
from enum import Enum
from types import UnionType
from typing import Annotated, Union, get_args, get_origin, get_type_hints


@dataclass(frozen=True, slots=True)
class FieldSpec:
    """One named field expected in a tabular runtime value."""

    name: str
    """Exact field or column name carried by the tabular value."""

    dtype: type[object] | str | None = None
    """Optional scalar Python type or external dtype label declared for the field."""

    required: bool = True
    """Whether every validated row must provide a non-null value for this field."""

    def __post_init__(self) -> None:
        if not self.name:
            raise ValueError("Runtime value field name cannot be empty.")

    def coerce_scalar(self, value: object) -> object:
        """Coerce one scalar through this field's concrete Python dtype."""
        if value is None:
            if self.required:
                raise ValueError(f"Required field {self.name!r} cannot be None.")
            return None
        if self.dtype is None:
            return value
        if self.dtype not in (str, int, float, bool):
            raise TypeError(
                f"Field {self.name!r} does not declare a coercible scalar dtype: "
                f"{self.dtype!r}."
            )
        if self.dtype is bool and not isinstance(value, bool):
            raise TypeError(
                f"Boolean field {self.name!r} requires a bool value, got {value!r}."
            )
        try:
            return self.dtype(value)
        except (TypeError, ValueError) as exc:
            raise ValueError(
                f"Field {self.name!r} cannot convert {value!r} to "
                f"{self.dtype.__name__}."
            ) from exc

    @classmethod
    def from_annotation(cls, name: str, annotation: object) -> FieldSpec:
        """Build one field declaration from a resolved type annotation."""
        return cls(
            name=name,
            dtype=cls.annotation_dtype(annotation),
            required=cls.annotation_required(annotation),
        )

    @classmethod
    def from_dataclass_type(
        cls,
        row_type: type[object],
    ) -> tuple[FieldSpec, ...]:
        """Return fields declared by one nominal dataclass row type."""
        if not isinstance(row_type, type) or not is_dataclass(row_type):
            type_name = (
                row_type.__name__
                if isinstance(row_type, type)
                else type(row_type).__name__
            )
            raise TypeError(f"Columnar row type must be a dataclass, got {type_name}.")
        annotations = get_type_hints(row_type, include_extras=True)
        return tuple(
            cls.from_annotation(row_field.name, annotations[row_field.name])
            for row_field in dataclass_fields(row_type)
        )

    @classmethod
    def annotation_dtype(cls, annotation: object) -> type[object] | str | None:
        """Return the scalar dtype declared by one resolved annotation."""
        origin = get_origin(annotation)
        if origin is Annotated:
            declared_type, *_metadata = get_args(annotation)
            return cls.annotation_dtype(declared_type)
        if origin in (Union, UnionType):
            member_dtypes = frozenset(
                dtype
                for member in get_args(annotation)
                if member is not type(None)
                for dtype in (cls.annotation_dtype(member),)
                if dtype is not None
            )
            return next(iter(member_dtypes)) if len(member_dtypes) == 1 else None
        if not isinstance(annotation, type):
            return None
        for scalar_type in (bool, int, float, str, bytes):
            if issubclass(annotation, scalar_type):
                return scalar_type
        if issubclass(annotation, Enum):
            member_dtypes = frozenset(
                cls.annotation_dtype(type(member.value)) for member in annotation
            )
            if len(member_dtypes) == 1:
                return next(iter(member_dtypes))
        return None

    @classmethod
    def annotation_required(cls, annotation: object) -> bool:
        """Return whether one resolved annotation excludes ``None``."""
        origin = get_origin(annotation)
        if origin is Annotated:
            declared_type, *_metadata = get_args(annotation)
            return cls.annotation_required(declared_type)
        if origin in (Union, UnionType):
            return type(None) not in get_args(annotation)
        return True

    @classmethod
    def merge_exact(
        cls,
        field_groups: Iterable[Iterable[FieldSpec]],
        *,
        context: str = "field declarations",
    ) -> tuple[FieldSpec, ...]:
        """Merge ordered declarations and reject same-name schema conflicts."""
        merged: list[FieldSpec] = []
        by_name: dict[str, FieldSpec] = {}
        for fields in field_groups:
            for field_spec in fields:
                if not isinstance(field_spec, cls):
                    raise TypeError(
                        f"{context} must contain FieldSpec values, got "
                        f"{type(field_spec).__name__}."
                    )
                previous = by_name.get(field_spec.name)
                if previous is None:
                    by_name[field_spec.name] = field_spec
                    merged.append(field_spec)
                    continue
                if previous != field_spec:
                    raise ValueError(
                        f"Conflicting {context} for field {field_spec.name!r}: "
                        f"{previous!r} and {field_spec!r}."
                    )
        return tuple(merged)

    def for_field_spec_write_table(self, owner, table):
        """Handle field_spec presence for CPASQLiteRenderer._write_table."""
        return owner._declared_sqlite_type(self.dtype) if self.dtype is not None else owner._sqlite_type(table.rows, self.name)

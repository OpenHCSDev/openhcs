"""The authoring-context family: guides an application registers for its agents."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from typing import ClassVar

from arraypipe.agent.profile import AgentProfile
from metaclass_registry import AutoRegisterMeta

from openhcs.agent.dto.knowledge import KnowledgeBaseDocumentTarget


@dataclass(frozen=True, slots=True)
class AuthoringContextRoute:
    """Intent and deepening targets owned by one authoring-context kind."""

    title: str
    use_when: str
    knowledge_targets: tuple[KnowledgeBaseDocumentTarget, ...] = ()


class AuthoringContextDeclaration(ABC, metaclass=AutoRegisterMeta):
    """Registered authoring-context guide exposed through MCP."""

    __registry__: ClassVar[dict[str, type[AuthoringContextDeclaration]]] = {}
    __registry_key__ = "kind"
    __skip_if_no_key__ = True

    kind: ClassVar[str | None] = None
    route: ClassVar[AuthoringContextRoute | None] = None

    @classmethod
    def context_facets(cls) -> tuple[type[AuthoringContextDeclaration], ...]:
        return AuthoringContextDeclaration.facets_for(cls)

    @classmethod
    def facets_for(
        cls,
        target_cls: type,
    ) -> tuple[type[AuthoringContextDeclaration], ...]:
        facets: list[type[AuthoringContextDeclaration]] = []
        for base in target_cls.__mro__:
            if base is target_cls or base is cls:
                continue
            if not issubclass(base, cls):
                continue
            facets.append(base)
        return tuple(facets)

    @classmethod
    def from_request(cls, kind: str) -> type[AuthoringContextDeclaration]:
        AgentProfile.active()
        request_kind = kind.casefold()
        try:
            return cls.__registry__[request_kind]
        except KeyError as exc:
            raise ValueError(
                f"kind must be one of: {', '.join(cls.allowed_values())}"
            ) from exc

    @classmethod
    def registered(cls) -> tuple[type[AuthoringContextDeclaration], ...]:
        """Every guide the active application's profile registers."""
        AgentProfile.active()
        return tuple(cls.__registry__.values())

    @classmethod
    def allowed_values(cls) -> tuple[str, ...]:
        return tuple(_item for declaration in cls.registered() for _item in declaration.for_declaration_allowed_values())

    @classmethod
    def require_kind(cls) -> str:
        if cls.kind is None:
            raise ValueError(f"{cls.__name__} must declare an authoring context kind.")
        return cls.kind

    @classmethod
    def require_route(cls) -> AuthoringContextRoute:
        if cls.route is None:
            raise ValueError(f"{cls.__name__} must declare an authoring context route.")
        return cls.route

    @classmethod
    def for_declaration_allowed_values(cls):
        """Handle declaration presence for AuthoringContextDeclaration.allowed_values."""
        if cls.kind is not None:
            yield cls.kind

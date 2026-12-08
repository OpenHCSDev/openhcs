"""HTTP MCP authentication mode policies and token introspection payloads."""

from __future__ import annotations

import hmac
import os
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta


class McpHttpAuthenticationMode(ABC, metaclass=AutoRegisterMeta):
    """Authentication contract for one hosted MCP deployment.

    Each mode is a subclass; ``name`` is its spelling in
    ``OPENHCS_MCP_HTTP_AUTH_MODE`` and in the hosted plugin packet.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None
    requires_oauth: ClassVar[bool]
    """This mode requires the nested OAuth policy."""
    access_qualifier: ClassVar[str]
    """Auth-specific copy without restating capability access."""

    @classmethod
    @abstractmethod
    def tool_security_schemes(
        cls,
        required_scopes: tuple[str, ...],
    ) -> tuple[dict[str, object], ...]:
        """Project this mode into MCP tool security-scheme metadata."""

    @staticmethod
    def named(name: str) -> type[McpHttpAuthenticationMode]:
        """Return the mode spelled ``name``."""
        mode = McpHttpAuthenticationMode.__registry__.get(name)
        if mode is None:
            raise ValueError(
                "Hosted MCP authentication mode must be one of: "
                + ", ".join(McpHttpAuthenticationMode.__registry__)
            )
        return mode

    @staticmethod
    def from_oauth_policy(
        oauth: McpHttpOAuthSettings | None,
    ) -> type[McpHttpAuthenticationMode]:
        """Derive the mode from the materialized variant policy."""
        if oauth is None:
            return PublicReadOnlyAccess
        return OAuthIntrospectionAccess

    @classmethod
    def answer_requires_oauth(cls, oauth):
        """Answer requires_oauth branch on openhcs.mcp.http_auth.McpHttpAuthenticationMode."""
        return McpHttpOAuthSettings(issuer_url=_required_environment('OPENHCS_MCP_HTTP_ISSUER_URL'), introspection_url=_required_environment('OPENHCS_MCP_HTTP_INTROSPECTION_URL'), introspection_client_id=_required_environment('OPENHCS_MCP_HTTP_INTROSPECTION_CLIENT_ID'), introspection_client_secret=_required_environment('OPENHCS_MCP_HTTP_INTROSPECTION_CLIENT_SECRET'), tenant_subject=_required_environment('OPENHCS_MCP_HTTP_TENANT_SUBJECT'), required_scopes=tuple(_required_environment('OPENHCS_MCP_HTTP_REQUIRED_SCOPES').split()))


class PublicReadOnlyAccess(McpHttpAuthenticationMode):
    """Anyone may call the read-only tools."""

    name = "public_read_only"
    requires_oauth = False
    access_qualifier = "public"

    @classmethod
    def tool_security_schemes(
        cls,
        required_scopes: tuple[str, ...],
    ) -> tuple[dict[str, object], ...]:
        return ({"type": "noauth"},)

    @classmethod
    def answer_requires_oauth(cls, oauth):
        return oauth


class OAuthIntrospectionAccess(McpHttpAuthenticationMode):
    """Callers present OAuth tokens checked by introspection."""

    name = "oauth_introspection"
    requires_oauth = True
    access_qualifier = "authenticated, subject-isolated"

    @classmethod
    def tool_security_schemes(
        cls,
        required_scopes: tuple[str, ...],
    ) -> tuple[dict[str, object], ...]:
        return (
            {
                "type": "oauth2",
                "scopes": list(required_scopes),
            },
        )


def _required_environment(name: str) -> str:
    value = os.environ.get(name, "").strip()
    if not value:
        raise ValueError(
            f"Required environment variable is missing: {name}"
        )
    return value


@dataclass(frozen=True, slots=True)
class McpHttpOAuthSettings:
    """OAuth introspection policy for one subject-isolated deployment."""

    issuer_url: str
    introspection_url: str
    introspection_client_id: str
    introspection_client_secret: str
    tenant_subject: str
    required_scopes: tuple[str, ...]

    def __post_init__(self) -> None:
        if (
            not self.introspection_client_id.strip()
            or self.introspection_client_id != self.introspection_client_id.strip()
            or not self.introspection_client_secret
        ):
            raise ValueError(
                "OAuth introspection client credentials must be non-empty."
            )
        if not self.tenant_subject.strip() or self.tenant_subject != (
            self.tenant_subject.strip()
        ):
            raise ValueError(
                "A non-empty, trimmed tenant subject is required."
            )
        if not self.required_scopes or any(
            not scope or any(character.isspace() for character in scope)
            for scope in self.required_scopes
        ):
            raise ValueError("At least one OAuth scope is required.")


@dataclass(frozen=True, slots=True)
class _TokenIntrospectionPayload:
    """Typed RFC 7662 token introspection response fields."""

    active: object
    iss: str
    sub: str
    aud: object
    exp: object
    scope: str
    client_id: object

    def audiences(self) -> tuple[str, ...]:
        if isinstance(self.aud, str):
            return (self.aud,)
        if isinstance(self.aud, list) and all(
            isinstance(value, str) for value in self.aud
        ):
            return tuple(self.aud)
        return ()

    def to_access_token(
        self,
        *,
        token: str,
        oauth: McpHttpOAuthSettings,
        public_url: str,
    ):
        from mcp.server.auth.provider import AccessToken

        if self.active is not True:
            return None
        if not hmac.compare_digest(self.iss, oauth.issuer_url):
            return None
        if not hmac.compare_digest(self.sub, oauth.tenant_subject):
            return None
        audiences = self.audiences()
        if not any(
            hmac.compare_digest(audience, public_url) for audience in audiences
        ):
            return None
        if not isinstance(self.exp, int) or self.exp <= int(time.time()):
            return None
        scopes = tuple(self.scope.split())
        if not set(oauth.required_scopes).issubset(scopes):
            return None
        if not isinstance(self.client_id, str) or not self.client_id:
            return None
        return AccessToken(
            token=token,
            client_id=self.client_id,
            scopes=list(scopes),
            expires_at=self.exp,
            resource=public_url,
            subject=oauth.tenant_subject,
            claims={
                "iss": oauth.issuer_url,
                "aud": list(audiences),
                "tenant_subject": oauth.tenant_subject,
            },
        )

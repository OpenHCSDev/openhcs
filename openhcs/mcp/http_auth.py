"""Fail-closed access-policy configuration for hosted OpenHCS MCP."""

from __future__ import annotations

import hmac
import os
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Any, Callable, ClassVar
from urllib.parse import urlparse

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


def _comma_separated_environment(name: str) -> tuple[str, ...]:
    return tuple(
        value.strip() for value in os.environ.get(name, "").split(",") if value.strip()
    )


def _require_secure_url(value: str, *, name: str, allow_loopback_http: bool) -> str:
    if (
        not value
        or value != value.strip()
        or any(
            character.isspace() or not character.isprintable() for character in value
        )
    ):
        raise ValueError(
            f"{name} must be non-empty URL text without whitespace."
        )
    parsed = urlparse(value)
    if parsed.username is not None or parsed.password is not None:
        raise ValueError(f"{name} must not embed credentials: {value}")
    if parsed.fragment:
        raise ValueError(f"{name} must not contain a fragment: {value}")
    loopback = parsed.hostname in {"127.0.0.1", "::1", "localhost"}
    allowed_schemes = ("https", "http") if allow_loopback_http and loopback else ("https",)
    if parsed.netloc and parsed.scheme in allowed_schemes:
        return value
    raise ValueError(
        f"{name} must use HTTPS"
        + (" or explicit loopback HTTP" if allow_loopback_http else "")
        + f": {value}"
    )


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


@dataclass(frozen=True)
class _McpHttpServerEnvironment:
    OPENHCS_MCP_HTTP_ALLOW_INSECURE_LOOPBACK: str | None = None
    OPENHCS_MCP_HTTP_RESOURCE_DOCUMENTATION_URL: str = ""
    OPENHCS_MCP_HTTP_OPENAI_DOMAIN_CHALLENGE_TOKEN: str = ""
    OPENHCS_MCP_HTTP_BIND_HOST: str = "127.0.0.1"
    OPENHCS_MCP_HTTP_BIND_PORT: str = "8000"

    @classmethod
    def from_environ(cls) -> _McpHttpServerEnvironment:
        return cls(
            OPENHCS_MCP_HTTP_ALLOW_INSECURE_LOOPBACK=os.environ.get(
                "OPENHCS_MCP_HTTP_ALLOW_INSECURE_LOOPBACK"
            ),
            OPENHCS_MCP_HTTP_RESOURCE_DOCUMENTATION_URL=os.environ.get(
                "OPENHCS_MCP_HTTP_RESOURCE_DOCUMENTATION_URL", ""
            ),
            OPENHCS_MCP_HTTP_OPENAI_DOMAIN_CHALLENGE_TOKEN=os.environ.get(
                "OPENHCS_MCP_HTTP_OPENAI_DOMAIN_CHALLENGE_TOKEN", ""
            ),
            OPENHCS_MCP_HTTP_BIND_HOST=os.environ.get(
                "OPENHCS_MCP_HTTP_BIND_HOST", "127.0.0.1"
            ),
            OPENHCS_MCP_HTTP_BIND_PORT=os.environ.get(
                "OPENHCS_MCP_HTTP_BIND_PORT", "8000"
            ),
        )


@dataclass(frozen=True, slots=True)
class McpHttpResourceServerSettings:
    """Configuration for one hosted MCP resource server."""

    public_url: str
    allowed_hosts: tuple[str, ...]
    oauth: McpHttpOAuthSettings | None = None
    allowed_origins: tuple[str, ...] = ()
    resource_documentation_url: str | None = None
    openai_domain_challenge_token: str | None = None
    bind_host: str = "127.0.0.1"
    bind_port: int = 8000
    allow_insecure_loopback: bool = False

    def require_oauth(self) -> McpHttpOAuthSettings:
        """Return configured OAuth resource-server settings or raise."""
        if self.oauth is None:
            raise ValueError(
                "Token introspection requires OAuth resource-server settings."
            )
        return self.oauth

    def __post_init__(self) -> None:
        _require_secure_url(
            self.public_url,
            name="public_url",
            allow_loopback_http=self.allow_insecure_loopback,
        )
        if urlparse(self.public_url).query:
            raise ValueError(
                "public_url must not contain a query component."
            )
        if self.oauth is not None:
            _require_secure_url(
                self.oauth.issuer_url,
                name="issuer_url",
                allow_loopback_http=self.allow_insecure_loopback,
            )
            _require_secure_url(
                self.oauth.introspection_url,
                name="introspection_url",
                allow_loopback_http=self.allow_insecure_loopback,
            )
        if not self.allowed_hosts or any(
            not host
            or host != host.strip()
            or any(
                character.isspace() or not character.isprintable() for character in host
            )
            or "/" in host
            for host in self.allowed_hosts
        ):
            raise ValueError(
                "Allowed Host values must be non-empty host[:port] strings."
            )
        if self.resource_documentation_url is not None:
            _require_secure_url(
                self.resource_documentation_url,
                name="resource_documentation_url",
                allow_loopback_http=self.allow_insecure_loopback,
            )
        if self.openai_domain_challenge_token is not None and (
            not self.openai_domain_challenge_token
            or any(
                character.isspace() or not character.isprintable()
                for character in self.openai_domain_challenge_token
            )
        ):
            raise ValueError(
                "OpenAI domain challenge token must be non-empty printable text "
                "without whitespace."
            )
        if not 1 <= self.bind_port <= 65535:
            raise ValueError("bind_port must be between 1 and 65535.")

    @property
    def authentication_mode(self) -> type[McpHttpAuthenticationMode]:
        return McpHttpAuthenticationMode.from_oauth_policy(self.oauth)

    @property
    def required_scopes(self) -> tuple[str, ...]:
        """Return the selected access policy's required OAuth scopes."""
        if self.oauth is None:
            return ()
        return self.oauth.required_scopes

    @property
    def tenant_subject(self) -> str | None:
        """Return the selected access policy's audit subject, if any."""
        if self.oauth is None:
            return None
        return self.oauth.tenant_subject

    @property
    def streamable_http_path(self) -> str:
        path = urlparse(self.public_url).path
        return path or "/mcp"

    @classmethod
    def from_environment(cls) -> McpHttpResourceServerSettings:
        _decoded_os_environ = _McpHttpServerEnvironment.from_environ()
        allow_insecure = (
            _decoded_os_environ.OPENHCS_MCP_HTTP_ALLOW_INSECURE_LOOPBACK == "1"
        )
        public_url = _required_environment("OPENHCS_MCP_HTTP_PUBLIC_URL")
        public_host = urlparse(public_url).netloc
        configured_hosts = _comma_separated_environment(
            "OPENHCS_MCP_HTTP_ALLOWED_HOSTS"
        )
        allowed_hosts = configured_hosts or ((public_host,) if public_host else ())
        try:
            authentication_mode = McpHttpAuthenticationMode.named(
                _required_environment("OPENHCS_MCP_HTTP_AUTH_MODE")
            )
        except ValueError as exc:
            raise ValueError(
                "OPENHCS_MCP_HTTP_AUTH_MODE must be one of: "
                + ", ".join(McpHttpAuthenticationMode.__registry__)
            ) from exc
        oauth = None
        oauth = authentication_mode.answer_requires_oauth(oauth)
        read_roots = _required_environment("OPENHCS_AGENT_READ_ROOTS")
        write_roots = _required_environment("OPENHCS_AGENT_WRITE_ROOTS")
        if (
            not read_roots or not write_roots
        ):  # pragma: no cover - required helper guards
            raise ValueError("Hosted path roots must be explicit.")
        return cls(
            public_url=public_url,
            allowed_hosts=allowed_hosts,
            oauth=oauth,
            allowed_origins=_comma_separated_environment(
                "OPENHCS_MCP_HTTP_ALLOWED_ORIGINS"
            ),
            resource_documentation_url=(
                _decoded_os_environ.OPENHCS_MCP_HTTP_RESOURCE_DOCUMENTATION_URL.strip()
                or None
            ),
            openai_domain_challenge_token=(
                _decoded_os_environ.OPENHCS_MCP_HTTP_OPENAI_DOMAIN_CHALLENGE_TOKEN.strip()
                or None
            ),
            bind_host=_decoded_os_environ.OPENHCS_MCP_HTTP_BIND_HOST,
            bind_port=int(_decoded_os_environ.OPENHCS_MCP_HTTP_BIND_PORT),
            allow_insecure_loopback=allow_insecure,
        )

    def for_settings_create_http_fastmcp_factory(self, common_kwargs, token_verifier: Any | None) -> None:
        """Handle settings presence for create_http_fastmcp_factory."""
        if self.oauth is not None:
            from mcp.server.auth.settings import AuthSettings
            common_kwargs.update(token_verifier=token_verifier or IntrospectionTokenVerifier(self), auth=AuthSettings(issuer_url=self.oauth.issuer_url, resource_server_url=self.public_url, service_documentation_url=self.resource_documentation_url, required_scopes=list(self.oauth.required_scopes)))

    def for_settings_observe(self, event) -> None:
        """Handle settings presence for create_hosted_invocation_observer.observe."""
        if self.tenant_subject is not None:
            event['tenant_subject'] = self.tenant_subject

    def for_settings_register_public_http_routes(self, PlainTextResponse, server) -> None:
        """Handle settings presence for register_public_http_routes."""
        if self.openai_domain_challenge_token is None:
            return
        @server.custom_route('/.well-known/openai-apps-challenge', methods=['GET'], name='openhcs_openai_domain_challenge', include_in_schema=False)
        async def openai_domain_challenge(_request):
            return PlainTextResponse(self.openai_domain_challenge_token)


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


class IntrospectionTokenVerifier:
    """Validate opaque bearer tokens with RFC 7662 and strict tenant binding."""

    def __init__(
        self,
        settings: McpHttpResourceServerSettings,
        *,
        http_client_factory: Callable[..., Any] | None = None,
    ):
        self.settings = settings
        self.oauth = settings.require_oauth()
        self._http_client_factory = http_client_factory

    async def verify_token(self, token: str):
        """Return MCP access metadata only for a live, scoped, tenant-bound token."""
        import httpx

        http_client_factory = self._http_client_factory or httpx.AsyncClient
        try:
            async with http_client_factory(
                auth=httpx.BasicAuth(
                    self.oauth.introspection_client_id,
                    self.oauth.introspection_client_secret,
                ),
                timeout=httpx.Timeout(10.0, connect=5.0),
                verify=True,
            ) as client:
                response = await client.post(
                    self.oauth.introspection_url,
                    data={"token": token, "token_type_hint": "access_token"},
                    headers={"Accept": "application/json"},
                )
                response.raise_for_status()
                payload = response.json()
        except (httpx.HTTPError, ValueError):
            return None
        if not isinstance(payload, dict):
            return None
        return _TokenIntrospectionPayload(
            active=payload.get("active"),
            iss=str(payload.get("iss", "")),
            sub=str(payload.get("sub", "")),
            aud=payload.get("aud"),
            exp=payload.get("exp"),
            scope=str(payload.get("scope", "")),
            client_id=payload.get("client_id"),
        ).to_access_token(
            token=token,
            oauth=self.oauth,
            public_url=self.settings.public_url,
        )

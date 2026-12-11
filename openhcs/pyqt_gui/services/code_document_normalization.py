"""OpenHCS plate-document normalization provider."""

from __future__ import annotations

from arraypipe.authoring.code_document_normalization import (
    CodeDocumentNormalizationStrategy,
    DeclarationT,
)
from openhcs.ui.shared.plate_manager_code_document import (
    PlateManagerCodeDocumentAuthority,
    PlateManagerOrchestratorCodePayload,
)


class PlateManagerDocumentNormalizationStrategy(CodeDocumentNormalizationStrategy):
    value_type = PlateManagerOrchestratorCodePayload

    def normalize_source(
        self,
        source: str,
        *,
        declaration_type: type[DeclarationT],
        clean_mode: bool,
    ) -> str:
        del declaration_type
        return PlateManagerCodeDocumentAuthority.render(
            PlateManagerCodeDocumentAuthority.from_source(source),
            clean_mode=clean_mode,
        )

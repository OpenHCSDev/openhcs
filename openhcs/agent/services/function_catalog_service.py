"""OpenHCS extension of the shared local function-catalog authority."""

from __future__ import annotations

from collections.abc import Callable

from arraypipe.agent.dto.function_parameter_dto import FunctionRuntimeContractSummary
from arraypipe.agent.services.local_function_catalog_service import (
    LocalFunctionCatalogService,
)
from arraypipe.callable.callable_contract import CallableContract

from openhcs.agent.services.function_catalog_contract_summary import (
    _runtime_contract_summary,
)


class FunctionCatalogService(LocalFunctionCatalogService):
    """Add OpenHCS CellProfiler declarations to the shared local catalog."""

    def _runtime_contract_summary(
        self,
        func: Callable,
        contract: CallableContract,
    ) -> FunctionRuntimeContractSummary:
        return _runtime_contract_summary(func, contract)

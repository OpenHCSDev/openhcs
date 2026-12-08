from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

from arraybridge.devices import HOST, AcceleratorDevice, Device

from openhcs.constants.constants import MemoryType
from openhcs.core.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.payload.runtime_slice_memory import uses_accelerator

StreamingConfig = Any


ArtifactInputPlans = Mapping[ArtifactSpecRef, ArtifactInputPlan]


ArtifactOutputPlans = Mapping[ArtifactSpecRef, ArtifactOutputPlan]


@dataclass(frozen=True)
class FrameworkDeviceBinding:
    """One framework-local GPU device selected for compiled execution."""

    memory_type: MemoryType
    device_id: int

    def __post_init__(self) -> None:
        if not uses_accelerator(self.memory_type):
            raise ValueError(
                "FrameworkDeviceBinding requires a GPU memory declaration, got "
                f"{self.memory_type.value!r}."
            )
        if isinstance(self.device_id, bool) or self.device_id < 0:
            raise ValueError(
                "FrameworkDeviceBinding.device_id must be a non-negative integer."
            )

    @property
    def device(self) -> AcceleratorDevice:
        """The accelerator this binding names, as its library counts them."""

        return AcceleratorDevice(self.device_id)


@dataclass(frozen=True)
class FrameworkDeviceAssignment:
    """Compiled framework-local device bindings for one step footprint."""

    bindings: tuple[FrameworkDeviceBinding, ...] = ()

    def __post_init__(self) -> None:
        memory_types = tuple(binding.memory_type for binding in self.bindings)
        if len(memory_types) != len(frozenset(memory_types)):
            raise ValueError(
                "FrameworkDeviceAssignment cannot bind one memory type twice."
            )

    @classmethod
    def from_mapping(
        cls,
        device_ids: Mapping[MemoryType, int],
    ) -> FrameworkDeviceAssignment:
        return cls(
            tuple(
                FrameworkDeviceBinding(memory_type, device_id)
                for memory_type, device_id in sorted(
                    device_ids.items(),
                    key=lambda item: item[0].value,
                )
            )
        )

    @classmethod
    def merge(
        cls,
        assignments: Sequence[FrameworkDeviceAssignment],
    ) -> FrameworkDeviceAssignment:
        """Merge compatible compiled assignments into one cleanup footprint."""

        device_ids: dict[MemoryType, int] = {}
        for assignment in assignments:
            for binding in assignment.bindings:
                existing = device_ids.get(binding.memory_type)
                if existing is not None and existing != binding.device_id:
                    raise ValueError(
                        f"Conflicting {binding.memory_type.value!r} device "
                        f"assignments: {existing} and {binding.device_id}."
                    )
                device_ids[binding.memory_type] = binding.device_id
        return cls.from_mapping(device_ids)

    def select(
        self,
        memory_types: frozenset[MemoryType],
    ) -> FrameworkDeviceAssignment:
        """Return the exact subset required by one compiled step."""

        selected = tuple(
            binding for binding in self.bindings if binding.memory_type in memory_types
        )
        if frozenset(binding.memory_type for binding in selected) != memory_types:
            missing = memory_types - frozenset(
                binding.memory_type for binding in selected
            )
            raise ValueError(
                "No framework-local device assignment exists for "
                f"{', '.join(sorted(item.value for item in missing))}."
            )
        return type(self)(selected)

    def device_for(self, memory_type: MemoryType) -> Device:
        """Return the declared local device; main memory for a library with no accelerators."""

        if not uses_accelerator(memory_type):
            return HOST
        for binding in self.bindings:
            if binding.memory_type is memory_type:
                return binding.device
        raise ValueError(
            f"No compiled device assignment exists for {memory_type.value!r}."
        )

    def cleanup_loaded(self) -> None:
        """Release loaded allocators in this exact compiled footprint."""

        failures: list[Exception] = []
        for binding in self.bindings:
            try:
                binding.memory_type.library.cleanup_loaded(binding.device)
            except Exception as error:
                error.add_note(
                    f"Cleanup failed for {binding.memory_type.value!r} "
                    f"device {binding.device_id}."
                )
                failures.append(error)
        if failures:
            raise ExceptionGroup(
                "Compiled framework cleanup failed",
                failures,
            )


@dataclass(frozen=True)
class InputConversionPlan:
    """Typed input-conversion section of a compiled step plan."""

    output_dir: Path
    backend: str
    uses_virtual_workspace: bool
    original_subdir: str


@dataclass(frozen=True, kw_only=True)
class OutputDirBackendMixin:
    """Shared output_dir, backend, dataset_root declarations."""

    output_dir: Path
    backend: str
    dataset_root: str
    sub_dir: str


@dataclass(frozen=True, kw_only=True)
class MaterializedOutputPlan(OutputDirBackendMixin):
    """Typed materialized-output section of a compiled step plan."""

    analysis_results_dir: str | None

    def for_plan_main_flow_materialization_summary(self):
        """Handle plan presence for _main_flow_materialization_summary."""
        return None if self.analysis_results_dir is None else str(self.analysis_results_dir)


@dataclass(frozen=True)
class SequentialRuntimeFilter:
    """One compile-resolved sequential component constraint."""

    component: type[Axis]
    value: str

    @property
    def component_name(self) -> str:
        return self.component.name


@dataclass(frozen=True)
class SequentialRuntimeFilterPlan:
    """Compile-resolved sequential filtering for one runtime context."""

    filters: tuple[SequentialRuntimeFilter, ...] = ()

    @classmethod
    def disabled(cls) -> SequentialRuntimeFilterPlan:
        return cls()

    @property
    def enabled(self) -> bool:
        return bool(self.filters)


@dataclass(frozen=True)
class RuntimeArtifactMaterializationPlan:
    """Compile-resolved runtime artifact materialization target."""

    persistent_enabled: bool = False
    persistent_backend: str | None = None

    @classmethod
    def disabled(cls) -> RuntimeArtifactMaterializationPlan:
        return cls()

    def persists_to_backend(self, backend: str) -> bool:
        """Own admission of a storage target to persistent artifact publication."""
        return (
            self.persistent_enabled and self.require_persistent_backend() == backend
        )

    def require_persistent_backend(self) -> str:
        if self.persistent_backend is None:
            raise RuntimeError(
                "Runtime artifact materialization plan has no persistent backend."
            )
        return self.persistent_backend

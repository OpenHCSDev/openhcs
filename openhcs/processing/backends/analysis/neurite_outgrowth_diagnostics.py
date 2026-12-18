from __future__ import annotations

from dataclasses import dataclass, fields

import numpy as np
from arraypipe.artifacts.main_flow_specs import MainFlowPlaneProjectionOutputSpec
from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
    SpatialGraphArtifactType,
)
from arraypipe.array_artifacts.payload_relations import ObjectArtifactMemberSubjectRelation
from arraypipe.artifacts.sidecars import QaCheckpoint
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.artifacts.streaming import OnDemandStreaming
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import (
    ImageFileOptions,
    NameByArtifactName,
)
from arraypipe.memory.decorators import image_payload_boundary

from openhcs.domains.microscopy.roi.options import (
    ROIOptions,
    SpatialGraphROIOptions,
    SWCOptions,
)
from openhcs.processing.backends.cellprofiler.segmentation.primary_object_diagnostics import SelectedDiagnosticPlaneImageOutput

NEURITE_OBJECT_LABEL_MATERIALIZATION = MaterializationSpec(
    ROIOptions(),
    ImageFileOptions(
        filename_suffix=".labels.tif",
        filename_identity=NameByArtifactName,
    ),
)


UNIFIED_NEURONS_OUTPUT = ArtifactSpec.output(
    "neurons",
    ObjectLabelsArtifactType,
    materialization=NEURITE_OBJECT_LABEL_MATERIALIZATION,
    relations=(ObjectArtifactMemberSubjectRelation(),),
)


NEURITE_MORPHOLOGY_OUTPUT = ArtifactSpec.output(
    "neurite_morphology",
    SpatialGraphArtifactType,
    materialization=MaterializationSpec(
        SWCOptions(),
        SpatialGraphROIOptions(),
    ),
    relations=(
        ObjectArtifactMemberSubjectRelation(
            source=UNIFIED_NEURONS_OUTPUT.ref(),
            member_id_field="label",
        ),
    ),
)


def _neurite_qa_checkpoint_output(name: str) -> ArtifactSpec:
    """Declare a source-identifiable plane checkpoint from the assembled stack."""

    return MainFlowPlaneProjectionOutputSpec.output(
        name,
        ImageArtifactType,
        sidecar_role=QaCheckpoint,
        materialization=MaterializationSpec(
            ImageFileOptions(filename_suffix=f"_{name}.checkpoint.tif")
        ),
        viewer_streaming=OnDemandStreaming,
    )


@dataclass(frozen=True)
class NeuriteDiagnosticPlanes:
    """The declared plane fields own checkpoint order and projection."""

    @classmethod
    def artifact_specs(cls) -> tuple[ArtifactSpec, ...]:
        return tuple(
            _neurite_qa_checkpoint_output(f"neurite_{field.name}")
            for field in fields(cls)
        )

    def selected_outputs(
        self, source_index: int
    ) -> tuple[SelectedDiagnosticPlaneImageOutput, ...]:
        return tuple(
            SelectedDiagnosticPlaneImageOutput(
                getattr(self, field.name)[None], (source_index,),
            )
            for field in fields(self)
        )


@dataclass(frozen=True)
class NeuriteAdmissionPlanes(NeuriteDiagnosticPlanes):
    """Original consumed stage values; field order owns checkpoint order.

    threshold_support precedes optional seeded-component retention;
    retained_support follows it. With retention disabled they are the same
    computed support, not evidence of an executed seed gate. local_support is
    the independent consumed-unit response gate, before intersection/body exclusion.
    With enhancement disabled, enhanced_response is NaN (not computed), and
    threshold_support and retained_support expose the local support actually
    consumed, not a fictitious enhanced threshold execution.
    """

    enhanced_response: np.ndarray
    threshold_support: np.ndarray
    retained_support: np.ndarray
    local_response: np.ndarray
    local_support: np.ndarray
    soma_attachment_response: np.ndarray


def _raw_processing_leaf(func):
    """Resolve a composed leaf's runtime body through its callable contract.

    The bare arrays this module builds become payloads where they enter the leaf.
    """

    return image_payload_boundary(
        CallableContract.from_callable(func).resolve_raw_runtime_callable()
    )

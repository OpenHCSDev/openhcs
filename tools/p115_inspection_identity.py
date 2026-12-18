"""Owned image callable for the isolated inspection workflow."""

from arraypipe.memory import numpy
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.callable.function_contracts import artifact_outputs


@numpy
@artifact_outputs(ArtifactSpec.output("InspectionImage", ImageArtifactType))
def p115_inspection_identity(image):
    return image

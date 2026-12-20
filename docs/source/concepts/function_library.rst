Function library
================

OpenHCS integrates image-processing callables from CPU and GPU libraries plus
native and CellProfiler-compatible implementations. A callable declaration
supplies the metadata used by the compiler and authoring interfaces.
Availability also depends on installed libraries and the current process policy.

Callable contract
-----------------

``CallableContract`` is the compiler-visible authority for a function. It can
declare:

- input, output, and execution memory types;
- artifact inputs and outputs;
- runtime-bound parameters;
- required axis roles, variable-component stack requirements, and allowed
  grouping roles;
- ``ProcessingContract``;
- runtime adapter and image execution mode;
- axis- or plate-level execution scope.

Callables can also declare preparation hooks. Catalogue modules prepare their
owned declarations before registry wrapping.

Image transport
---------------

The configured assembled stack axis is not necessarily physical Z, and that
assembly alone does not determine the callable's input rank. The complete
callable contract and invocation environment determine per-plane, whole-stack,
flexible, or volumetric-to-slice handling; ``ProcessingContract`` contributes
one part of that contract.

Functions may return images, object labels, measurements, relationships,
tables, grids, files, or structured combinations. “All functions return 3D
arrays” is not part of the current contract.

Memory backends
---------------

ArrayBridge owns memory-type detection, conversion, generic callable memory
metadata, and framework-local device mechanics for NumPy, CuPy, PyTorch, JAX,
TensorFlow, and pyclesperanto. Its decorators, composed by
``arraypipe.memory.decorators``, distinguish the input and output
boundaries from the framework that executes the function body. ArrayPipe adds
processing semantics; compilation derives the declared framework footprint and
plans conversions and device assignments. Generic converter and device
internals belong in ArrayBridge documentation.

Function patterns
-----------------

Functions appear in a ``FunctionStep`` as a callable, callable/kwargs tuple,
chain, or dictionary pattern. Signature analysis validates user kwargs while
runtime-bound parameters remain owned by the contract and adapter. An
enum-annotated parameter requires a member of the declared enum at compiled
invocation validation. An explicit authoring decoder can convert declared wire
values first; passing an undecoded string directly as a callable kwarg does not
satisfy that validation.

Callable contracts and library registries project declared non-authorable
parameters into shared form exclusions. Runtime context and artifact inputs
remain supplied by their contract/adapter owners. Other excluded parameters
remain runtime-supplied or at their declared defaults; algorithm parameters such
as a filter radius or sigma remain authored values.
Function-level configuration overrides and execution controls are editable
settings rather than injected objects. Explicit values in a function pattern,
such as dtype conversion or slice-by-slice processing, survive form and code
editing.

Finding functions
-----------------

The GUI and local MCP authoring interfaces query the execution endpoint's
current function catalogue. Selecting a result transports its exact compiler
reference and declared processing contract into the authoring process without
reconstructing the complete catalogue there. Prefer those surfaces over copying
backend module paths into scripts: processing-library versions and discovered
functions can vary by installed extras and hardware. An optional backend appears
only when its registry can load its runtime and declared module inventory.

Desktop parameter forms use callable declarations and owner-declared
exclusions to select editable parameters. Runtime-owned inputs stay outside
those authored values.

OpenHCS-native catalogue admission checks that every declared input, output,
and execution framework is installed and allowed by the current process policy.
Check custom callable availability in the intended execution environment too.
The browsable native catalogue contains public module declarations; private
decorated helpers remain internal unless an explicit pipeline transports their
callable identity.

Choosing preprocessing
----------------------

Choose preprocessing from the image defect and downstream measurement, not from
a generic recipe. Search the live registry with the intended operation, inspect
the returned callable's full description and contract, and keep the untreated
image available for comparison.

Percentile normalization remaps intensity endpoints. Per-plane normalization is
useful when each plane needs its own robust contrast scale, but independently
fitted scales can erase real intensity differences between planes. Stack
normalization uses one pair of endpoints for the assembled input, so unclipped
pixels share one fitted scale
within that invocation. Values outside the fitted range can still clip, and
independently fitting each well or site can erase between-sample differences.
Do not treat either form as preserving absolute intensity calibration.

White top-hat filtering estimates local background from a spatial
structuring-element scale. It is appropriate for bright targets smaller than
that scale on slowly varying background. A radius near the target size can erase
or distort the target, while a radius that is too large may leave background
variation. The native NumPy route can downsample its background estimate;
inspect that approximation as well as the radius. For quantitative assays, it is
often safer to use the transformed image for detection and measure intensity on
a raw or separately validated
illumination-corrected image.

Illumination or flat-field correction addresses repeatable acquisition bias.
Division models multiplicative shading; subtraction models additive background.
Estimate a field from comparable images, keep acquisition channels separate, and
avoid pooling conditions whose real spatial patterns could be learned as
background. Local top-hat subtraction and global flat-field correction solve
different problems and are not interchangeable.

Smoothing and denoising trade noise suppression for edge, texture, and
small-object fidelity. Choose a spatial scale below the smallest structure that
must remain detectable. A method that improves one segmentation preview may
still invalidate texture, morphology, or intensity measurements.

Validate preprocessing on a bounded, representative set spanning plate
positions, controls, weak and strong signals, and expected acquisition
variation. Compare raw and processed images and distributions; inspect clipping,
halos, residual gradients, lost small structures, and changed object intensity.
Then validate the downstream segmentation or measurement against assay-specific
expectations supplied by the domain expert. Supply those expectations
explicitly; an executable callable is not an assay-validation result.

Custom functions
----------------

A custom callable should declare its memory type through
``arraypipe.memory.decorators`` and its processing contract through
``arraypipe.array_callable.processing_contracts``. Add artifact declarations
when the callable consumes or produces semantic values beyond main-flow image
data. These shared declarations are used by UI forms, code transport, memory
planning, and runtime execution.

See :doc:`../user_guide/custom_functions`,
:doc:`../architecture/processing_semantics`, and
:doc:`../architecture/artifact_contract_system`.

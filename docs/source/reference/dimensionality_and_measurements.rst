Dimensionality and measurement capabilities
============================================

Use this reference to distinguish plane-local processing from true volumetric
processing and to inspect the measurement routes below. Read the selected
callable's processing contract together with its image-input mode, label-input
mode, and label domain; the contract name alone does not determine execution.

How dimensionality is declared
------------------------------

The effective execution domain is determined by these declarations:

``variable_components``
  Declares which microscopy components are assembled along the outer stack
  axis. Selecting Z describes the component identity; it does not by itself
  select volumetric processing.

``ProcessingContract``
  Selects per-plane, whole-stack, flexible, or stack-to-plane execution under
  the natural input mode. ``Pure2DContract`` splits along a declared plane axis;
  without a split it invokes the callable once on the unsplit value.
  ``FlexibleContract`` selects between per-plane and whole-stack execution
  through its slice-by-slice control.

Image and object-label input modes
  ``FullStackExecution`` invokes the whole-stack path even when the callable
  declares ``Pure2DContract``. ``FullStackLabels`` also selects whole-stack image
  execution. ``SliceAlignedLabels`` consults the label scope: payload-scoped
  labels are not automatically sliced into independent plane domains.

Object-label domain
  ``PayloadLabelScope`` (profile name ``payload``) means one object-ID domain
  across the complete label payload. ``PlaneLabelScope`` (profile name
  ``plane``) means independent object-ID domains for the outer planes.

Array dimensionality alone does not declare a plane axis. An unannotated NumPy
array is passed through as one value; plane slicing follows the payload's
declared axis rather than guessing from its rank.

Current segmentation boundary
-----------------------------

.. list-table::
   :header-rows: 1
   :widths: 28 26 46

   * - Route
     - Current domain
     - Consequence
   * - CellProfiler-compatible ``Watershed``
     - Complete image payload
     - Accepts a 3D image domain and emits payload-scoped labels, so an object
       can span Z planes.
   * - ``IdentifyPrimaryObjects``
     - ``Pure2DContract``
     - Declares per-plane execution for a payload with a runtime plane axis.
   * - ``IdentifySecondaryObjects``
     - ``Pure2DContract``
     - Its input normalizer requires projected 2D image and label planes.
   * - ``IdentifyTertiaryObjects``
     - ``Pure2DContract``
     - Requires projected 2D primary and secondary label planes.

Per-plane invocation is not cross-plane object stitching. To measure one
object across Z, supply a volumetric segmentation with a payload-scoped label
domain rather than treating repeated plane-local label IDs as global IDs.
An object-ID domain records identity; it does not establish biological validity.

Current volumetric measurements
-------------------------------

``MeasureObjectIntensity`` uses ``SliceAlignedLabels``. A payload-scoped 3D
label domain selects whole-stack measurement, and rows follow the object-ID
domain rather than independently numbering objects on each Z plane. Its fields
include Z positions for intensity centre of mass and maximum intensity.

``MeasureObjectSizeShape`` accepts full-stack labels. For 3D objects it emits
the volumetric schema, including ``Volume``, ``SurfaceArea``, ``Center_Z``,
``BoundingBoxVolume``, Z bounds, extent, Euler number, axis lengths, and
equivalent diameter. It does not relabel those values as 2D area features.

``measure_image_volume_occupied_binary`` and
``measure_image_volume_occupied_objects`` report occupied volume, surface area,
and total volume. Occupied and total volumes are voxel counts. The optional
``spacing`` argument is in Z, Y, X order and scales the surface-area calculation;
omitting it uses unit spacing. It does not convert voxel counts into physical
volumes.

Checking other measurements
----------------------------

A family name does not establish volumetric support. For another callable,
check its processing contract, image and label input modes, label scope, and
output schema. A 3D label domain must reach the measurement without being
reinterpreted as independent 2D planes.

Validation boundary
-------------------

``benchmark/manifests/official30_portable_axis1.json`` declares the
``cp_tutorial_3d_monolayer`` case and its external
``3d_monolayer_final.cppipe`` recipe, with ``value_only`` enabled. This manifest
entry is a case declaration, not a passing comparison result or proof that the
external images and reference outputs are available.

Read :doc:`../architecture/measurement_equivalence_system` for the equivalence
policy. A qualified result applies to its recorded pipeline, inputs, reference
outputs, and comparison policy; it does not establish 3D support for every
function. See :doc:`../concepts/data_dimensions` for the dimensionality mental
model.

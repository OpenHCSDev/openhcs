Data dimensions and execution axes
==================================

High-content microscopy data varies over semantic components such as well,
site, channel, Z plane, and timepoint. OpenHCS keeps those identities separate
from raw ndarray dimensions.

Plate and execution axis
------------------------

The orchestrator discovers axis keys through the dataset-source model. Each
active ``AxisFamily`` declares one ``PartitionAxis``—``Microscopy.Well`` for
microscopy—as the multiprocessing execution axis. Compilation creates typed
plan sets for selected axis values; sequential-axis configuration can also
create combination contexts.

Image stack axis
----------------

The runtime assembles source planes into an image stack, including for logical
single-plane inputs. The effective processing contract and adapter determine
whether the underlying algorithm receives individual planes, the full stack,
or a nominal image payload.
``variable_components`` declares which semantic components vary along the stack
axis. The axis might represent sites, channels, Z planes, or another declared
component; it must not be called Z merely because it occupies array axis 0.

Grouping
--------

``group_by`` partitions assembled arrays after stack construction. Dictionary
function patterns route groups to different callable patterns. A non-dictionary
pattern does not gain different callable semantics from grouping.

Processing locality
-------------------

An array that contains several Z planes is not automatically treated as one
volumetric object domain. Component axes describe what the data contains;
callable declarations describe how a function consumes it.

``ProcessingContract`` subclasses control how a callable handles the assembled
runtime stack independently of the component identities:

- ``Pure2DContract``: each plane is semantically independent;
- ``Pure3DContract``: the callable depends on the full stack;
- ``FlexibleContract``: an explicit control selects either semantic mode;
- ``VolumetricToSliceContract``: a stack is consumed into a collapsed plane
  domain.

Other callable declarations can preserve a complete image payload or a
full-stack object-label input. The effective behaviour therefore comes from
the callable's complete contract, not from array shape or one contract class in
isolation. For example, the CellProfiler-compatible Watershed route consumes a
complete 3D payload, whereas ``IdentifyPrimaryObjects``,
``IdentifySecondaryObjects``, and ``IdentifyTertiaryObjects`` currently operate
plane by plane.

Object identity across Z
------------------------

Object labels make the distinction explicit through ``ObjectLabelDomainScope``
subclasses:

``PayloadLabelScope`` (payload domain)
  One object-ID domain applies across the complete label payload. A label may
  span several Z planes, and volumetric measurements use that whole-payload
  object domain.

``PlaneLabelScope`` (plane domain)
  Each outer plane has an independent object-ID domain. The same integer label
  on two planes does not imply the same biological object, and OpenHCS does not
  silently stitch those labels into a volume.

This is why a pipeline can contain true volumetric segmentation and
measurement steps alongside plane-local steps without a global 2D/3D mode.
Choose functions whose declared dimensional behaviour matches the biological
question.

Runtime identity
----------------

Image and object-label payloads use declared plane/domain and source metadata.
Artifact keys carry an execution-axis scope with optional component/value and
fixed-component coordinates. Keep those identity declarations distinct from
raw ndarray rank.

Example
-------

.. code-block:: python

   from arraypipe.config.pipeline_config import LazyProcessingConfig, ProcessingConfig
   from arraypipe.array_steps.function_step import FunctionStep
   from openhcs.domains.microscopy.axes import Microscopy

   processing = ProcessingConfig(
       variable_components=[Microscopy.Site],
       group_by=Microscopy.Channel,
   )
   step = FunctionStep(
       func={"1": nuclei, "2": neurites},
       processing_config=LazyProcessingConfig.from_config(processing),
   )

Here, site defines the stack axis and channel partitions those site stacks for
dictionary routing. Neither setting alone declares whether ``nuclei`` or
``neurites`` has per-plane or whole-stack semantics; their callable contracts
do that.

See :doc:`../reference/dimensionality_and_measurements` for the current
capability boundary and :doc:`../architecture/processing_semantics` for the
compiler/runtime model.

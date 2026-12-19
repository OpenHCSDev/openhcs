Storage and materialization
===========================

OpenHCS uses ArrayPipe to separate semantic artifact identity from storage.
For managed pipeline outputs, declarations and compiler plans determine where
values live and which outputs persist. A callable's own file-writing behavior
is separate from that managed materialization contract.

Three storage intents
---------------------

``read_backend``
  How plate/source inputs are read. The default ``ReadAuto`` choice delegates
  backend selection to the active dataset source.

``intermediate_backend``
  Where ordinary step results are stored between steps. Memory is the normal
  default, but a compiled plan may select another backend when required.

``materialization_backend``
  Where explicitly materialized outputs persist, such as disk, Zarr, or an
  application-specific backend.

These settings live in ``VFSConfig`` and its lazy projections. PolyStore owns
the generic ``ZarrConfig``, compressor factory registry, and chunk-strategy
enum. ArrayPipe contributes a fieldless registered subtype so those exact storage
identities participate in global, pipeline, and step configuration without a
second enum or field declaration.

Disk TIFF compression
---------------------

``TiffConfig`` controls lossless compression for disk-backed TIFF outputs,
including ordinary main-flow images and explicitly materialized named images.
It is separate from Zarr compression and does not change non-TIFF artifacts or
viewer streams. The default ``NONE`` retains uncompressed output; ``DEFLATE``
uses the declared ``compression_level`` from 1 to 9. PolyStore owns the codec
and writer behavior, while ArrayPipe resolves the configuration for a pipeline
and passes it to disk materialization. See :doc:`../reference/configuration`
for exact fields and defaults.

Compression preserves the dtype and pixel values produced by the callable.
For a smaller 8-bit display image, set the existing callable-level dtype policy
on the image-producing function instead; this changes values before storage.
See :doc:`../user_guide/dtype_conversion` for the conversion boundaries.

Artifacts first, paths second
-----------------------------

Callable and module contracts declare typed artifact inputs and outputs. The
artifact graph resolves producers and dependencies. Path planning then adds
backend addresses and materialization targets to typed plans.

A Python output-slot name or ``@artifact_outputs`` declaration does not make a value persistent. Materialization is an explicit configuration and
artifact-plan decision.

Runtime storage
---------------

``RuntimeValueStore`` records typed runtime values under semantic artifact keys
and exact backend locations. A later producer may explicitly replace the current
binding while retaining observations of those writes. Runtime cleanup can
retire unneeded payloads and their observation records while preserving cursor
positions. Observation availability follows runtime retention and cleanup.
Consumers use compiled typed queries rather than searching filenames.

Runtime materialization likewise distinguishes an artifact's semantic source
identity from the complete source identity used to form an output filename.
Path construction may fill missing filename coordinates without changing the
artifact metadata or reintroducing an axis that processing collapsed.

PolyStore boundary
------------------

PolyStore owns generic ``FileManager`` behavior, backend registration and
lifecycle, formats, ROI, virtual workspaces, ``SourcePixelRef``, address
resolution, and Zarr backend configuration mechanics. ArrayPipe owns backend
intent in pipeline configuration, source-binding and virtual-workspace
projection, artifact/materialization plans, and runtime-store consistency with
compiled paths. OpenHCS supplies the microscopy-specific OMERO, source, ROI,
and viewer integrations.

Output discovery
----------------

Inspect compiled artifact plans for intended output locations. Returned
materialization records and retained runtime observations describe produced
outputs. A planned path alone does not prove a file was written. Do not assume
every step creates a disk directory or that the physical layout itself expresses
artifact semantics.

See :doc:`../architecture/artifact_contract_system`,
:doc:`../architecture/runtime_value_system`, and
:doc:`../architecture/external_foundations`.

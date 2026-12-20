OMERO integration
=================

OMERO support crosses the following ownership boundaries:

``omero_openhcs``
  Owns the OMERO.web application, templates, and application-level integration.
  OpenHCS declares its bundled source under ``openhcs/omero/plugin``;
  the plugin also has its own development install described there.

PolyStore
  Owns generic storage backends, virtual paths, source references, and ROI
  persistence primitives. Its OMERO declarations own text formats and MIME
  types, table parsing and service readiness, image-plane batching, and the
  canonical OMERO well and plane addresses.

ArrayPipe
  Owns generic dataset/source bindings, compilation, and execution contracts
  used with the selected storage backend.

OpenHCS
  Supplies the OMERO microscope integration and processing callables, plus the
  packaged ``openhcs/omero`` deployment bundle and instance lifecycle. The lifecycle
  accepts a connection only after the PolyStore table-service declaration
  reports readiness; a responsive Blitz gateway alone is not the complete
  storage contract.

``OMEROLocalBackend`` generates and parses concrete virtual image identities
through its own ``OMEROPlaneAddress`` declaration. Pattern discovery projects
symbolic fields through PolyStore's matching ``OMEROPlaneFilenameTemplate``.
OpenHCS's ``OMEROFilenameParser`` maps both boundaries into
``FilenameParseResult`` by consuming PolyStore's address and template
declarations rather than duplicating their filename grammar.

The packaged ``openhcs/omero`` bundle owns deployment configuration;
``omero_openhcs`` owns the web panel. The bundled panel is declared an alpha
prototype, not a supported execution entry point. Follow its documented
compatibility gate before deployment: package presence or a reachable socket
does not establish compatibility with current pipeline submission. Do not copy
credentials into pipeline source or assume that a remote OMERO plate is a local
directory.

The default Compose declaration starts the pinned upstream OMERO.web viewer. It
does not install or expose the alpha ``omero_openhcs`` panel. The packaged stack
uses development credentials and publishes service ports without a loopback-only
binding; do not expose it to an untrusted network.

Use ``OMEROInstanceManager`` for connection and gateway-plus-table-service
readiness checks. By default, its local connection settings and stack come from
the packaged Compose declaration. It also accepts explicit host, port,
web-port, user, and password overrides for a remote instance. Start Docker
before requesting the packaged local stack. The manager waits briefly for an
already-starting daemon to become responsive, but host daemon lifecycle remains
outside the OpenHCS integration boundary. During a manager-started Compose
startup, repository creation and the OMERO table component may finish
independently. If the table component stops before the repository exists, the
manager waits for PolyStore's managed-repository declaration, restarts that
component within the selected Compose stack, and rechecks table readiness.
Recovery is enabled when this manager successfully started Compose, including
a caller-supplied ``docker_compose_path``; it is not
restricted to the default packaged file. Attaching to an already-running stack
does not enable this recovery path.

Durable artifact materialization
--------------------------------

OpenHCS passes image-directory context through the selected PolyStore
``DataSink.contextual_save_kwargs()`` interface. The backend supplies its own
save arguments; generic materialization consumes them without OMERO-specific
dispatch. ``OMEROLocalBackend`` supplies the virtual ``images_dir`` used to link
related artifacts. Its own ``save_batch()`` resolves image-plane coordinates
through ``OMEROPlaneAddress`` when creating a derived output plate or adding
missing well/site images. Existing well/site images are skipped rather than
overwritten.

Analysis consolidation consumes CSV content from the execution ledger and asks
FileManager to write summaries through the compiled backend. It does not reopen
an OMERO virtual path as a local file. PolyStore's text-format members carry the
supported extension, MIME type, and table parser together, while its table
service checks OMERO's declared readiness and repository before creating a
table.

The ``/omero/plate_<id>/...`` namespace is a virtual POSIX namespace, not a host
filesystem path. The backend's derived-output path parser normalizes separators
with ``PurePosixPath`` before extracting the plate/output identity.
``OMEROWellAddress`` also supports multi-letter row labels used by plate formats
beyond 26 rows.

Compiler contract
-----------------

``OMEROHandler`` implements the shared ``DatasetSource`` contract and uses
``OMEROMetadataHandler`` to query native plate metadata. For the generic
main-flow and named-input model, see :doc:`pipeline_compilation_workflow`.
Runtime workers use the configured PolyStore backend; connection hosts and
credentials come from that backend's connection contract, not virtual path
strings.

A connected backend serializes host, port, and username for worker
reconstruction, not the password. Configure the matching credential in that
worker's ``OMERO_PASSWORD`` environment before
execution; PolyStore's fallback differs from the packaged Compose development
login. A successful parent-process connection does not prove that a reconstructed
worker can authenticate.

Testing
-------

Keep unit tests at the owner boundary: use fake source references or backends
for compiler tests, PolyStore backend tests for generic I/O, and deployment
integration tests under ``tests/integration`` for the packaged
``openhcs/omero`` live-server behaviour. The general integration test skips its
local-file materialization checks for OMERO; successful execution alone does not
certify the remote outputs. Test ``omero_openhcs`` separately
against its documented panel compatibility gate. See
:doc:`../development/omero_testing`.

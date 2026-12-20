External integrations
=====================

OpenHCS integrates external tools by lowering them into public declarations or
by adapting them at a typed runtime boundary. An integration must not create a
parallel pipeline, source, artifact, or execution model.

CellProfiler
------------

The ``.cppipe`` importer parses CellProfiler modules and lowers them to
``PipelineConfig`` plus ``FunctionStep`` declarations. Module declarations own
their callable, artifact, and headless-import semantics; interactive-only
modules fail explicitly. See :doc:`cellprofiler_interop`.

Microscope and storage sources
------------------------------

Registered ``DatasetSource`` implementations connect filename/metadata
semantics to PolyStore source references and virtual workspaces. ArrayPipe owns
the source-selection family and compiler bindings; OpenHCS supplies microscopy
sources and PolyStore owns generic storage. See
:doc:`microscope_handler_integration` and :doc:`source_model`.

Viewers and remote execution
----------------------------

ZMQRuntime owns generic transport, execution lifecycle, progress, cancellation,
and viewer process primitives. PolyStore owns generic streaming backends.
ArrayPipe owns execution payloads, progress projection, streaming declarations
and cooperative worker-lane cancellation. OpenHCS supplies the application
transport and its Napari/Fiji visualizer adapters. ZMQRuntime keeps terminal
execution state immutable and targets cancellation by execution identity;
ArrayPipe maps that interruption onto the exact orchestrator and its workers.
See :doc:`streaming_boundary_and_wrappers`.

OMERO
-----

OpenHCS owns its packaged Compose deployment and connection/instance lifecycle;
starting the Docker daemon remains an operator task. Its packaged OMERO.web
service does not enable the alpha ``omero_openhcs`` panel. That panel is a
development-only prototype, not a supported OpenHCS execution entry point.
PolyStore owns generic OMERO storage primitives. OpenHCS consumes the resulting
source/backend through normal source binding and compilation. See
:doc:`../guides/omero_integration`.

Boundary rule
-------------

Concrete integration details belong on their module, artifact, source,
measurement, or strategy declaration. Generic consumers query those authorities
or their nominal registries. Registry discovery may import its kernel package
and the active domain's declared extension modules; that discovery belongs to
the registry owner, not a second enumeration in each consumer.

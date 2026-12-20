pyclesperanto integration
=========================

ArrayBridge owns pyclesperanto array detection, conversion, stacking, device
selection, dtype handling, and cleanup policy. OpenHCS owns callable discovery,
processing contracts, compiler integration, and its processing-function
library.

To add an OpenHCS pyclesperanto callable:

1. place it in the owning processing module;
2. import and apply the ArrayPipe ``pyclesperanto`` decorator;
3. declare the correct ``ProcessingContract`` and any required axes, artifacts,
   or runtime-bound parameters;
4. let the registered library strategy expose it to discovery;
5. test its callable contract, dimensional semantics, and runtime behavior.

For example:

.. code-block:: python

   from arraypipe.memory import pyclesperanto
   from arraypipe.array_callable.processing_contracts import Pure3DContract

   @pyclesperanto(contract=Pure3DContract)
   def gaussian_volume(image, sigma: float = 1.0):
       import pyclesperanto as cle

       return cle.gaussian_blur(image, sigma_x=sigma, sigma_y=sigma, sigma_z=sigma)

The ArrayPipe wrapper preserves callable metadata while ArrayBridge declares the
input, output, and execution framework roles. Compilation collects those roles,
resolves an available pyclesperanto device, and stores the framework-local
binding on the compiled step and its invocations. A missing required package
or an empty framework device roster fails compilation; this path does not
silently substitute NumPy execution. Runtime enters the compiled device scope,
which selects that device and restores
the previously selected device on exit. The callable must not select a
process-global device itself.

Worker teardown merges the compiled device assignments and calls the owning
library's cleanup hook. Pyclesperanto currently inherits ArrayBridge's no-op
allocator cleanup. Device-scope restoration changes device selection; it does
not flush the device allocator.

Discovered pyclesperanto signatures can expose ``output_image``,
``output_image_matrix``, and ``device`` parameters. ``PyclesperantoRegistry``
adds those names to the discovered adapter's parameter exclusions, alongside
the shared registry's other non-authorable controls. They are runtime-owned
controls, not algorithm settings to author in a pipeline; leave their library
defaults in place.

Do not duplicate ArrayBridge framework configuration, append the function to a
manual catalog, or make generic compiler code import the concrete
pyclesperanto module. If a framework behavior is missing, extend the
ArrayBridge authority; if an OpenHCS semantic is missing, extend the callable or
registry declaration that owns it.

See :doc:`callable_artifact_authoring`,
:doc:`../guides/memory_type_integration`, and
:external+arraybridge:doc:`ArrayBridge documentation <index>`.

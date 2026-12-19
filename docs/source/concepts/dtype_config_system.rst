Data-type conversion configuration
==================================

``DtypeConfig`` is ArrayPipe's configuration projection of ArrayBridge's nominal
``DtypeConversionConfig``. It controls the dtype policy applied to a decorated
callable's main output. For a tuple result, ArrayBridge converts the first
(main) element and leaves auxiliary results unchanged.

Modes
-----

``NATIVE_OUTPUT``
  Preserve the callable/framework's natural output dtype. This is the ArrayPipe
  pipeline default used by OpenHCS.

``PRESERVE_INPUT``
  Convert the result back to the input dtype using ArrayBridge's declared
  scaling behavior.

Explicit dtype members
  Force a supported target such as ``UINT8``, ``UINT16``, ``INT16``, ``INT32``,
  ``FLOAT32``, or ``FLOAT64`` when the installed ArrayBridge version exposes
  that member.

Configuration
-------------

.. code-block:: python

   import openhcs  # Activate the microscopy application before its kernel config.
   from arraybridge.decorators import DtypeConversion
   from arraypipe.config.dtype_config import DtypeConfig

   preserve = DtypeConfig(
       default_dtype_conversion=DtypeConversion.PRESERVE_INPUT,
   )

Global, pipeline, and step ObjectState scopes can provide inherited dtype
configuration. A step-level value is passed through the ``dtype_config`` field
of ``FunctionStep``; it is independent of ``processing_config``.

Callable boundary
-----------------

ArrayBridge memory decorators expose a runtime-bound ``dtype_config`` parameter
through the callable contract. ArrayPipe resolves the inherited configuration and
the compiler plans any memory conversion. A function occurrence may supply an
explicit ``dtype_config`` override; the compiler consumes it into that
invocation's configuration binding before validating ordinary function kwargs.
Injected runtime objects remain owned by their runtime declarations.

Ownership
---------

ArrayBridge owns conversion runners, dtype scaling, framework-specific transfer,
and direct-call defaults. Its default for a direct decorated call outside the
pipeline is ``PRESERVE_INPUT``; that is distinct from the pipeline's
``NATIVE_OUTPUT`` default. ArrayPipe integrates ObjectState configuration
inheritance with callable contracts and compiled execution.

See :doc:`function_library` and
:doc:`../architecture/external_foundations`.

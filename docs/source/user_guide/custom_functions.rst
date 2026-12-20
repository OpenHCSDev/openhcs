Creating custom functions
=========================

Custom functions are normal Python callables with an OpenHCS memory decorator.
The decorator declares their input, output, and execution framework roles for
the callable contract used by discovery and compilation. Each source registered
with the custom-function manager must contain exactly one public decorated
processing function.

From the desktop application, choose **Tools > Custom Functions > Create New
Function**. Write one decorated processing function in the editor. Registration
checks the source and callable contract before publishing the function in the
OpenHCS function catalog.

.. code-block:: python

   from arraypipe.memory.decorators import numpy
   from arraypipe.array_callable.processing_contracts import Pure2DContract

   @numpy(contract=Pure2DContract)
   def subtract_background(image, *, offset=100):
       return image - offset

Choose the processing contract deliberately:

- ``Pure2DContract`` means each plane is semantically independent;
- ``Pure3DContract`` means the result depends on the whole stack;
- ``VolumetricToSliceContract`` consumes a volume and returns plane-local output;
- ``FlexibleContract`` is for callables that explicitly support either form.

Do not attach compiler fields manually or inspect array framework names inside
the function. Declare memory, locality, required axes, runtime parameters, and
artifacts through their owning decorators/contracts. For advanced authoring,
see :doc:`../development/callable_artifact_authoring`.

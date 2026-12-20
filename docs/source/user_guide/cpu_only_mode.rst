CPU-only mode
=============

Install OpenHCS without the ``gpu`` extra. For a desktop session, pass
``--no-gpu``:

.. code-block:: bash

   openhcs --no-gpu

For any OpenHCS entry point, set the process-wide authority before startup:

.. code-block:: bash

   OPENHCS_CPU_ONLY=true openhcs

Both forms select the same CPU-only policy. The GUI launch handler applies
``--no-gpu`` before its optional-dependency checks and application construction.
Discovery skips registry declarations without CPU-only support, compilation
rejects remaining GPU-framework requirements, and the process policy reaches
the managed execution server and worker processes. A GPU-only callable should
fail during selection or compilation rather than fall back silently to an
unrelated implementation.

This policy is not a Python import sandbox. Custom source or third-party setup
can still import a GPU library directly; avoid those imports in a CPU-only
workflow.

For reproducible CPU environments, also avoid installing optional CUDA
libraries. ``CUDA_VISIBLE_DEVICES`` controls device visibility in the usual way,
but it is not a replacement for the OpenHCS discovery policy.

Use NumPy-backed callables or an explicitly CPU-capable implementation. Memory
framework choice is owned by callable contracts; do not patch the function
registry or compiled plans to force a backend.

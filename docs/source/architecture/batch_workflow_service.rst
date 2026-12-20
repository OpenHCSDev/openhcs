Compiling and running datasets
==============================

ArrayPipe's ``Session`` compiles and runs datasets through one shared workflow.
OpenHCS's desktop composes that session with microscopy declarations and its
Plate Manager (:doc:`plate_manager_services`).

Compile-only flow
-----------------

1. ``Session.compile_datasets`` rejects targets with active work, supersedes
   their previous terminal rows, and marks the requested targets compile-pending.
2. After connecting, each dataset's ObjectState and normalized pipeline steps
   form a ``DatasetPipelineRequest``. A snapshot failure is reported for that
   target without discarding the other requests.
3. ZMQRuntime's ``BatchSubmitWaitEngine`` submits the available compile jobs
   before waiting for accepted jobs. Compile-only uses a non-fail-fast policy:
   each success becomes a ``CompiledDataset`` with the compiler's artifact
   inspection, and failures are reported per target. Pending flags are cleared
   on completion or failure.

Definition-mutation guards cover the affected datasets during initialization
or compilation; other datasets remain editable. Admission of new work also
checks active execution. These are separate checks, not a blanket edit lock
for every dataset while a run is active.

Run flow
--------

1. Reserve the execution batch before connecting to the server.
2. Reset that run's progress and snapshot a request for every dataset.
3. Compile every request successfully before entering the execution-submission
   loop. A compilation failure prevents reaching that loop.
4. Submit each execution separately with its exact ``compile_artifact_id``;
   the stored inspection must describe that artifact. An optional runtime
   observation export rides on the same submission. This is not an atomic
   batch start: a later submission can fail after an earlier one was accepted.
5. Follow accepted executions with status pollers. Their terminal callbacks
   update dataset state, optionally add the output dataset, and check whether
   the batch can publish its finished event and summary.

Lifecycle
---------

``Session._start_progress`` subscribes the session's registry-mutation listener.
Registered progress events mark the projection dirty. The progress thread posts
a tick to the declared main-thread dispatcher, which rebuilds and publishes the
projection. Live measurements and artifact notifications also have their own
session events; progress is not limited to dirty marking. The session
owns its execution client for its lifetime; configuration changes, failure
cleanup and ``Session.close`` disconnect it. Server shutdown and cancellation
have their own lifecycle. The SDK main window binds the server browser's
endpoint snapshot to the session; endpoint-status updates refresh the dataset
manager and pipeline editor controls. OpenHCS inherits that composition.

See :doc:`progress_runtime_projection_system` and :doc:`zmq_server_browser_system`.

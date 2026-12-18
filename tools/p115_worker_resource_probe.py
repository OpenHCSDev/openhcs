"""Exercise current worker resource construction with physical process work."""

import openhcs

import multiprocessing
import operator
import os

from arraypipe.array_pipeline.compiled_execution import (
    CompiledRuntimeEnvironmentPlan, CompiledWorkerStartPlan,
)
from arraypipe.config.pipeline_config import MultiprocessingStartMethod
from arraypipe.execution.cancellation import ExecutionCancellationSignal
from arraypipe.orchestrator.bundle_execution import worker_executor_factory_create


def main() -> None:
    method = MultiprocessingStartMethod.SPAWN
    context = multiprocessing.get_context(method.value)
    queue = context.Queue()
    cancellation = ExecutionCancellationSignal()
    try:
        for threaded in (True, False):
            runtime = CompiledRuntimeEnvironmentPlan(
                worker_start=CompiledWorkerStartPlan(
                    requested=method, resolved=method,
                    reason='declared worker-resource qualification',
                    gpu_enabled=False, server_mode=False,
                ),
                use_threading=threaded, configured_num_workers=2,
            )
            resources = worker_executor_factory_create(
                None, queue, cancellation,
                runtime_environment=runtime, actual_max_workers=2,
            )
            try:
                with resources.execution_context():
                    value = resources.executor.submit(operator.add, 17, 25).result(timeout=30)
                    pid = resources.executor.submit(os.getpid).result(timeout=30)
                if value != 42:
                    raise RuntimeError('The resource owner changed submitted work')
                if (pid == os.getpid()) != threaded:
                    raise RuntimeError('The declared execution mode changed process ownership')
                print('WORKER_RESOURCE', type(resources).__name__, value, pid,
                      resources.use_multiprocessing, flush=True)
            finally:
                resources.shutdown_executor()
    finally:
        queue.close()
        queue.join_thread()


if __name__ == '__main__':
    main()

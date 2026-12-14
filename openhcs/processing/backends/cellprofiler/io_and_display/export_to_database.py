"""Executable CellProfiler-compatible database export."""

from __future__ import annotations

from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.callable.callable_declarations import DatasetExecutionScope
from arraypipe.callable.runtime_batch_contracts import RuntimeArtifactPartitionBatchRequest
from arraypipe.callable.runtime_batch_executors import (
    RuntimeBatchExecutionDomain,
    runtime_batch_executor,
    runtime_callable_defaults,
)
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.pipeline.function_contracts import (
    execution_scope,
    runtime_bound_parameters,
)

from openhcs.interop.cellprofiler.analyst_export_channel_specs import CPAImageChannelSpec
from openhcs.interop.cellprofiler.analyst_export_settings import (
    PLATE_METADATA_TAG,
    WELL_METADATA_TAG,
    CellProfilerDatabaseExportSettings,
    CellProfilerObjectTableMode,
)
from openhcs.interop.cellprofiler.analyst_projection import (
    CPAPropertiesRenderer,
    CPASQLiteRenderer,
)

from collections.abc import Callable, Mapping, Sequence
from typing import Any

from openhcs.interop.cellprofiler.analyst_export import CellProfilerAnalystProjectionBuilder
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.workspace_export import (
    CPAWorkspacePanel,
)
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
)
from openhcs.interop.cellprofiler.setting_names import (
    normalized_symbol_name,
    optional_setting_value,
    split_symbol_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.io_and_display.export_to_database_contracts import (
    ExportToDatabaseContractMixin,
    _ClassificationType,
    _parse_classification_type,
)


class ExportToDatabaseModule(ExportToDatabaseContractMixin):
    """Nominal module owner for plate-scoped SQLite/CPA export semantics."""

    module_name = "ExportToDatabase"
    function_name = "export_to_database"

    setting_bindings = (
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.sqlite_file_setting, "sqlite_file"
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.experiment_name_setting, "experiment_name"
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.want_table_prefix_setting,
            "add_table_prefix",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.table_prefix_setting, "table_prefix"
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.save_cpa_properties_setting,
            "wants_properties_file",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.relationship_table_setting,
            "wants_relationship_tables",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.object_table_mode_setting,
            "object_table_mode",
            CellProfilerObjectTableMode.from_literal,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.include_all_images_setting,
            "include_all_images",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.aggregate_image_mean_setting,
            "calculate_per_image_mean",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.aggregate_image_median_setting,
            "calculate_per_image_median",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.aggregate_image_standard_deviation_setting,
            "calculate_per_image_standard_deviation",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.maximum_column_name_length_setting,
            "maximum_column_name_length",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.image_url_prepend_setting,
            "image_url_prepend",
            str,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.write_thumbnails_setting,
            "write_image_thumbnails",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.thumbnail_images_setting,
            "thumbnail_image_names",
            split_symbol_names,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.auto_scale_thumbnails_setting,
            "auto_scale_thumbnail_intensities",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.plate_type_setting,
            "plate_type",
            normalized_symbol_name,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.plate_metadata_setting, "plate_metadata", str
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.well_metadata_setting, "well_metadata", str
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.wants_group_fields_setting,
            "wants_group_fields",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.phenotype_class_table_setting,
            "phenotype_class_table",
            str,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.access_images_via_url_setting,
            "access_images_via_url",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            ExportToDatabaseContractMixin.classification_type_setting,
            "classification_type",
            _parse_classification_type,
        ),
    )
    ignored_settings = (
        "Database name",
        "Output file location",
        "Database host",
        "Username",
        "Password",
    )

    @classmethod
    def writes_thumbnails(cls, module: ModuleBlock) -> bool:
        """Return whether this declaration owns the thumbnail measurement port."""

        value = optional_setting_value(module, cls.write_thumbnails_setting)
        return value is not None and parse_cellprofiler_bool(value)

    @classmethod
    def property_image_channels(
        cls,
        module: ModuleBlock,
    ) -> tuple[CPAImageChannelSpec, ...]:
        """Parse explicitly configured CPA image groups in declaration order."""

        aliases = module.get_setting_values(cls.property_image_setting.canonical)
        display_flags = module.get_setting_values(
            cls.property_use_image_name_setting.canonical
        )
        image_names = module.get_setting_values(
            cls.property_image_name_setting.canonical
        )
        colors = module.get_setting_values(cls.property_channel_color_setting.canonical)
        count_value = optional_setting_value(module, cls.property_image_count_setting)
        declared_count = int(count_value) if count_value is not None else len(aliases)
        for setting_name, values in (
            (cls.property_image_setting.canonical, aliases),
            (cls.property_use_image_name_setting.canonical, display_flags),
            (cls.property_image_name_setting.canonical, image_names),
            (cls.property_channel_color_setting.canonical, colors),
        ):
            if values and len(values) != declared_count:
                raise ValueError(
                    f"ExportToDatabase declares {declared_count} CPA image groups but "
                    f"{setting_name!r} has {len(values)} rows."
                )

        channels: list[CPAImageChannelSpec] = []
        for index in range(declared_count):
            alias = normalized_symbol_name(aliases[index]) if aliases else None
            if alias is None:
                continue
            use_image_name = (
                parse_cellprofiler_bool(display_flags[index]) if display_flags else True
            )
            display_name = (
                image_names[index].strip()
                if use_image_name and image_names and image_names[index].strip()
                else alias
            )
            color = colors[index].strip().casefold() if colors else "none"
            channels.append(
                CPAImageChannelSpec(
                    alias=alias,
                    image_name=display_name,
                    channel_color=color,
                )
            )
        return tuple(channels)

    @staticmethod
    def prepare_bundle(
        artifact_batch: RuntimeArtifactBatch,
        context: ExecutingContext | None,
        parameters: Mapping[str, Any],
        *,
        map_partition_invocations: (
            Callable[[Callable[[object], object], Sequence[object]], tuple[object, ...]]
            | None
        ) = None,
    ) -> dict[str, bytes | str]:
        """Prepare the database through one serial or partitioned export owner."""
        settings = CellProfilerDatabaseExportSettings.from_export_parameters(parameters)
        resolved_channels = (
            CPAImageChannelSpec.defaults_for_artifacts(
                artifact_batch.specs_of_type(ImageArtifactType),
                source_binding_plan=artifact_batch.source_binding_plan,
            )
            if parameters["include_all_images"]
            else tuple(parameters["image_channels"])
        )
        projection = CellProfilerAnalystProjectionBuilder(
            source_binding_plan=artifact_batch.source_binding_plan,
            context=context,
        ).build(
            artifact_batch,
            settings,
            resolved_channels,
            map_partition_invocations=map_partition_invocations,
        )
        dialect = projection.database_dialect(
            CellProfilerDatabaseColumnDialect(settings.table_prefix),
            settings,
        )
        bundle: dict[str, bytes | str] = {
            settings.sqlite_file: CPASQLiteRenderer(
                projection=projection,
                settings=settings,
                dialect=dialect,
            ).render()
        }
        text_files = (
            *(
                (file.file_name, file.text)
                for file in CPAPropertiesRenderer(
                    projection=projection,
                    settings=settings,
                    dialect=dialect,
                    image_channels=resolved_channels,
                ).render()
            ),
            *settings.workspace_files(dialect).items(),
        )
        for file_name, text in text_files:
            if file_name in bundle:
                raise ValueError(
                    f"ExportToDatabase emits duplicate file {file_name!r}."
                )
            bundle[file_name] = text
        projection.for_projection_prepare_bundle(context, bundle)
        return bundle


def _partitioned_database_export(
    request: RuntimeArtifactPartitionBatchRequest,
) -> dict[str, bytes | str]:
    return ExportToDatabaseModule.prepare_bundle(
        request.artifact_batch,
        request.runtime_context,
        {**runtime_callable_defaults(request.func), **request.kwargs},
        map_partition_invocations=request.map_partition_invocations,
    )


@runtime_batch_executor(
    RuntimeBatchExecutionDomain.ARTIFACT_PARTITIONS,
    _partitioned_database_export,
)
@execution_scope(DatasetExecutionScope())
@runtime_bound_parameters(RuntimeArtifactBatch)
def export_to_database(
    *,
    artifact_batch: RuntimeArtifactBatch,
    context: ExecutingContext,
    sqlite_file: str = "DefaultDB.db",
    experiment_name: str = "MyExpt",
    add_table_prefix: bool = False,
    table_prefix: str = "",
    object_table_mode: CellProfilerObjectTableMode = CellProfilerObjectTableMode.PER_OBJECT,
    selected_objects: tuple[str, ...] | None = None,
    wants_properties_file: bool = True,
    wants_workspace_file: bool = False,
    workspace_panels: tuple[CPAWorkspacePanel, ...] = (),
    wants_relationship_tables: bool = False,
    include_all_images: bool = True,
    image_channels: tuple[CPAImageChannelSpec, ...] = (),
    location_object: str | None = None,
    calculate_per_image_mean: bool = False,
    calculate_per_image_median: bool = False,
    calculate_per_image_standard_deviation: bool = False,
    maximum_column_name_length: int = 64,
    image_url_prepend: str = "",
    write_image_thumbnails: bool = False,
    thumbnail_image_names: tuple[str, ...] = (),
    auto_scale_thumbnail_intensities: bool = True,
    plate_type: str | None = None,
    plate_metadata: str = PLATE_METADATA_TAG,
    well_metadata: str = WELL_METADATA_TAG,
    wants_group_fields: bool = False,
    group_fields: tuple[tuple[str, str], ...] = (),
    phenotype_class_table: str = "",
    access_images_via_url: bool = False,
    classification_type: _ClassificationType = "object",
) -> dict[str, bytes | str]:
    """Render exact contract-selected plate artifacts as SQLite and CPA files.

    Args:
        selected_objects: Object measurement subjects to export; use ``None``
            for all subjects or an empty tuple for no object subjects.
        wants_workspace_file: Whether to write a CellProfiler Analyst workspace
            file beside the properties file.
        workspace_panels: CellProfiler Analyst workspace panels (plots and
            their measurement selections) written when
            ``wants_workspace_file`` is enabled.
        image_channels: CellProfiler Analyst image-channel declarations to
            write when ``include_all_images`` is disabled.
        location_object: Object measurement subject whose center coordinates
            populate CellProfiler Analyst location columns; use ``None`` when
            object locations are not needed.
        group_fields: CellProfiler Analyst group rows as name and
            comma-separated per-image-column pairs, used when
            ``wants_group_fields`` is enabled.
    """

    return ExportToDatabaseModule.prepare_bundle(artifact_batch, context, locals())

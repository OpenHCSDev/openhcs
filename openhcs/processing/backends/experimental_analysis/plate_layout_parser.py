from __future__ import annotations

from dataclasses import dataclass

import pandas as pd

from arraypipe.util.process_environment import BOOL_TRUE_STRINGS

from openhcs.processing.backends.experimental_analysis.layout_rows import (
    ExperimentalLayoutRowRole,
)

_PER_WELL_TRUE_STRINGS = BOOL_TRUE_STRINGS | {"enabled"}
_PER_WELL_DATAPOINT_LABELS = (
    "per well datapoints",
    "per well datapoint",
    "individual wells",
    "individual well",
)



@dataclass(frozen=True, slots=True)
class ExcludedWellSet:
    """Replicate-local well exclusion matcher for nested analysis structures."""

    wells: frozenset[str]

    @classmethod
    def from_wells(cls, wells) -> ExcludedWellSet:
        if wells is None:
            return cls(frozenset())
        return cls(frozenset(str(well).upper() for well in wells))

    @classmethod
    def from_positions(cls, excluded_positions, replicate) -> ExcludedWellSet:
        if not excluded_positions or replicate not in excluded_positions:
            return cls(frozenset())
        return cls.from_wells(
            well for well, _plate_group in excluded_positions[replicate]
        )

    @property
    def empty(self) -> bool:
        return not self.wells

    def allows_well_id(self, well_id) -> bool:
        return str(well_id).upper() not in self.wells

    def allows_well_tuple(self, well_tuple) -> bool:
        return self.allows_well_id(well_tuple[0])

    def filter_nested(self, data):
        if self.empty:
            return data
        if not isinstance(data, dict):
            return data

        filtered = {}
        for key, value in data.items():
            if isinstance(value, dict):
                if is_well_key(key):
                    if self.allows_well_id(key):
                        filtered[key] = self.filter_nested(value)
                else:
                    filtered[key] = self.filter_nested(value)
            elif isinstance(value, list):
                filtered[key] = [
                    item
                    for item in value
                    if not is_well_tuple(item) or self.allows_well_tuple(item)
                ]
            else:
                filtered[key] = value
        return filtered


def is_well_key(key) -> bool:
    return (
        isinstance(key, str)
        and len(key) == 3
        and key[0].isalpha()
        and key[1:].isdigit()
    )


def is_well_tuple(item) -> bool:
    return isinstance(item, tuple) and len(item) >= 1


def sanitize_compare(string1, string2):
    string1 = str(string1).lower()
    string2 = str(string2).lower()
    string1 = string1.replace("_", "")
    string1 = string1.replace(" ", "")
    string2 = string2.replace("_", "")
    string2 = string2.replace(" ", "")
    if len(string1) > 0 and not string1[-1] == "s":
        string1 += "s"
    if len(string2) > 0 and not string2[-1] == "s":
        string2 += "s"
    return string1 == string2


@dataclass(slots=True)
class PlateLayoutRoleState:
    wells: object = None
    wells_aligned: object = None
    groups: object = None
    positions_replicates: object = None
    positions: object = None

    @property
    def has_wells(self) -> bool:
        """Whether this role currently has accumulated well rows."""
        return self.wells is not None

    @property
    def has_aligned_exclusion_columns(self) -> bool:
        """Whether wells, groups, and replicates are all populated for exclusion."""
        return (
            self.wells_aligned is not None
            and self.groups is not None
            and self.positions_replicates is not None
        )

    def append_wells(self, values) -> None:
        if self.wells is None:
            self.wells = []
        self.wells += values

    def append_groups(self, values) -> None:
        if self.groups is None:
            self.groups = []
        self.groups += values

    def align_current_wells(self, values) -> None:
        if self.positions_replicates is None:
            self.positions_replicates = []
        if self.wells_aligned is None:
            self.wells_aligned = []
        self.positions_replicates += values
        self.wells_aligned += self.wells
        self.wells = None

    def finalize_control_positions(self, replicate_count: int) -> None:
        if self.wells is not None and self.wells_aligned is None:
            self.wells_aligned = self.wells
        self.wells = None
        if self.wells_aligned is None:
            self.positions = None
            return
        self.positions = {f"N{i + 1}": [] for i in range(replicate_count)}
        if self.positions_replicates is not None:
            for index in range(len(self.wells_aligned)):
                replicate = f"N{self.positions_replicates[index]}"
                self.positions[replicate].append(
                    (self.wells_aligned[index], self.groups[index])
                )
            return
        for replicate in self.positions:
            for index in range(len(self.wells_aligned)):
                self.positions[replicate].append(
                    (self.wells_aligned[index], self.groups[index])
                )

    def finalize_excluded_positions(self, replicate_count: int) -> None:
        if not self.has_aligned_exclusion_columns:
            self.positions = None
            return
        self.positions = {f"N{i + 1}": [] for i in range(replicate_count)}
        filtered_wells = [
            well for well in self.wells_aligned if well != "Exclude Wells"
        ]
        filtered_groups = [group for group in self.groups if group != "Plate Group"]
        filtered_replicates = [
            replicate
            for replicate in self.positions_replicates
            if replicate != "Group N" and isinstance(replicate, (int, float))
        ]
        for well, group, replicate in zip(
            filtered_wells, filtered_groups, filtered_replicates
        ):
            replicate_key = f"N{int(replicate)}"
            if replicate_key in self.positions:
                self.positions[replicate_key].append((well, group))
        self.wells = None

    def read_role_row(
        self,
        row: PlateLayoutRow,
        *,
        well_labels: tuple[str, ...],
        content_match: bool,
        well_name_match_only: bool = False,
    ) -> bool:
        """Consume a plate-group, well, or replicate-alignment row for this role."""
        is_plate_group = (
            row.marker_is("plate group") if content_match else row.name_is("plate group")
        )
        if is_plate_group and self.has_wells:
            self.append_groups(row.values)
            return True
        is_well_row = (
            any(row.name_is(label) for label in well_labels)
            if well_name_match_only
            else row.marker_is(*well_labels)
        )
        if is_well_row and row.has_values:
            self.append_wells(row.values)
            return True
        is_group_row = (
            row.marker_is("group n") if content_match else row.name_is("group n")
        )
        if is_group_row and self.has_wells:
            self.align_current_wells(row.values)
            return True
        return False


@dataclass(frozen=True, slots=True)
class PlateLayoutRow:
    row: object
    row_content: str
    row_name: str

    @classmethod
    def from_pandas_row(cls, row) -> PlateLayoutRow:
        return cls(
            row=row,
            row_content=str(row.iloc[0]) if pd.notna(row.iloc[0]) else "",
            row_name=str(row.name) if pd.notna(row.name) else "",
        )

    @property
    def values(self):
        return self.row.dropna().tolist()

    @property
    def has_values(self) -> bool:
        return bool(self.values)

    def name_is(self, label: str) -> bool:
        return sanitize_compare(self.row_name, label)

    def content_is(self, label: str) -> bool:
        return sanitize_compare(self.row_content, label)

    def marker_is(self, *labels: str) -> bool:
        return any(self.content_is(label) or self.name_is(label) for label in labels)

    def parameter_value(self):
        if any(self.name_is(label) for label in ("scope", "microscope")):
            return self.row.iloc[0]
        return self.row.iloc[1]


def parse_plate_layout(df):
    """Parse an experimental plate-layout worksheet into scope, layout, and role maps."""
    layout: dict = {}
    condition = None
    doses = None
    wells = None
    replicate_count: int | None = None
    specific_n: int | None = None
    scope = None
    per_well_datapoints = False
    conditions: list = []
    control = PlateLayoutRoleState()
    excluded = PlateLayoutRoleState()

    for _index, pandas_row in df.iterrows():
        row = PlateLayoutRow.from_pandas_row(pandas_row)
        name_role = ExperimentalLayoutRowRole(row.row_name)
        if ExperimentalLayoutRowRole(row.row_content).is_replicate_count or name_role.is_replicate_count:
            replicate_count = int(
                row.row.iloc[0] if name_role.is_replicate_count else row.row.iloc[1]
            )
            for replicate_index in range(replicate_count):
                layout[f"N{replicate_index + 1}"] = {}
            continue
        if row.marker_is("scope", "microscope"):
            scope = row.parameter_value()
        if row.marker_is(*_PER_WELL_DATAPOINT_LABELS):
            value = (
                row.row.iloc[0]
                if any(row.name_is(label) for label in _PER_WELL_DATAPOINT_LABELS)
                else row.row.iloc[1]
            )
            per_well_datapoints = str(value).lower().strip() in _PER_WELL_TRUE_STRINGS
        if control.read_role_row(
            row,
            well_labels=("control", "control well"),
            content_match=False,
            well_name_match_only=True,
        ) or excluded.read_role_row(
            row,
            well_labels=("exclude wells", "excluded wells", "exclude"),
            content_match=True,
        ):
            continue
        if row.marker_is("condition"):
            control.finalize_control_positions(replicate_count)
            excluded.finalize_excluded_positions(replicate_count)
            condition = row.row.iloc[0]
            for replicate_index in range(replicate_count):
                layout[f"N{replicate_index + 1}"].setdefault(condition, {})
            conditions.append(condition)
        if row.name_is("dose"):
            doses = row.values
        if name_role.is_well_all_replicates:
            wells = row.values
            specific_n = None
        specific_replicate = name_role.specific_replicate
        if specific_replicate is not None:
            if replicate_count is None or not 1 <= specific_replicate <= replicate_count:
                raise ValueError(
                    f"well row {row.row_name!r} selects replicate "
                    f"{specific_replicate} outside 1..{replicate_count}"
                )
            specific_n = specific_replicate
            wells = row.values
        if row.name_is("plate group"):
            plate_groups = row.values
            if specific_n is not None:
                replicates: tuple[int, ...] | range = (specific_n,)
            elif replicate_count is not None:
                replicates = range(1, replicate_count + 1)
            else:
                raise ValueError("plate layout assignments require replicate count N")
            assignment_columns = (doses, wells, plate_groups)
            if any(values is None for values in assignment_columns):
                raise ValueError(
                    "plate layout assignments require dose, well, and plate group rows"
                )
            cardinalities = tuple(len(values) for values in assignment_columns)
            if len(set(cardinalities)) != 1:
                raise ValueError(
                    "plate layout dose, well, and plate group rows require equal "
                    f"column counts; received {cardinalities}"
                )
            for replicate in replicates:
                condition_values = layout[f"N{replicate}"][condition]
                for dose, well, plate_group in zip(*assignment_columns, strict=True):
                    condition_values.setdefault(dose, []).append((well, plate_group))

    return (
        scope,
        layout,
        conditions,
        control.positions,
        excluded.positions,
        per_well_datapoints,
    )


def apply_excluded_positions_to_experiment_locations(
    experiment_dict_locations,
    excluded_positions,
) -> None:
    """Remove replicate-scoped excluded wells from experiment locations in-place."""
    if not excluded_positions:
        return

    for condition_locations in experiment_dict_locations.values():
        for replicate, dose_locations in condition_locations.items():
            excluded = ExcludedWellSet.from_positions(
                excluded_positions,
                replicate,
            )
            if excluded.empty:
                continue
            for dose, locations in dose_locations.items():
                dose_locations[dose] = [
                    location
                    for location in locations
                    if excluded.allows_well_tuple(location)
                ]


def apply_excluded_positions_to_control_positions(
    ctrl_positions,
    excluded_positions,
) -> None:
    """Remove replicate-scoped excluded wells from control positions in-place."""
    if not ctrl_positions or not excluded_positions:
        return

    for replicate, ctrl_wells in ctrl_positions.items():
        excluded = ExcludedWellSet.from_positions(excluded_positions, replicate)
        if not excluded.empty:
            ctrl_positions[replicate] = [
                well_tuple
                for well_tuple in ctrl_wells
                if excluded.allows_well_tuple(well_tuple)
            ]

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

import pandas as pd

from openhcs.processing.backends.experimental_analysis.layout_rows import ExperimentalLayoutRowRole
from openhcs.utils.environment import BOOL_TRUE_STRINGS

_PER_WELL_TRUE_STRINGS = BOOL_TRUE_STRINGS | {"enabled"}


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


def is_N_row(row_name):
    return ExperimentalLayoutRowRole(row_name).is_replicate_count


def is_well_all_replicates_row(row_name):
    return ExperimentalLayoutRowRole(row_name).is_well_all_replicates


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

    def for_control_finalize_control_positions(self) -> None:
        """Handle control presence for PlateLayoutRoleReader.finalize_control_positions."""
        if self.wells is not None and self.wells_aligned is None:
            self.wells_aligned = self.wells

    def populate_control_positions(self, owner: PlateLayoutRoleReader) -> None:
        """Handle control presence for PlateLayoutRoleReader.finalize_control_positions."""
        if self.wells_aligned is None:
            self.positions = None
            return
        self.positions = {'N' + str(i + 1): [] for i in range(owner.state.N)}
        if self.positions_replicates is not None:
            for index in range(len(self.wells_aligned)):
                replicate = 'N' + str(self.positions_replicates[index])
                self.positions[replicate].append((self.wells_aligned[index], self.groups[index]))
            return
        for replicate in self.positions.keys():
            for index in range(len(self.wells_aligned)):
                self.positions[replicate].append((self.wells_aligned[index], self.groups[index]))


@dataclass(slots=True)
class PlateLayoutState:
    layout: dict
    condition: object = None
    doses: object = None
    wells: object = None
    plate_groups: object = None
    N: Optional[int] = None
    specific_N: Optional[int] = None
    scope: object = None
    per_well_datapoints: bool = False
    conditions: list = None
    control: PlateLayoutRoleState = None
    excluded: PlateLayoutRoleState = None

    def __post_init__(self):
        if self.conditions is None:
            self.conditions = []
        if self.control is None:
            self.control = PlateLayoutRoleState()
        if self.excluded is None:
            self.excluded = PlateLayoutRoleState()

    def result(self):
        return (
            self.scope,
            self.layout,
            self.conditions,
            self.control.positions,
            self.excluded.positions,
            self.per_well_datapoints,
        )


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


class PlateLayoutParameterReader:
    def __init__(self, state: PlateLayoutState):
        self.state = state

    def read_replicate_count(self, row: PlateLayoutRow) -> bool:
        if not (is_N_row(row.row_content) or is_N_row(row.row_name)):
            return False
        self.state.N = int(
            row.row.iloc[0] if is_N_row(row.row_name) else row.row.iloc[1]
        )
        for replicate_index in range(self.state.N):
            self.state.layout["N" + str(replicate_index + 1)] = {}
        return True

    def read_scope(self, row: PlateLayoutRow) -> None:
        if row.marker_is("scope", "microscope"):
            self.state.scope = row.parameter_value()

    def read_per_well_datapoints(self, row: PlateLayoutRow) -> None:
        labels = (
            "per well datapoints",
            "per well datapoint",
            "individual wells",
            "individual well",
        )
        if not row.marker_is(*labels):
            return
        value = (
            row.row.iloc[0]
            if any(row.name_is(label) for label in labels)
            else row.row.iloc[1]
        )
        self.state.per_well_datapoints = (
            str(value).lower().strip() in _PER_WELL_TRUE_STRINGS
        )

    def read_doses(self, row: PlateLayoutRow) -> None:
        if row.name_is("dose"):
            self.state.doses = row.values

    def read_wells(self, row: PlateLayoutRow) -> None:
        if is_well_all_replicates_row(row.row_name):
            self.state.wells = row.values
            self.state.specific_N = None
        row_role = ExperimentalLayoutRowRole(row.row_name)
        specific_replicate = row_role.specific_replicate
        if specific_replicate is not None:
            if self.state.N is None or not 1 <= specific_replicate <= self.state.N:
                raise ValueError(
                    f"well row {row.row_name!r} selects replicate "
                    f"{specific_replicate} outside 1..{self.state.N}"
                )
            self.state.specific_N = specific_replicate
            self.state.wells = row.values


class PlateLayoutRoleReader:
    def __init__(self, state: PlateLayoutState):
        self.state = state

    def read_plate_group(
        self,
        row: PlateLayoutRow,
        role: PlateLayoutRoleState,
        content_match: bool = True,
    ) -> bool:
        is_plate_group = (
            row.marker_is("plate group")
            if content_match
            else row.name_is("plate group")
        )
        if not (is_plate_group and role.has_wells):
            return False
        role.append_groups(row.values)
        return True

    def read_wells(
        self,
        row: PlateLayoutRow,
        role: PlateLayoutRoleState,
        labels: tuple[str, ...],
        name_match_only: bool = False,
    ) -> bool:
        is_well_row = (
            any(row.name_is(label) for label in labels)
            if name_match_only
            else row.marker_is(*labels)
        )
        if not (is_well_row and row.has_values):
            return False
        role.append_wells(row.values)
        return True

    def read_replicates(
        self,
        row: PlateLayoutRow,
        role: PlateLayoutRoleState,
        content_match: bool = True,
    ) -> bool:
        is_group_row = (
            row.marker_is("group n") if content_match else row.name_is("group n")
        )
        if not (is_group_row and role.has_wells):
            return False
        role.align_current_wells(row.values)
        return True

    def finalize_control_positions(self) -> None:
        control = self.state.control
        control.for_control_finalize_control_positions()
        control.wells = None
        control.populate_control_positions(self)

    def finalize_excluded_positions(self) -> None:
        excluded = self.state.excluded
        if not excluded.has_aligned_exclusion_columns:
            excluded.positions = None
            return

        excluded.positions = {"N" + str(i + 1): [] for i in range(self.state.N)}
        filtered_wells = [
            well for well in excluded.wells_aligned if well != "Exclude Wells"
        ]
        filtered_groups = [group for group in excluded.groups if group != "Plate Group"]
        filtered_replicates = [
            replicate
            for replicate in excluded.positions_replicates
            if replicate != "Group N" and isinstance(replicate, (int, float))
        ]

        for index in range(
            min(len(filtered_wells), len(filtered_groups), len(filtered_replicates))
        ):
            replicate_key = "N" + str(int(filtered_replicates[index]))
            if replicate_key in excluded.positions:
                excluded.positions[replicate_key].append(
                    (filtered_wells[index], filtered_groups[index])
                )
        excluded.wells = None


class PlateLayoutConditionReader:
    def __init__(self, state: PlateLayoutState, roles: PlateLayoutRoleReader):
        self.state = state
        self.roles = roles

    def read_condition(self, row: PlateLayoutRow) -> None:
        if not row.marker_is("condition"):
            return
        self.roles.finalize_control_positions()
        self.roles.finalize_excluded_positions()
        condition = row.row.iloc[0]
        for replicate_index in range(self.state.N):
            replicate_key = "N" + str(replicate_index + 1)
            if condition not in self.state.layout[replicate_key]:
                self.state.layout[replicate_key][condition] = {}
        self.state.condition = condition
        self.state.conditions.append(condition)


class PlateLayoutAssignmentReader:
    def __init__(self, state: PlateLayoutState):
        self.state = state

    def read_plate_group_assignments(self, row: PlateLayoutRow) -> None:
        if not row.name_is("plate group"):
            return
        self.state.plate_groups = row.values
        if self.state.specific_N is None:
            self.assign_plate_groups_to_all_replicates()
            return
        self.assign_plate_groups_to_specific_replicate(self.state.specific_N)

    def assign_plate_groups_to_all_replicates(self) -> None:
        for replicate_index in range(self.state.N):
            self.assign_plate_groups_to_specific_replicate(replicate_index + 1)

    def assign_plate_groups_to_specific_replicate(self, specific_N: int) -> None:
        replicate_key = "N" + str(specific_N)
        assignment_columns = (
            self.state.doses,
            self.state.wells,
            self.state.plate_groups,
        )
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
        condition_values = self.state.layout[replicate_key][self.state.condition]
        for dose, well, plate_group in zip(*assignment_columns, strict=True):
            if dose not in condition_values:
                condition_values[dose] = []
            condition_values[dose].append((well, plate_group))


class PlateLayoutBuilder:
    def __init__(self):
        self.state = PlateLayoutState(layout={})
        self.parameters = PlateLayoutParameterReader(self.state)
        self.roles = PlateLayoutRoleReader(self.state)
        self.conditions = PlateLayoutConditionReader(self.state, self.roles)
        self.assignments = PlateLayoutAssignmentReader(self.state)

    def parse(self, df):
        for _index, row in df.iterrows():
            self.process_row(PlateLayoutRow.from_pandas_row(row))
        return self.state.result()

    def process_row(self, row: PlateLayoutRow) -> None:
        if self.parameters.read_replicate_count(row):
            return
        self.parameters.read_scope(row)
        self.parameters.read_per_well_datapoints(row)
        if self.roles.read_plate_group(row, self.state.control, content_match=False):
            return
        if self.roles.read_wells(
            row, self.state.control, ("control", "control well"), name_match_only=True
        ):
            return
        if self.roles.read_wells(
            row, self.state.excluded, ("exclude wells", "excluded wells", "exclude")
        ):
            return
        if self.roles.read_plate_group(row, self.state.excluded):
            return
        if self.roles.read_replicates(row, self.state.excluded):
            return
        if self.roles.read_replicates(row, self.state.control, content_match=False):
            return
        self.conditions.read_condition(row)
        self.parameters.read_doses(row)
        self.parameters.read_wells(row)
        self.assignments.read_plate_group_assignments(row)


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

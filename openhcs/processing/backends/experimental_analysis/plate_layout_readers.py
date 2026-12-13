from __future__ import annotations

from dataclasses import dataclass

from arraypipe.util.process_environment import BOOL_TRUE_STRINGS

from openhcs.processing.backends.experimental_analysis.layout_rows import ExperimentalLayoutRowRole
from openhcs.processing.backends.experimental_analysis.plate_layout_parser import (
    PlateLayoutRoleReader,
    PlateLayoutRoleRowReader,
    PlateLayoutRow,
    PlateLayoutState,
)

_PER_WELL_TRUE_STRINGS = BOOL_TRUE_STRINGS | {"enabled"}


def is_N_row(row_name):
    return ExperimentalLayoutRowRole(row_name).is_replicate_count


def is_well_all_replicates_row(row_name):
    return ExperimentalLayoutRowRole(row_name).is_well_all_replicates


@dataclass(frozen=True, slots=True)
class PlateLayoutParameterReader:
    state: PlateLayoutState
    row: PlateLayoutRow

    def read_replicate_count(self) -> bool:
        if not (is_N_row(self.row.row_content) or is_N_row(self.row.row_name)):
            return False
        self.state.N = int(
            self.row.row.iloc[0]
            if is_N_row(self.row.row_name)
            else self.row.row.iloc[1]
        )
        for replicate_index in range(self.state.N):
            self.state.layout["N" + str(replicate_index + 1)] = {}
        return True

    def read_scope(self) -> None:
        if self.row.marker_is("scope", "microscope"):
            self.state.scope = self.row.parameter_value()

    def read_per_well_datapoints(self) -> None:
        labels = (
            "per well datapoints",
            "per well datapoint",
            "individual wells",
            "individual well",
        )
        if not self.row.marker_is(*labels):
            return
        value = (
            self.row.row.iloc[0]
            if any(self.row.name_is(label) for label in labels)
            else self.row.row.iloc[1]
        )
        self.state.per_well_datapoints = (
            str(value).lower().strip() in _PER_WELL_TRUE_STRINGS
        )

    def read_doses(self) -> None:
        if self.row.name_is("dose"):
            self.state.doses = self.row.values

    def read_wells(self) -> None:
        if is_well_all_replicates_row(self.row.row_name):
            self.state.wells = self.row.values
            self.state.specific_N = None
        row_role = ExperimentalLayoutRowRole(self.row.row_name)
        specific_replicate = row_role.specific_replicate
        if specific_replicate is not None:
            if self.state.N is None or not 1 <= specific_replicate <= self.state.N:
                raise ValueError(
                    f"well row {self.row.row_name!r} selects replicate "
                    f"{specific_replicate} outside 1..{self.state.N}"
                )
            self.state.specific_N = specific_replicate
            self.state.wells = self.row.values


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
        self.roles = PlateLayoutRoleReader(self.state)
        self.conditions = PlateLayoutConditionReader(self.state, self.roles)
        self.assignments = PlateLayoutAssignmentReader(self.state)

    def parse(self, df):
        for _index, row in df.iterrows():
            self.process_row(PlateLayoutRow.from_pandas_row(row))
        return self.state.result()

    def process_row(self, row: PlateLayoutRow) -> None:
        parameters = PlateLayoutParameterReader(self.state, row)
        if parameters.read_replicate_count():
            return
        parameters.read_scope()
        parameters.read_per_well_datapoints()
        control_row = PlateLayoutRoleRowReader(row, self.state.control)
        excluded_row = PlateLayoutRoleRowReader(row, self.state.excluded)
        if control_row.read_plate_group(content_match=False):
            return
        if control_row.read_wells(
            ("control", "control well"), name_match_only=True
        ):
            return
        if excluded_row.read_wells(
            ("exclude wells", "excluded wells", "exclude")
        ):
            return
        if excluded_row.read_plate_group():
            return
        if excluded_row.read_replicates():
            return
        if control_row.read_replicates(content_match=False):
            return
        self.conditions.read_condition(row)
        parameters.read_doses()
        parameters.read_wells()
        self.assignments.read_plate_group_assignments(row)

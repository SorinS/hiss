-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.PlaceAssignments`: what
-- `goose run` prints for tests/fixtures/place_assignments.goose, and, where
-- two checks fail, the abort Goose reports.
import HissTests.Gen.PlaceAssignments

namespace HissTests.PlaceAssignmentsProps

open HissTests.Gen.PlaceAssignments

-- Fields of fields, through locals and mutable references (goose run:
-- `nested 10329 78 20340`).
#guard nested_set == 10329 && nested_ref_caller == 78 && deep_caller == .ok 20340

-- Compound element assignments (goose run: `compound 2693 24919 368 2 5312`):
-- operators, shifts, division, release wrapping, a field's element.
#guard idx_compound 1 5 == .ok 2693 && idx_bits_caller == .ok 24919 && idx_div 1 3 == .ok 368
#guard idx_wrap == .ok 2 && count_lits_caller == .ok 5312

-- Fields of elements (goose run: `elements 1121 2232`).
#guard link_caller == .ok 1121 && doc_link_caller == .ok 2232

-- Goose's order (goose run: `order 7 1232 5 2 49 57`): the old value read
-- before a right-hand side that writes the element, an index held before
-- a call that writes it, what the right-hand side wrote elsewhere in the
-- element kept.
#guard old_first == .ok 7 && index_held == .ok 1232 && abort_order 1 2 == .ok 5
#guard elem_abort_order 1 3 == .ok 2 && elem_rhs_writes_other == .ok 49 && elem_compound_rhs_writes == .ok 57

-- An earlier index read before a later one writes it, a `for &x` binder's
-- fields, a field's element whose right-hand side writes the variable
-- (goose run: `more 304 11124 79 5 5`).
#guard later_index == .ok 304 && for_ref_caller == .ok 11124 && field_rhs_writes == .ok 79
#guard two_index_set 0 1 == .ok 5 && two_index_add 0 1 == .ok 5

-- The index out of bounds and the right-hand side aborting: Goose reports
-- the index ("index 7 out of bounds"); in bounds, the right-hand side's
-- abort ("division by zero").
#guard abort_order 7 0 == .error .outOfBounds && abort_order 1 0 == .error .divByZero
#guard elem_abort_order 7 0 == .error .outOfBounds && elem_abort_order 1 0 == .error .divByZero
#guard idx_div 5 0 == .error .outOfBounds && idx_div 1 0 == .error .divByZero
#guard idx_compound 3 1 == .error .outOfBounds

-- An earlier index out of bounds before a later one that divides by zero:
-- Goose reports the index ("index 9 out of bounds").
#guard two_index_set 9 0 == .error .outOfBounds && two_index_add 9 0 == .error .outOfBounds
#guard two_index_set 0 0 == .error .divByZero && two_index_add 0 0 == .error .divByZero

end HissTests.PlaceAssignmentsProps

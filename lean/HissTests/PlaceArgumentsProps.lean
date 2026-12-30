-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.PlaceArguments`: what
-- `goose run` prints for tests/fixtures/place_arguments.goose, and, where
-- two checks fail, the abort Goose reports.
import HissTests.Gen.PlaceArguments

namespace HissTests.PlaceArgumentsProps

open HissTests.Gen.PlaceArguments

-- Fields given to mutable parameters, a mutable reference's places, an
-- index resolved before a later argument writes it, a call in an
-- expression (goose run: `fields 14753223 303245 1301 110002`).
#guard fields == 14753223 && via_ref_caller == .ok 303245 && index_held == .ok 1301 && in_expr == 110002

-- Elements, sub-slices, an element's field and array (goose run:
-- `elements 31315 123000780956 9 230 105606`).
#guard elements 1 == .ok 31315 && slices 2 == .ok 123000780956 && deep_paths 1 == .ok 105606
#guard abort_order 1 2 == .ok 9 && slice_abort_order 1 3 == .ok 230

-- A `for &x` binder's field, a field in a `while` condition, an element in
-- a `return`, open bounds through an element (goose run: `more 203400645`).
#guard more_shapes 1 == .ok 203400645

-- Out of bounds where the argument is evaluated: Goose reports the index
-- ("index 2 out of bounds") or the slice ("slice bounds out of range").
#guard elements 2 == .error .outOfBounds && slices 6 == .error .outOfBounds

-- The index or the bounds out of range and a later argument dividing by
-- zero: Goose reports the place ("index 7 out of bounds", "slice bounds out
-- of range"); in range, the division ("division by zero").
#guard abort_order 7 0 == .error .outOfBounds && abort_order 1 0 == .error .divByZero
#guard slice_abort_order 3 0 == .error .outOfBounds && slice_abort_order 1 0 == .error .divByZero

end HissTests.PlaceArgumentsProps

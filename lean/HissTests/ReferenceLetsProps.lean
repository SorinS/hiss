-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.ReferenceLets`.
import HissTests.Gen.ReferenceLets

namespace HissTests.ReferenceLetsProps

open HissTests.Gen.ReferenceLets

-- `&x` read as a value is `x`, also chosen by an `if`, whose value is a copy
-- (goose run: `addr 4 6 1 5 1 2`, `lowered 5 8`).
#guard addr_read == 4 && addr_arg == 6 && addr_field == 1 && addr_elem 1 == .ok 5
#guard addr_choice true == 1 && addr_choice false == 2
#guard addr_lowered true 1 == .ok 5 && addr_lowered false 1 == .ok 8

-- A reference-typed binding read while nothing writes what it names
-- (goose run: `annotated 6 3 4 6 8 7`).
#guard annotated_read == 6 && annotated_struct == 3 && written_before == 4
#guard per_iteration == 6 && after_scope true == 8 && after_scope false == 7

-- A `let` global nothing writes is a constant (goose run: `globals true false`).
#guard under_limit 2 == true && under_limit 3 == false

end HissTests.ReferenceLetsProps

-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.BlockArguments`: what
-- `goose run` prints for tests/fixtures/block_arguments.goose.
import HissTests.Gen.BlockArguments

namespace HissTests.BlockArgumentsProps

open HissTests.Gen.BlockArguments

-- A captured `var` threaded back through each call; a block's value; a
-- named function; a block's parameter hiding the caller's `c`; `it`
-- (goose run: `summed 15 11 24 115 150`).
#guard total #[1, 2, 3, 4, 5] == 15 && twice 5 == 11 && named 4 == 24
#guard shadow #[1, 2, 3, 4, 5] == 115 && implicit #[1, 2, 3, 4, 5] == 150

-- A block in a `while` condition after `&&`, and under `!` (goose run:
-- `found 3 true -1 false`).
#guard find_big #[1, 2, 3, 4, 5] 3 == .ok 3 && find_big #[1, 2, 3, 4, 5] 9 == .ok (-1)
#guard positives #[1, 2, 3, 4, 5] == true && positives #[3, -1] == false

-- The function's own buffer, which the block's untyped parameter takes by
-- reference; two call sites, two instances; a block inside a block; a
-- defaulted parameter after the captured ones (goose run: `built 6 15055 225 12`).
#guard made 3 == 6 && two_sites #[1, 2, 3, 4, 5] == 15055
#guard nested #[1, 2, 3, 4, 5] == 225 && over #[1, 2, 3, 4, 5] == 12

-- A `let` and a parameter read; written parameter types; a value one call
-- takes and another drops; a struct's fields written (goose run:
-- `captured 50 14 603 152`).
#guard scaled #[1, 2, 3, 4, 5] 1 == 50 && typed #[1, 2, 3, 4, 5] == .ok 14
#guard walked 3 == 603 && counted #[1, 2, 3, 4, 5] == .ok 152

-- After `&&`, the block runs only where the gate holds; a named function and
-- a block in one call (goose run: `gated 503 0 13 4`).
#guard gated #[1, 2, 3, 4, 5] true == 503 && gated #[1, 2, 3, 4, 5] false == 0
#guard both 6 == 13 && find_big #[3, -1] 0 == .ok 0

end HissTests.BlockArgumentsProps

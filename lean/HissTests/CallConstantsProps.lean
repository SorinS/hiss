-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.CallConstants`: what
-- `goose run` prints for tests/fixtures/call_constants.goose, whose
-- constants initialized by calls are defs of those calls.
import HissTests.Gen.CallConstants

namespace HissTests.CallConstantsProps

open HissTests.Gen.CallConstants

-- goose run: `origin 10 2`.
#guard ORIGIN == { x := 10, y := 2 }

-- goose run: `powers 1024 2048 1025`.
#guard P10 == 1024 && P11 == 2048 && ABOVE == 1025

-- goose run: `wide -7 evens 2`.
#guard WIDE == -7 && EVENS == #[0, 2, 4, 6]

-- goose run: `total 3084 ratio 26`; RATIO is left out, ratio translated.
#guard total == .ok 3084 && ratio 4 == .ok 25

end HissTests.CallConstantsProps

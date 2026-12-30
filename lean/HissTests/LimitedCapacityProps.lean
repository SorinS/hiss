-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.LimitedCapacity`: what
-- `goose run` prints for tests/fixtures/limited_capacity.goose, where `.cap`
-- of a `T[..k]` is k, and `.error .outOfBounds` where Goose aborts.
import HissTests.Gen.LimitedCapacity

namespace HissTests.LimitedCapacityProps

open HissTests.Gen.LimitedCapacity

def ab : Array UInt8 := #[97, 98]
def abcd : Array UInt8 := #[97, 98, 99, 100]
def me : Array UInt8 := #[109, 101]
def long : Array UInt8 := Array.replicate 300 97

-- goose run: `room 5 put true 2 false 0`.
#guard room #[1, 2, 3] == 5
#guard put #[] ab == .ok (true, ab)
#guard put ab abcd == .ok (false, #[])

-- goose run: `config true 2 false 0`.
#guard (match config me with | .ok (c, ok) => ok && c.user == me | .error _ => false)
#guard (match config long with | .ok (c, ok) => !ok && c.user.size == 0 | .error _ => false)

-- goose run: `caps 1604 53`.
#guard caps == 1604 && local_cap == .ok 53

-- goose run: `generic 3 -1`.
#guard put_generic #[97, 98, 99] == .ok 3 && put_generic #[97, 98, 99, 100, 101] == .ok (-1)

-- goose run: `over true false`: u64.max against the capacity, unsigned.
#guard over 18446744073709551615 #[1, 2, 3] == true && over 3 #[1, 2, 3] == false

end HissTests.LimitedCapacityProps

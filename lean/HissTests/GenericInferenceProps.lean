-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.GenericInference`: what
-- `goose run` prints for tests/fixtures/generic_inference.goose, and
-- `.error .outOfBounds` where Goose aborts ("limited array capacity exceeded").
import HissTests.Gen.GenericInference

namespace HissTests.GenericInferenceProps

open HissTests.Gen.GenericInference

-- A typed argument binds T, a literal adapts: the u8 instance wraps, the i64
-- one does not (goose run: `added 44 44 300`).
#guard add_u8 100 == 44 && add_u8_rev 100 == 44 && add_i64 100 == 300

-- An exact concrete overload before the generic one, the generic one exact
-- before a concrete one that widens (goose run: `tagged 4 0 1 2`).
#guard tag_four == 4 && tag_six == 0 && widest_u16 1 == 1 && widest_u32 1 == 2

-- A reference meets `g(k: Key)` exactly, as what it refers to, before g<K>;
-- g<T> at f32 exactly before `half(a: f64)`, which converts; u64[4] storage
-- the concrete fx, u64[6] the generic one (goose run: `picked 2 1 4 1 4`).
#guard (g_ref { k := 1 }).1 == 2 && half_f32 0.5 == 1
#guard fx_four == 4 && fx_six == 1 && (fx_through #[0, 0, 0, 0] #[1, 1, 1, 1]).1 == 4

-- A whole array to `T[:]` binds T to its element (goose run: `summed 3705032705 9`).
#guard sum_u32 == 3705032705 && sum_bytes #[4, 5] == 9

-- K the struct, by `const K&` (goose run: `keyed 14 6`).
#guard keyed 7 == 14 && keyed_ref { k := 3 } == 6

-- T the reference: the instance writes through it (goose run: `bumped 8`).
#guard bumped 7 == 8

-- A limited array stays limited: the fifth push aborts (goose run: `grown 3`).
#guard grown 3 == .ok 3 && grown 5 == .error .outOfBounds

-- `u8[4]` and `u8[..4]`, two instances (goose run: `lengths 4 2`).
#guard len_fixed == 4 && len_bounded == 2

-- An untyped parameter takes its argument's type (goose run: `doubled 144 400`).
#guard doubled_u8 200 == 144 && doubled_i64 200 == 400

-- An instance's own call, inferred in turn (goose run: `nested 44`).
#guard nested 100 == 44

-- The instances are the functions written at those types.
example (a b : UInt8) : add__u8 a b = a + b := rfl
example (x : UInt8) : add_u8 x = 200 + x := rfl
example (x : UInt8) : nested x = x + 200 := rfl

end HissTests.GenericInferenceProps

-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.StdWrites`, against what `goose run` prints:
-- calls into goose's standard library that write a growable byte array, which hiss writes as
-- Hiss models, and std's own extern fns, declared opaque.
import HissTests.Gen.StdWrites

namespace HissTests.StdWritesProps

open HissTests.Gen.StdWrites

private def bytes (s : String) : Array UInt8 := s.toUTF8.data

-- format_int and format_uint (goose run: `ints 42|-42|-0042|-  42|ff|-1010|-8000000000000000|zz`,
-- `uints 0|00ff|18446744073709551615|3w5e11264sgsf|     7`, `hex 00ff10`): the sign in front of
-- any padding, the magnitude of i64.min, every base to 36, a narrower type widened.
#guard ints 42 5 48 == .ok (bytes "42|-42|-0042|-  42|ff|-1010|-8000000000000000|zz")
#guard uints 7 == .ok (bytes "0|00ff|18446744073709551615|3w5e11264sgsf|     7")
#guard hex #[0, 255, 16] == .ok (bytes "00ff10")
-- A base outside 2..36 aborts (goose: `format_int: base out of range`).
#guard bad_base #[] 1 == .error .abort && bad_base #[] 37 == .error .abort
#guard bad_base (bytes "x") 36 == .ok (bytes "x7")

-- base64's encode and decode (goose run: `encode aGVsbG8= aGk= YWJj x:aA==`, `decode true hello|
-- true hi|true i|false q|false q|true q|false q`): appended to what `out` holds; invalid text
-- leaves it as it was; the unused bits of the last group are not checked (`ab==` is `i`).
#guard encoded #[] (bytes "hello") == bytes "aGVsbG8=" && encoded (bytes "x:") (bytes "h") == bytes "x:aA=="
#guard decoded #[] (bytes "aGVsbG8=") == (bytes "hello", true) && decoded #[] (bytes "ab==") == (bytes "i", true)
#guard decoded (bytes "q") (bytes "a===") == (bytes "q", false) && decoded (bytes "q") (bytes "abc") == (bytes "q", false)
#guard decoded (bytes "q") #[] == (bytes "q", true) && decoded (bytes "q") (bytes "a=bc") == (bytes "q", false)

-- Each model against goose on a thousand pseudo-random inputs: digests of every result (goose run:
-- `digests 8204740333008466162 15577580013422153169`).
#guard digest_format 1000 == .ok 8204740333008466162
#guard digest_base64 1000 == .ok 15577580013422153169

-- std's mul_add is a function of its arguments without Lean code (its rounding is the
-- platform's), its caller noncomputable; random_bytes, an IO action, is left out without --io.
example : (mul_add__f64__f64__f64 : Float → Float → Float → Float) = mul_add__f64__f64__f64 := rfl

-- A call is the model.
example (out src : Array UInt8) : encoded out src = Hiss.base64_encode out src := rfl

end HissTests.StdWritesProps

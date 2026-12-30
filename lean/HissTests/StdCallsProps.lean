-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.StdCalls`, against what `goose run` prints:
-- calls into goose's standard library that hiss writes as Hiss models.
import HissTests.Gen.StdCalls

namespace HissTests.StdCallsProps

open HissTests.Gen.StdCalls

private def bytes (s : String) : Array UInt8 := s.toUTF8.data

-- rotl, rotr and byte_swap (goose run: `rot 591751041 2166572391 4294967295 2166572391
-- 1311768467463790320 81985529216486895 0`, `swap 13330 2018915346 578437695752307201`):
-- the count modulo the width, a negative one turning the other way.
#guard rot_left32 0x12345678 4 == 591751041 && rot_left32 0x12345678 (-4) == 2166572391
#guard rot_right32 0xffffffff 200 == 4294967295 && rot_right32 0x12345678 36 == 2166572391
#guard rot_left64 0x0123456789abcdef 68 == 1311768467463790320
#guard rot_right64 0x0123456789abcdef 0 == 81985529216486895 && rot_consts 0x12345678 == 0
#guard swap16 0x1234 == 13330 && swap32 0x12345678 == 2018915346
#guard swap64 0x0102030405060708 == 578437695752307201

-- position, find, rfind, starts_with, ends_with and compare (goose run: `position 2 -1 1 -1`,
-- `find 1 0 -1 -1 4 4 -1`, `affix true true false true false`, `compare -1 1 0 -1 1 0`):
-- an empty needle found at 0 (find) or at the end (rfind), a longer one nowhere, a prefix
-- before what it begins.
#guard colon_at (bytes "ab:c:") == 2 && colon_at #[] == -1
#guard seven_at #[1, 7, 3, 7] == 1 && seven_at #[1, 2] == -1
#guard crlf_at (bytes "a\r\nb\r\n") == 1 && find_in (bytes "abc") #[] == 0
#guard find_in (bytes "ab") (bytes "abc") == -1 && find_in #[] (bytes "a") == -1
#guard rfind_in (bytes "a\r\nb\r\n") (bytes "\r\n") == 4 && rfind_in (bytes "abcd") #[] == 4
#guard rfind_in (bytes "ab") (bytes "abc") == -1
#guard has_prefix (bytes "GET /") (bytes "GET ") && has_prefix (bytes "x") #[]
#guard !has_prefix (bytes "ab") (bytes "abc")
#guard has_suffix (bytes "x.goose") (bytes ".goose") && !has_suffix (bytes "se") (bytes "goose")
#guard order (bytes "ab") (bytes "abc") == -1 && order (bytes "b") (bytes "abc") == 1
#guard order #[] #[] == 0 && order #[] (bytes "a") == -1 && order #[0xff] #[0x01] == 1
#guard order (bytes "same") (bytes "same") == 0

-- binary's readers (goose run: `binary 258 33752069 72623859790382856 513 67305985
-- 578437695752307201`); a position whose bytes run past the end aborts.
#guard be16 #[1, 2, 3, 4, 5, 6, 7, 8] 0 == .ok 258 && be32 #[1, 2, 3, 4, 5, 6, 7, 8] 1 == .ok 33752069
#guard be64 #[1, 2, 3, 4, 5, 6, 7, 8] 0 == .ok 72623859790382856
#guard le16 #[1, 2, 3, 4, 5, 6, 7, 8] 0 == .ok 513 && le32 #[1, 2, 3, 4, 5, 6, 7, 8] 0 == .ok 67305985
#guard le64 #[1, 2, 3, 4, 5, 6, 7, 8] 0 == .ok 578437695752307201
#guard be16 #[1, 2] 1 == .error .outOfBounds && be32 #[1, 2, 3, 4] (-1) == .error .outOfBounds
#guard le64 #[1, 2, 3, 4, 5, 6, 7] 0 == .error .outOfBounds

-- Each model against goose on a thousand pseudo-random inputs: digests of every result
-- (goose run: `digests 11433636150267574010 3124839343469984688 10118157499327667023`).
#guard digest_bits 1000 == 11433636150267574010
#guard digest_search 1000 == .ok 3124839343469984688
#guard digest_binary 1000 == .ok 10118157499327667023

-- A call is the model: what the translation unfolds to.
example (x : UInt32) (n : Int64) : rot_left32 x n = Hiss.rotl32 x n := rfl
example (s : Array UInt8) : colon_at s = Hiss.position s 58 := rfl
example (s p : Array UInt8) : has_suffix s p = Hiss.ends_with s p := rfl

end HissTests.StdCallsProps

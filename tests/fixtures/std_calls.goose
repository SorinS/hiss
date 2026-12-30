// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: rot 591751041 2166572391 4294967295 2166572391 1311768467463790320 81985529216486895 0
// CHECK: swap 13330 2018915346 578437695752307201
// CHECK: position 2 -1 1 -1
// CHECK: find 1 0 -1 -1 4 4 -1
// CHECK: affix true true false true false
// CHECK: compare -1 1 0 -1 1 0
// CHECK: binary 258 33752069 72623859790382856 513 67305985 578437695752307201
// CHECK: digests 11433636150267574010 3124839343469984688 10118157499327667023

// Calls into goose's standard library that hiss writes as Hiss models
// (lean/Hiss/Prelude.lean): rotl, rotr and byte_swap; position, find,
// rfind, starts_with, ends_with (also as a method) and compare; binary's
// readers. A few cases each, and digests of many more over pseudo-random
// inputs, which lean/HissTests/StdCallsProps.lean checks against what
// goose run prints. Translated to lean/HissTests/Gen/StdCalls.lean.

import std;
import binary;

fn rot_left32(x: u32, n: i64) -> u32 { rotl(x, n) }
fn rot_right32(x: u32, n: u8) -> u32 { rotr(x, n) }
fn rot_left64(x: u64, n: i32) -> u64 { rotl(x, n) }
fn rot_right64(x: u64, n: i64) -> u64 { rotr(x, n) }
// Counts that are constants: an i64, negative turning the other way.
fn rot_consts(x: u32) -> u32 { rotl(x, 8) ^ rotr(x, -8) }
fn swap16(x: u16) -> u16 { byte_swap(x) }
fn swap32(x: u32) -> u32 { byte_swap(x) }
fn swap64(x: u64) -> u64 { byte_swap(x) }

fn colon_at(s: const u8[:]) -> i64 { position(s, ':') }
fn seven_at(xs: const i64[:]) -> i64 { position(xs, 7) }
fn crlf_at(s: const u8[:]) -> i64 { find(s, "\r\n") }
fn find_in(s: const u8[:], sub: const u8[:]) -> i64 { find(s, sub) }
fn rfind_in(s: const u8[:], sub: const u8[:]) -> i64 { rfind(s, sub) }
fn has_prefix(s: const u8[:], p: const u8[:]) -> bool { starts_with(s, p) }
fn has_suffix(s: const u8[:], p: const u8[:]) -> bool { s.ends_with(p) }
fn order(a: const u8[:], b: const u8[:]) -> i64 { compare(a, b) }

fn be16(b: const u8[:], at: i64) -> u16 { binary::u16be(b, at) }
fn be32(b: const u8[:], at: i32) -> u32 { binary::u32be(b, at) }
fn be64(b: const u8[:], at: i64) -> u64 { binary::u64be(b, at) }
fn le16(b: const u8[:], at: i64) -> u16 { binary::u16le(b, at) }
fn le32(b: const u8[:], at: i64) -> u32 { binary::u32le(b, at) }
fn le64(b: const u8[:], at: i64) -> u64 { binary::u64le(b, at) }

// FNV-1a's step, and a 64-bit LCG: what the digests fold and draw with.
fn mix(h: u64, v: u64) -> u64 { (h ^ v) * 1099511628211 }
fn step(s: u64) -> u64 { s * 6364136223846793005 + 1442695040888963407 }

// rotl, rotr and byte_swap at every width, by counts of several types.
fn digest_bits(trips: i64) -> u64 {
    var h: u64 = 14695981039346656037;
    var s: u64 = 3;
    for i in trips {
        s = step(s);
        let x = (s >> 32) as! u32;
        let n8 = (s >> 3) as! u8;
        let n16 = (s >> 23) as! i16;
        let n32 = (s >> 13) as! i32;
        h = mix(h, rotl(x, n8));
        h = mix(h, rotr(x, n32));
        h = mix(h, rotl(s, s as! i64));
        h = mix(h, rotr(s, n16));
        h = mix(h, rotr(x, s));
        h = mix(h, byte_swap(x));
        h = mix(h, byte_swap(s));
        h = mix(h, byte_swap((s >> 17) as! u16));
    }
    return h;
}

// n letters from a, b and c, drawn from seed.
fn word(seed: u64, n: i64) -> u8[>..] {
    var out: u8[>..] = [];
    var s = seed;
    for i in n {
        s = step(s);
        out.push(('a' + (s >> 61) % 3) as! u8);
    }
    return out;
}

// The searches and compare over short words, so that they match, miss,
// meet empty words and words longer than the text.
fn digest_search(trips: i64) -> u64 {
    var h: u64 = 14695981039346656037;
    var s: u64 = 7;
    for i in trips {
        s = step(s);
        let a = word(s, ((s >> 33) % 9) as! i64);
        s = step(s);
        let b = word(s, ((s >> 33) % 4) as! i64);
        s = step(s);
        let c = ('a' + (s >> 61) % 4) as! u8;
        h = mix(h, position(a, c) as! u64);
        h = mix(h, find(a, b) as! u64);
        h = mix(h, rfind(a, b) as! u64);
        h = mix(h, if starts_with(a, b) { 1 } else { 0 });
        h = mix(h, if a.ends_with(b) { 3 } else { 5 });
        h = mix(h, compare(a, b) as! u64);
    }
    return h;
}

// binary's readers at every position of 64 random bytes they fit at.
fn digest_binary(trips: i64) -> u64 {
    var h:    u64     = 14695981039346656037;
    var s:    u64     = 11;
    var data: u8[>..] = [];
    for i in 64 {
        s = step(s);
        data.push((s >> 56) as! u8);
    }
    for i in trips {
        s = step(s);
        let at = ((s >> 33) % 57) as! i64;
        h = mix(h, binary::u16be(data, at));
        h = mix(h, binary::u32be(data, at));
        h = mix(h, binary::u64be(data, at));
        h = mix(h, binary::u16le(data, at));
        h = mix(h, binary::u32le(data, at));
        h = mix(h, binary::u64le(data, at));
    }
    return h;
}

fn main() {
    print("rot ", rot_left32(0x12345678, 4), " ", rot_left32(0x12345678, -4), " ", rot_right32(0xffffffff, 200), " ",
          rot_right32(0x12345678, 36), " ", rot_left64(0x0123456789abcdef, 68), " ", rot_right64(0x0123456789abcdef, 0), " ",
          rot_consts(0x12345678));
    print("swap ", swap16(0x1234), " ", swap32(0x12345678), " ", swap64(0x0102030405060708));
    let xs: i64[4] = [1, 7, 3, 7];
    let ys: i64[2] = [1, 2];
    print("position ", colon_at("ab:c:"), " ", colon_at(""), " ", seven_at(xs), " ", seven_at(ys));
    print("find ", crlf_at("a\r\nb\r\n"), " ", find_in("abc", ""), " ", find_in("ab", "abc"), " ", find_in("", "a"), " ",
          rfind_in("a\r\nb\r\n", "\r\n"), " ", rfind_in("abcd", ""), " ", rfind_in("ab", "abc"));
    print("affix ", has_prefix("GET /", "GET "), " ", has_prefix("x", ""), " ", has_prefix("ab", "abc"), " ",
          has_suffix("x.goose", ".goose"), " ", has_suffix("se", "goose"));
    print("compare ", order("ab", "abc"), " ", order("b", "abc"), " ", order("", ""), " ", order("", "a"), " ",
          order("\xff", "\x01"), " ", order("same", "same"));
    let b: u8[8] = [1, 2, 3, 4, 5, 6, 7, 8];
    print("binary ", be16(b, 0), " ", be32(b, 1), " ", be64(b, 0), " ", le16(b, 0), " ", le32(b, 0), " ", le64(b, 0));
    print("digests ", digest_bits(1000), " ", digest_search(1000), " ", digest_binary(1000));
}

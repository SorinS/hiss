// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: ints 42|-42|-0042|-  42|ff|-1010|-8000000000000000|zz
// CHECK: uints 0|00ff|18446744073709551615|3w5e11264sgsf|     7
// CHECK: hex 00ff10
// CHECK: encode aGVsbG8= aGk= YWJj x:aA==
// CHECK: decode true hello|true hi|true i|false q|false q|true q|false q
// CHECK: digests 8204740333008466162 15577580013422153169

// Calls into goose's standard library that write a growable byte array or
// reach the OS: format_int and format_uint, base64's encode and decode,
// which hiss writes as Hiss models (lean/Hiss/Prelude.lean), and
// random_bytes and mul_add, std's own extern fns, declared opaque. A few
// cases each, and digests of many more over pseudo-random inputs, which
// lean/HissTests/StdWritesProps.lean checks against what goose run prints.
// Translated to lean/HissTests/Gen/StdWrites.lean, where random_bytes, an
// extern fn with effects, is skipped without --io, with its caller.

import std;
import base64;
import math;
import os;

fn ints(v: i64, width: i64, padc: u8) -> u8[>..] {
    var out: u8[>..] = [];
    format_int(out, v);
    out.push('|');
    format_int(out, 0 - v, 10, 0);
    out.push('|');
    format_int(out, 0 - v, 10, width, padc);
    out.push('|');
    format_int(out, 0 - v, 10, width, ' ');
    out.push('|');
    format_int(out, 255, 16);
    out.push('|');
    format_int(out, -10, 2, 1, '0');
    out.push('|');
    format_int(out, -9223372036854775807 - 1, 16);
    out.push('|');
    format_int(out, 1295, 36);
    return out;
}

fn uints(x: u32) -> u8[>..] {
    var out: u8[>..] = [];
    format_uint(out, 0, 2);
    out.push('|');
    format_uint(out, 255, 16, 4, '0');
    out.push('|');
    format_uint(out, 18446744073709551615);
    out.push('|');
    format_uint(out, 18446744073709551615, 36, 0, ' ');
    out.push('|');
    format_uint(out, x, 10, 6);
    return out;
}

// Bytes as hex, each a u8 widened to the u64 format_uint takes.
fn hex(b: const u8[:]) -> u8[>..] {
    var out: u8[>..] = [];
    for x in b { format_uint(out, x, 16, 2, '0'); }
    return out;
}

fn bad_base(out: u8[>..]&, base: i64) { format_int(out, 7, base); }

fn encoded(out: u8[>..]&, src: const u8[:]) { base64::encode(out, src); }

// What decode appends, or out as it was and false.
fn decoded(prefix: const u8[:], src: const u8[:]) -> u8[>..], bool {
    var out: u8[>..] = [];
    out.append(prefix);
    if !base64::decode(out, src) { return out, false; }
    return out, true;
}

fn salt(n: i64) -> u8[>..] {
    var b: u8[>..] = [];
    b.resize(n, 0);
    assert(::random_bytes(b));
    return b;
}

fn fused() -> bool {
    let x = 1.0 + 1.0 / 1073741824.0;
    return mul_add(x, x, -(1.0 + 2.0 / 1073741824.0)) != 0.0;
}

fn mix(h: u64, v: u64) -> u64 { (h ^ v) * 1099511628211 }
fn step(s: u64) -> u64 { s * 6364136223846793005 + 1442695040888963407 }

fn fold(h: u64, b: const u8[:]) -> u64 {
    var r = mix(h, b.len as! u64);
    for x in b { r = mix(r, x); }
    return r;
}

// format_int and format_uint at every base, width and padding, values of
// every size and sign.
fn digest_format(trips: i64) -> u64 {
    var h: u64 = 14695981039346656037;
    var s: u64 = 5;
    for i in trips {
        s = step(s);
        let v = (s as! i64) >> ((s >> 58) as! i64);
        s = step(s);
        let base = 2 + ((s >> 33) % 35) as! i64;
        let width = ((s >> 20) % 24) as! i64 - 2;
        let padc: u8 = if (s >> 10) % 2 == 0 { '0' } else { ' ' };
        var out: u8[>..] = [];
        format_int(out, v, base, width, padc);
        out.push('/');
        format_uint(out, s >> ((s >> 52) as! i64), base, width, padc);
        h = fold(h, out);
    }
    return h;
}

// n bytes drawn from seed, from all 256 or, with text, from the base64
// alphabet, '=' and a few others.
fn draw(seed: u64, n: i64, text: bool) -> u8[>..] {
    var out: u8[>..] = [];
    var s = seed;
    let alphabet = "ABCXYZabcxyz0189+/====-_.";
    for i in n {
        s = step(s);
        if text {
            out.push(alphabet[((s >> 40) % 25) as! i64]);
        } else {
            out.push((s >> 56) as! u8);
        }
    }
    return out;
}

// encode, decode of what it encodes, and decode of text that is mostly no
// base64: lengths of every remainder, padding where it may and may not go.
fn digest_base64(trips: i64) -> u64 {
    var h: u64 = 14695981039346656037;
    var s: u64 = 9;
    for i in trips {
        s = step(s);
        let raw = draw(s, ((s >> 33) % 13) as! i64, false);
        var enc: u8[>..] = [];
        base64::encode(enc, raw);
        h = fold(h, enc);
        var back: u8[>..] = [];
        back.push('<');
        let ok = base64::decode(back, enc);
        h = mix(fold(h, back), if ok { 1 } else { 2 });
        s = step(s);
        let junk = draw(s, ((s >> 33) % 4) as! i64 * 4, true);
        var dec: u8[>..] = [];
        let jok = base64::decode(dec, junk);
        h = mix(fold(h, dec), if jok { 3 } else { 4 });
    }
    return h;
}

fn main() {
    print("ints ", ints(42, 5, '0'));
    print("uints ", uints(7));
    print("hex ", hex("\x00\xff\x10"));
    var e: u8[>..] = [];
    encoded(e, "hello");
    e.push(' ');
    encoded(e, "hi");
    e.push(' ');
    encoded(e, "abc");
    e.append(" x:");
    encoded(e, "h");
    print("encode ", e);
    let a, oa = decoded("", "aGVsbG8=");
    let b, ob = decoded("", "aGk=");
    let c, oc = decoded("", "ab==");
    let d, od = decoded("q", "a===");
    let f, of = decoded("q", "abc");
    let g, og = decoded("q", "");
    let k, ok = decoded("q", "a=bc");
    print("decode ", oa, " ", a, "|", ob, " ", b, "|", oc, " ", c, "|", od, " ", d, "|", of, " ", f, "|", og, " ", g, "|",
          ok, " ", k);
    print("digests ", digest_format(1000), " ", digest_base64(1000));
}

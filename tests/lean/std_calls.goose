// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: bits_ok
// CHECK: bits_counts_ok
// CHECK: searches_ok
// CHECK: method_ok
// CHECK: elements_ok
// CHECK: compare_ok
// CHECK: binary_ok
// CHECK: global_qualifier_ok
// CHECK: unread_import_skip_ok
// CHECK: caller_namespace_skip_ok
// CHECK: program_fn_skip_ok
// CHECK: nested_fn_skip_ok
// CHECK: types_skip_ok
// CHECK: report_ok

// Calls into goose's standard library that hiss writes as a Hiss model
// (lean/Hiss/Prelude.lean): rotl, rotr, byte_swap, position, find, rfind,
// starts_with, ends_with, compare and binary's readers, where the call
// reaches std's function. Where it may reach another, or the arguments are
// of types the model does not compute, the call is skipped as before.

import std;
import os;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub {
            return true;
        }
    }
    return false;
}

fn translate(src: const u8[:], out: u8[>..]&, diags: u8[>..]&) -> bool {
    let opts = hiss::default_emit_options();
    return hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
}

// The translation skips nothing, and has every needle.
fn expect_emit(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if !translate(src, out, diags) {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    for n in needles {
        if !has_sub(out[..], n) {
            print(label, " missing: ", n, "\nOUT:\n", out[..]);
            exit(1);
        }
    }
    print(label);
}

// The translation skips something; each needle is in the module or the
// diagnostics.
fn expect_skip(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if translate(src, out, diags) {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    for n in needles {
        if !has_sub(out[..], n) && !has_sub(diags[..], n) {
            print(label, " missing: ", n, "\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
            exit(1);
        }
    }
    print(label);
}

// `hiss check` on a file of the test's own beside its %t.
fn expect_report(src: const u8[:], needles: const u8[:][:], label: const u8[:]) {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    if pfx.len == 0 {
        print("std_calls: run with a scratch path (goose-lit passes %t)");
        exit(1);
    }
    var last: i64 = -1;
    for i in pfx.len {
        if pfx[i] == '/' || pfx[i] == '\\' { last = i; }
    }
    var path: u8[>..] = [];
    path.append(if last >= 0 { pfx[..last] } else { "." });
    path.append("/std_calls_check.goose");
    assert(write_file(path[..], src));
    let opts = hiss::default_emit_options();
    var report: u8[>..] = [];
    let io_ok, _ = hiss::check_file_opts(path[..], opts, report);
    if !io_ok {
        print(label, " could not read ", path[..], "\n", report[..]);
        exit(1);
    }
    for n in needles {
        if !has_sub(report[..], n) {
            print(label, " missing: ", n, "\nREPORT:\n", report[..]);
            exit(1);
        }
    }
    print(label);
}

fn emit_cases() {
    // By the width of what is rotated or swapped; the count of any integer
    // type, a constant one an i64.
    expect_emit(
        "import std;\nfn mix(x: u32, y: u64, n: i32) -> u64 { rotl(x, n) ^ rotr(y, 7) }\nfn sw(a: u16, b: u32, c: u64) -> u64 { byte_swap(c) ^ byte_swap(b) ^ byte_swap(a) }\n",
        [
            "def mix (x : UInt32) (y : UInt64) (n : Int32) : UInt64 := Id.run do\n  return (Hiss.cast (Hiss.rotl32 x n) : UInt64) ^^^ (Hiss.rotr64 y 7)\n",
            "(Hiss.byte_swap64 c) ^^^ (Hiss.cast (Hiss.byte_swap32 b) : UInt64)",
            "(Hiss.cast (Hiss.byte_swap16 a) : UInt64)",
        ],
        "bits_ok",
    );
    expect_emit(
        "import std;\nfn counts(x: u64, a: u8, b: i16, c: u64) -> u64 { rotl(x, a) ^ rotr(x, b) ^ rotl(x, c) ^ rotr(x, -3) }\n",
        ["(Hiss.rotl64 x a) ^^^ (Hiss.rotr64 x b)", "(Hiss.rotl64 x c)", "(Hiss.rotr64 x (-3))"],
        "bits_counts_ok",
    );
    expect_emit(
        "import std;\nfn at(s: const u8[:]) -> i64 { position(s, ':') + find(s, \"\\r\\n\") + rfind(s, \"/\") }\nfn affix(s: const u8[:], p: const u8[:]) -> bool { starts_with(s, p) && ends_with(s, \"x\") }\n",
        [
            "  return ((Hiss.position s 58) + (Hiss.find s (#[13, 10] : Array UInt8))) + (Hiss.rfind s (#[47] : Array UInt8))\n",
            "  return (Hiss.starts_with s p) && (Hiss.ends_with s (#[120] : Array UInt8))\n",
        ],
        "searches_ok",
    );
    // A method call is a call of the function (goose_spec.md §11.1).
    expect_emit(
        "import std;\nfn m(s: const u8[:], buf: u8[>..]&) -> bool { s.starts_with(\"GET \") || buf.ends_with(s) }\n",
        ["(Hiss.starts_with s (#[71, 69, 84, 32] : Array UInt8)) || (Hiss.ends_with buf s)"],
        "method_ok",
    );
    // Arrays of other integers, and of bools; the value at the element type.
    expect_emit(
        "import std;\nfn e(xs: const i64[:], fs: const bool[:]) -> i64 { position(xs, 7) + position(fs, true) + find(xs, xs[1..]) }\n",
        ["(Hiss.position xs 7) + (Hiss.position fs true)", "(Hiss.find xs (← Hiss.slice xs 1 (Hiss.len xs)))"],
        "elements_ok",
    );
    expect_emit("import std;\nfn c(a: const u8[:], b: u8[>..]&) -> i64 { compare(a, b) }\n", ["  return (Hiss.compare_bytes a b, b)\n"], "compare_ok");
    // binary's readers abort past the end; the position an index.
    expect_emit(
        "import std;\nimport binary;\nfn r(b: const u8[:], at: i32) -> u64 { binary::u64le(b, 0) + binary::u32be(b, at) + binary::u16be(b, 2) }\n",
        [
            "def r (b : Array UInt8) («at» : Int32) : Res UInt64 := do\n",
            "((← Hiss.binary_u64le b 0) + (Hiss.cast (← Hiss.binary_u32be b (Hiss.cast «at» : Int64)) : UInt64))",
            "(Hiss.cast (← Hiss.binary_u16be b 2) : UInt64)",
        ],
        "binary_ok",
    );
    // `::position` names the global function where a namespaced one of
    // that name would shadow it.
    expect_emit(
        "namespace net;\nimport std;\nfn position(a: i64, b: i64, c: i64) -> i64 { a + b + c }\nfn p(s: const u8[:]) -> i64 { ::position(s, '/') }\n",
        ["  return Hiss.position s 47\n"],
        "global_qualifier_ok",
    );
}

fn skip_cases() {
    // A module hiss did not read may declare the function the call reaches.
    expect_skip(
        "import std;\nimport .helpers;\nfn p(s: const u8[:]) -> i64 { position(s, ':') }\n",
        ["-- hiss: skipped p: unsupported call to unknown or stdlib fn position ("],
        "unread_import_skip_ok",
    );
    // From namespace regex, `find` is std's regex::find; from one that
    // declares the name, that namespace's function.
    expect_skip(
        "namespace regex;\nimport std;\nfn f(s: const u8[:]) -> i64 { find(s, \"x\") }\n",
        ["-- hiss: skipped f: unsupported call to unknown or stdlib fn find ("],
        "caller_namespace_skip_ok",
    );
    // A function of the program of that name, of whatever arity, is in the
    // overload set the call picks from.
    expect_skip(
        "import std;\nfn compare(a: i64, b: i64, c: i64) -> i64 { a }\nfn c(a: const u8[:], b: const u8[:]) -> i64 { compare(a, b) }\n",
        ["-- hiss: skipped c: unsupported "],
        "program_fn_skip_ok",
    );
    expect_skip(
        "import std;\nfn n(s: const u8[:]) -> i64 {\n    fn position(a: const u8[:], b: u8) -> i64 { 0 }\n    return position(s, 'x');\n}\n",
        ["-- hiss: skipped n: unsupported "],
        "nested_fn_skip_ok",
    );
    // Types the model does not compute: std has no rotl of a u8, floats
    // compare otherwise, and binary reads bytes.
    expect_skip(
        "import std;\nimport binary;\nfn a(x: u8) -> u64 { rotl(x, 1) }\nfn b(s: const f64[:]) -> i64 { position(s, 1.0) }\nfn c(s: const i32[:]) -> u32 { binary::u32be(s, 0) }\nfn d(s: const u8[:], t: const i64[:]) -> i64 { find(s, t) }\n",
        [
            "-- hiss: skipped a: unsupported call to unknown or stdlib fn rotl (",
            "-- hiss: skipped b: unsupported call to unknown or stdlib fn position (",
            "-- hiss: skipped c: unsupported call to unknown or stdlib fn binary::u32be (",
            "-- hiss: skipped d: unsupported call to unknown or stdlib fn find (",
        ],
        "types_skip_ok",
    );
}

fn main() {
    emit_cases();
    skip_cases();
    expect_report(
        "import std;\nimport binary;\nfn p(s: const u8[:]) -> i64 { position(s, ':') }\nfn r(b: const u8[:]) -> u32 { binary::u32be(b, 0) }\n",
        ["ok (pure) p\n", "ok (abort) r\n"],
        "report_ok",
    );
}

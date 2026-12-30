// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: format_ok
// CHECK: format_loop_ok
// CHECK: encode_ok
// CHECK: decode_ok
// CHECK: decode_operand_ok
// CHECK: random_bytes_io_ok
// CHECK: random_bytes_skip_ok
// CHECK: mul_add_ok
// CHECK: namespaced_program_fn_ok
// CHECK: program_fn_ok
// CHECK: limited_skip_ok
// CHECK: place_skip_ok
// CHECK: caller_namespace_skip_ok
// CHECK: unread_import_skip_ok
// CHECK: report_ok

// Calls into goose's standard library that write a growable byte array or
// reach the OS. hiss adds std's declarations of the functions a program
// calls and does not declare: format_int, format_uint and base64's encode
// and decode, whose calls are Hiss models, and random_bytes and mul_add,
// std's own extern fns, declared opaque. Their calls are then those of a
// declared function: defaults written out, arguments widened, the array
// written back, effects carried to the caller.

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

fn translate(src: const u8[:], io: bool, out: u8[>..]&, diags: u8[>..]&) -> bool {
    var opts = hiss::default_emit_options();
    opts.allow_io = io;
    return hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
}

// The translation skips nothing, and has every needle.
fn expect_emit(src: const u8[:], io: bool, needles: const u8[:][:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if !translate(src, io, out, diags) {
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
fn expect_skip(src: const u8[:], io: bool, needles: const u8[:][:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    if translate(src, io, out, diags) {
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
        print("std_writes: run with a scratch path (goose-lit passes %t)");
        exit(1);
    }
    var last: i64 = -1;
    for i in pfx.len {
        if pfx[i] == '/' || pfx[i] == '\\' { last = i; }
    }
    var path: u8[>..] = [];
    path.append(if last >= 0 { pfx[..last] } else { "." });
    path.append("/std_writes_check.goose");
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
    // The defaults std declares written out, the value widened to the i64
    // or u64 std takes, the array written back; a base outside 2..36
    // aborts, so the caller may.
    expect_emit(
        "import std;\nfn f(out: u8[>..]&, v: i32, w: i64) { format_int(out, v); format_uint(out, 255, 16, w, '0'); }\n",
        false,
        [
            "def f (out : Array UInt8) (v : Int32) (w : Int64) : Res (Array UInt8) := do\n",
            "  let _h0 ← Hiss.format_int out (Hiss.cast v : Int64) 10 0 32\n  out := _h0\n",
            "  let _h1 ← Hiss.format_uint out 255 16 w 48\n  out := _h1\n",
        ],
        "format_ok",
    );
    expect_emit(
        "import std;\nfn hex(b: const u8[:]) -> u8[>..] { var out: u8[>..] = []; for x in b { format_uint(out, x, 16, 2, '0'); } return out; }\n",
        false,
        ["  for x in b do\n    let _h0 ← Hiss.format_uint out (Hiss.cast x : UInt64) 16 2 48\n    out := _h0\n"],
        "format_loop_ok",
    );
    expect_emit(
        "import std;\nimport base64;\nfn e(out: u8[>..]&, b: const u8[:]) { base64::encode(out, b); }\n",
        false,
        ["def e (out : Array UInt8) (b : Array UInt8) : Array UInt8 := Id.run do\n", "  let _h0 := Hiss.base64_encode out b\n  out := _h0\n"],
        "encode_ok",
    );
    expect_emit(
        "import std;\nimport base64;\nfn d(out: u8[>..]&, t: const u8[:]) -> bool { let ok = base64::decode(out, t); return ok; }\nfn r(out: u8[>..]&, t: const u8[:]) -> bool { return base64::decode(out, t); }\n",
        false,
        [
            "  let (ok, _h0) := Hiss.base64_decode out t\n  out := _h0\n  return (ok, out)\n",
            "  let (_h1, _h0) := Hiss.base64_decode (out) (t)\n  out := _h0\n  return (_h1, out)\n",
        ],
        "decode_ok",
    );
    // Read as an operand, the call goes before what reads it, only where
    // `||` gets to it.
    expect_emit(
        "import std;\nimport base64;\nfn d(out: u8[>..]&, t: const u8[:], has: bool) -> bool {\n    if !has || !base64::decode(out, t) { out.clear(); return false; }\n    return true;\n}\n",
        false,
        ["  let _h0 ← if !has then pure true else do\n    let (_h2, _h1) := Hiss.base64_decode (out) (t)\n    out := _h1\n"],
        "decode_operand_ok",
    );
    // std's random_bytes, an extern fn with effects: an IO action under
    // --io, declared where std declares it, its caller IO.
    expect_emit(
        "import std;\nimport os;\nfn salt(n: i64) -> u8[>..] { var b: u8[>..] = []; b.resize(n, 0); assert(::random_bytes(b)); return b; }\n",
        true,
        [
            "-- hiss: opaque random_bytes: extern fn with effects, an IO action, C symbol gs_os_random_bytes (stdlib/os.goose:107:11)\n",
            "@[implemented_by random_bytes.unavailable] opaque random_bytes : Array UInt8 → IO (Bool × Array UInt8)\n",
            "def salt (n : Int64) : IO (Array UInt8) := do\n",
            "    let (_h1, _h0) ← random_bytes (b)\n    b := _h0\n    Hiss.assert (_h1)\n",
        ],
        "random_bytes_io_ok",
    );
    expect_skip(
        "import std;\nimport os;\nfn fill(b: u8[:]) -> bool { return ::random_bytes(b); }\n",
        false,
        ["-- hiss: skipped fill: unsupported calls extern fn random_bytes, which has effects (use --io) ("],
        "random_bytes_skip_ok",
    );
    // mul_add rounds as the platform does: a function of its arguments no
    // proof sees into, which makes its caller noncomputable.
    expect_emit(
        "import std;\nimport math;\nfn fused(x: f64) -> bool { return mul_add(x, x, -1.0) != 0.0; }\n",
        false,
        [
            "-- hiss: opaque mul_add: extern pure fn, C symbol gs_mul_add (stdlib/math.goose:34:16)\n",
            "noncomputable section\n",
            "noncomputable opaque mul_add__f64__f64__f64 : Float → Float → Float → Float\n",
        ],
        "mul_add_ok",
    );
    // A function of another namespace named as std's base64 one: the
    // call of base64::encode is still std's.
    expect_emit(
        "namespace hex;\nimport std;\nimport base64;\nfn encode(out: u8[>..]&, b: const u8[:]) { out.append(b); }\nfn both(out: u8[>..]&, b: const u8[:]) { base64::encode(out, b); encode(out, b); }\n",
        false,
        ["  let _h0 := Hiss.base64_encode out b\n  out := _h0\n  let _h1 := encode out b\n"],
        "namespaced_program_fn_ok",
    );
    // A program that declares the name calls its own.
    expect_emit(
        "import std;\nfn format_int(out: u8[>..]&, v: i64) { out.push(1); }\nfn f(out: u8[>..]&) { format_int(out, 5); }\n",
        false,
        ["  let _h0 := format_int out 5\n"],
        "program_fn_ok",
    );
}

fn skip_cases() {
    // A limited array's capacity, which Goose's push checks: not modelled.
    expect_skip(
        "import std;\nfn lim(v: i64) -> i64 { var s: u8[..4] = []; format_int(s, v); return s.len; }\n",
        false,
        ["-- hiss: skipped lim: unsupported call into std writing what is no growable byte array: format_int ("],
        "limited_skip_ok",
    );
    expect_skip(
        "import std;\nstruct C { host: u8[>..] }\nfn fld(c: C&, v: i64) { format_int(c.host, v); }\n",
        false,
        // A field given to a std write stays skipped: since place arguments
        // (feat/place-arguments), by its rule for a place given to an extern.
        ["-- hiss: skipped fld: unsupported element, field or slice passed to extern fn format_int ("],
        "place_skip_ok",
    );
    // From namespace json, `format_int` is json's.
    expect_skip(
        "namespace json;\nimport std;\nfn f(out: u8[>..]&, v: i64) { format_int(out, v); }\n",
        false,
        ["-- hiss: skipped f: unsupported call to unknown or stdlib fn format_int ("],
        "caller_namespace_skip_ok",
    );
    expect_skip(
        "import std;\nimport base64;\nimport .codec;\nfn e(out: u8[>..]&, b: const u8[:]) { base64::encode(out, b); }\n",
        false,
        ["-- hiss: skipped e: unsupported call to unknown or stdlib fn base64::encode ("],
        "unread_import_skip_ok",
    );
}

fn main() {
    emit_cases();
    skip_cases();
    expect_report(
        "import std;\nimport base64;\nfn f(out: u8[>..]&, v: i64) { format_int(out, v, 16); }\nfn e(out: u8[>..]&, b: const u8[:]) { base64::encode(out, b); }\n",
        ["ok (abort) f\n", "ok (pure) e\n"],
        "report_ok",
    );
}

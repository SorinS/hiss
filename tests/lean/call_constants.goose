// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: call_const_order_ok
// CHECK: untyped_struct_ok
// CHECK: untyped_array_ok
// CHECK: named_call_const_ok
// CHECK: nested_call_const_ok
// CHECK: widened_ok
// CHECK: aborting_init_ok
// CHECK: always_aborting_init_ok
// CHECK: fit_init_ok
// CHECK: skipped_fn_skip_ok
// CHECK: several_results_skip_ok
// CHECK: ref_param_skip_ok
// CHECK: converted_skip_ok
// CHECK: builtin_skip_ok
// CHECK: cycle_skip_ok
// CHECK: io_skip_ok
// CHECK: named_left_skip_ok
// CHECK: named_left_decl_ok

// A constant initialized by calls (goose_spec.md §11.1: run once, before
// main; an abort ends the program there) is the Lean def of its
// initializer where each function called is a pure def: not skipped,
// unable to abort, without I/O, writing no reference parameter, with one
// result the constant's type takes as it is. The def follows the
// functions, and precedes the functions naming it. Any other such constant
// is left out, naming the call, and so is a constant naming one; a
// function naming one is skipped.

import std;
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

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("inline.goose", src, "", out, diags);
    if !clean {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn check_skip_opts(src: const u8[:], diag_needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("bad.goose", src, opts, out, diags);
    if clean {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    if !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn check_skip(src: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    let rel = hiss::default_emit_options();
    check_skip_opts(src, diag_needle, label, rel);
}

fn main() {
    // After the function, before the function naming it.
    check_emit(
        "fn f() -> i64 { return 3; } let C: i64 = f(); fn g() -> i64 { return C + 1; }",
        "def f : Int64 := Id.run do\n  return 3\n\ndef C : Int64 := f\n\ndef g : Int64 := Id.run do",
        "call_const_order_ok",
    );
    // Without a written type: the function's result type.
    check_emit(
        "struct P { x: i64 } fn mk(x: i64) -> P { return P { x: x }; } let O = mk(1); fn g() -> i64 { return O.x; }",
        "def O : P := mk 1",
        "untyped_struct_ok",
    );
    check_emit("fn ev() -> i64[2] { return [2, 4]; } let E = ev();", "def E : Array Int64 := ev", "untyped_array_ok");
    // A constant naming one comes after it; a function naming one, which another calls.
    check_emit(
        "fn f() -> i64 { return 3; } let C: i64 = f(); let D: i64 = C * 2; fn g() -> i64 { return D; }",
        "def C : Int64 := f\n\ndef D : Int64 := C * 2\n\ndef g",
        "named_call_const_ok",
    );
    check_emit(
        "fn f() -> i64 { return 3; } let C: i64 = f(); fn h(x: i64) -> i64 { return C + x; } let H: i64 = h(2);",
        "def C : Int64 := f\n\ndef h (x : Int64) : Int64 := Id.run do\n  return C + x\n\ndef H : Int64 := h 2",
        "nested_call_const_ok",
    );
    // Widened, as goose widens (§6.3).
    check_emit("fn s() -> i32 { return 7; } let W: i64 = s();", "def W : Int64 := (Hiss.cast (s) : Int64)", "widened_ok");

    // A call that may abort: the initializer's value, or the type's default
    // where it aborts, which ends the program before main.
    check_emit(
        "fn r(n: i64) -> i64 { return 100 / n; } let R: i64 = r(4); fn g() -> i64 { return R; }",
        "def R : Int64 :=\n  match (show Res (Int64) from do\n    return (← r 4)) with\n  | .ok v => v\n  | .error _ => default\n\ndef g : Int64 := Id.run do\n  return R",
        "aborting_init_ok",
    );
    check_emit("fn r(n: i64) -> i64 { return 100 / n; } let Z: i64 = r(0);", "  match (show Res (Int64) from do\n    return (← r 0)) with", "always_aborting_init_ok");
    check_emit(
        "fn put(b: u8[..2]) -> i64 { return b.len; } let P: i64 = put(\"abc\");",
        "    return put (← Hiss.toBounded ((#[97, 98, 99] : Array UInt8)) 2)) with",
        "fit_init_ok",
    );
    // A function hiss skips; several results; a reference parameter written.
    check_skip(
        "fn p() -> i64 { var xs: dictionary<i64, i64> = dictionary<i64, i64> {}; return xs.len; } let P: i64 = p();",
        "initializer: call to p, which hiss skips (in let P)",
        "skipped_fn_skip_ok",
    );
    check_skip("fn two() -> i64, i64 { return 1, 2; } let T: i64 = two();", "initializer: call to two, which has no single result (in let T)", "several_results_skip_ok");
    check_skip(
        "fn w(x: i64&) -> i64 { x = 1; return 2; } let K: i64 = 5; let W: i64 = w(K);",
        "initializer: call to w, which writes a reference parameter (in let W)",
        "ref_param_skip_ok",
    );
    // A result the constant's type adapts, which may abort.
    check_skip(
        "fn grow() -> u8[>..] { var b: u8[>..] = []; b.push(1); return b; } let L: u8[..4] = grow();",
        "initializer: call to grow, whose result the constant's type converts (in let L)",
        "converted_skip_ok",
    );
    // No function of the program; a call cycle.
    check_skip("let M: i64 = min(3, 4);", "initializer: call to min, no function of the program (in let M)", "builtin_skip_ok");
    check_skip("fn cyc() -> i64 { return L + 1; } let L: i64 = cyc();", "initializer: call to cyc, which hiss skips (in let L)", "cycle_skip_ok");
    // I/O, under --io.
    var io = hiss::default_emit_options();
    io.allow_io = true;
    check_skip_opts("fn pr() -> i64 { print(1); return 1; } let Q: i64 = pr();", "initializer: call to pr, which does I/O (in let Q)", "io_skip_ok", io);
    // A constant naming one left out is left out, naming it.
    check_skip(
        "fn r(n: i64) -> i64 { print(n); return n; } let R: i64 = r(4); let S: i64 = R + 1; fn g() -> i64 { return S; }",
        "constant S: initializer: constant R: initializer: call to r, which hiss skips (in g)",
        "named_left_skip_ok",
    );
    check_skip(
        "fn r(n: i64) -> i64 { print(n); return n; } let R: i64 = r(4); let S: i64 = R + 1;",
        "initializer: constant R: initializer: call to r, which hiss skips (in let S)",
        "named_left_decl_ok",
    );
}

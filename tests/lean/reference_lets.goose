// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: addr_binding_ok
// CHECK: addr_arg_ok
// CHECK: addr_choice_ok
// CHECK: addr_lowered_ok
// CHECK: annotated_read_ok
// CHECK: written_before_ok
// CHECK: per_iteration_ok
// CHECK: after_scope_ok
// CHECK: annotated_write_after_skip_ok
// CHECK: annotated_call_write_skip_ok
// CHECK: annotated_write_through_skip_ok
// CHECK: annotated_call_through_skip_ok
// CHECK: addr_write_after_skip_ok
// CHECK: var_ref_write_after_skip_ok
// CHECK: loop_write_skip_ok
// CHECK: branch_write_skip_ok
// CHECK: field_write_skip_ok
// CHECK: elem_write_skip_ok
// CHECK: choice_ref_write_skip_ok
// CHECK: param_ref_write_skip_ok
// CHECK: nonfixed_write_after_skip_ok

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
    if !has_sub(out[..], needle) || has_sub(out[..], "~~~") {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn check_skip(src: const u8[:], out_needle: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("bad.goose", src, "", out, diags);
    if clean {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], out_needle) || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    // `&x` read as a value is `x` (goose_spec.md §3.8), not its complement `~~~x`.
    check_emit(
        "fn f() -> i64 { var c = 3; let r = &c; return r + 1; }",
        "  let r := c\n  return r + 1",
        "addr_binding_ok",
    );
    check_emit(
        "fn twice(x: i64) -> i64 { return x * 2; } fn f() -> i64 { var c = 3; return twice(&c); }",
        "  return twice c",
        "addr_arg_ok",
    );
    // A construct choosing a reference gives a copy (§4.1).
    check_emit(
        "fn f(b: bool) -> i64 { var x = 1; var y = 2; let r = if b { &x } else { &y }; x = 9; return r; }",
        "  let r := (if b then x else y)",
        "addr_choice_ok",
    );
    // Lowered where an operand may abort.
    check_emit(
        "fn f(b: bool, i: i64) -> i64 { var xs: i64[2] = [4, 5]; let v = if b { &xs[i] } else { &xs[0] }; return v; }",
        "    let _h1 ← Hiss.get (xs) (i)\n    pure (_h1)",
        "addr_lowered_ok",
    );
    // A reference-typed binding is a copy, which means what Goose means while
    // nothing writes the storage it names.
    check_emit(
        "fn f() -> i64 { var c = 2; let r: const i64& = c; return r * 3; }",
        "  let r : Int64 := c\n  return r * 3",
        "annotated_read_ok",
    );
    check_emit(
        "fn f() -> i64 { var c = 0; c = 4; let r: const i64& = c; return r; }",
        "  c := 4\n  let r : Int64 := c\n  return r",
        "written_before_ok",
    );
    // Bound again in each iteration, after the iteration's write.
    check_emit(
        "fn f() -> i64 { var c = 0; var t = 0; for i in 3 { c += 1; let r: const i64& = c; t += r; } return t; }",
        "    c := c + (1)\n    let r : Int64 := c\n    t := t + (r)",
        "per_iteration_ok",
    );
    // Written after the block the binding lives in.
    check_emit(
        "fn f(b: bool) -> i64 { var c = 1; var t = 0; if b { let r: const i64& = c; t = r; } c = 7; return t + c; }",
        "    let r : Int64 := c\n    t := r\n  c := 7",
        "after_scope_ok",
    );
    // The storage written while the binding names it: Goose reads the new
    // value through the binding, the copy kept the old one.
    check_skip(
        "fn f() -> i64 { var c = 0; let r: const i64& = c; c = 5; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r (in f)",
        "annotated_write_after_skip_ok",
    );
    check_skip(
        "fn bump(x: i64&) { x += 1; } fn f() -> i64 { var c = 0; let r: const i64& = c; bump(c); return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "annotated_call_write_skip_ok",
    );
    // A write through the binding reaches the storage it names.
    check_skip(
        "fn f() -> i64 { var c = 0; let r: i64& = c; r = 7; return c; }",
        "-- hiss: skipped f: unsupported write through reference binding r",
        "write through reference binding r",
        "annotated_write_through_skip_ok",
    );
    check_skip(
        "fn bump(x: i64&) { x += 1; } fn f() -> i64 { var c = 1; let r: i64& = c; bump(r); return c; }",
        "-- hiss: skipped f: unsupported write through reference binding r",
        "write through reference binding r",
        "annotated_call_through_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var c = 0; let r = &c; c = 3; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "addr_write_after_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var c = 2; var r: i64& = c; c++; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "var_ref_write_after_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var c = 0; let r: const i64& = c; var t = 0; for i in 2 { c += 1; t += r; } return t; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "loop_write_skip_ok",
    );
    check_skip(
        "fn f(b: bool) -> i64 { var c = 0; let r: const i64& = c; if b { c = 12; } return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "branch_write_skip_ok",
    );
    check_skip(
        "struct P { x: i64, y: i64 } fn f() -> i64 { var p = P { x: 1, y: 2 }; let r: i64& = p.y; p.y = 70; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "field_write_skip_ok",
    );
    check_skip(
        "fn f() -> i64 { var xs: i64[3] = [4, 5, 6]; let r: i64& = xs[1]; xs[1] = 50; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "elem_write_skip_ok",
    );
    // A reference-typed binding of a construct names the place it chooses.
    check_skip(
        "fn f(b: bool) -> i64 { var x = 1; var y = 2; let r: const i64& = if b { x } else { y }; x = 5; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "choice_ref_write_skip_ok",
    );
    check_skip(
        "fn f(x: i64&) -> i64 { let r: const i64& = x; x = 17; return r; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding r",
        "write to the referent of reference binding r",
        "param_ref_write_skip_ok",
    );
    // A variable-size variable bound without a written type is a reference too.
    check_skip(
        "fn f() -> i64 { var b: u8[>..] = [1, 2, 3]; let w = b; b.push(4); return w.len; }",
        "-- hiss: skipped f: unsupported write to the referent of reference binding w",
        "write to the referent of reference binding w",
        "nonfixed_write_after_skip_ok",
    );
}

// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: param_cap_ok
// CHECK: ref_param_cap_ok
// CHECK: field_cap_ok
// CHECK: named_cap_ok
// CHECK: local_cap_ok
// CHECK: lowered_cap_ok
// CHECK: u64_len_ok
// CHECK: u64_cap_ok
// CHECK: u64_let_skip_ok
// CHECK: elem_cap_skip_ok
// CHECK: call_cap_skip_ok
// CHECK: runtime_cap_skip_ok
// CHECK: unevaluated_cap_skip_ok
// CHECK: slice_cap_skip_ok
// CHECK: grow_cap_skip_ok

// `.cap` of a limited array of static capacity `T[..k]` is k (goose_spec.md
// §3.3), written where the receiver is a variable or a field of one, which
// goose evaluates without an effect. Any other `.cap` skips its function: of
// an element or a call's result (whose evaluation may abort), of a `T[..]`
// (its capacity chosen where it is built), of a capacity hiss does not
// evaluate, of a slice or a growable array (which goose refuses).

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

fn check_skip(src: const u8[:], diag_needle: const u8[:], label: const u8[:]) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source("bad.goose", src, "", out, diags);
    if clean {
        print(label, " unexpectedly clean\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], "-- hiss: skipped f:") || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    // A parameter, a field of a field, a capacity a named constant gives, a local.
    check_emit("fn f(b: u8[..8]) -> i64 { return b.cap - b.len; }", "return (8 : Int64) - (Hiss.len b)", "param_cap_ok");
    check_emit("fn f(b: u8[..8]&) -> i64 { return b.cap; }", "return ((8 : Int64), b)", "ref_param_cap_ok");
    check_emit(
        "struct B { t: i32[..7] } struct A { b: B } fn f(a: A) -> i64 { return a.b.t.cap; }",
        "return (7 : Int64)",
        "field_cap_ok",
    );
    check_emit("const K = 12; fn f(b: u8[..K]) -> i64 { return b.cap; }", "return (12 : Int64)", "named_cap_ok");
    check_emit("fn f() -> i64 { var b: u8[..3] = []; b.push(1); return b.cap; }", "return (3 : Int64)", "local_cap_ok");
    // In a condition whose other operand is lowered.
    check_emit(
        "fn g(n: i64) -> i64 { return 10 / n; } fn f(b: u8[..9], n: i64) -> bool { return g(n) < b.cap && g(n + 1) > b.cap; }",
        "pure ((decide ((_h2) > ((9 : Int64)))) : Bool)",
        "lowered_cap_ok",
    );

    // Against a u64, a `.len` or a `.cap` converts to u64 (§6.1); a `let`
    // bound to one, which goose checks for writable references, skips.
    check_emit("fn f(x: u64, s: const u8[:]) -> bool { return x < s.len; }", "return x < (Hiss.cast (Hiss.len s) : UInt64)", "u64_len_ok");
    check_emit("fn f(x: u64, b: u8[..8]) -> bool { return x > b.cap; }", "return x > (Hiss.cast (8 : Int64) : UInt64)", "u64_cap_ok");
    check_skip("fn f(x: u64, s: const u8[:]) -> bool { let n = s.len; return x < n; }", "incompatible binary operand types", "u64_let_skip_ok");

    // An element, a call's result: goose evaluates the receiver, which may abort.
    check_skip(
        "struct R { t: u8[..4] } fn f(rs: const R[:], i: i64) -> i64 { return rs[i].t.cap; }",
        "limited array .cap of an element or a value, not a variable or field",
        "elem_cap_skip_ok",
    );
    check_skip(
        "fn mk() -> u8[..4] { return []; } fn f() -> i64 { return mk().cap; }",
        "limited array .cap of an element or a value, not a variable or field",
        "call_cap_skip_ok",
    );
    // A `T[..]`, a capacity hiss does not evaluate.
    check_skip("fn f(b: u8[..]&) -> i64 { return b.cap; }", "limited array .cap of a T[..], whose capacity its type does not give", "runtime_cap_skip_ok");
    check_skip("const K = 4; fn f(b: u8[..2 * K]&) -> i64 { return b.cap; }", "limited array .cap of a capacity hiss does not evaluate", "unevaluated_cap_skip_ok");
    // No `.cap` in Goose: a slice, a growable array.
    check_skip("fn f(s: const u8[:]) -> i64 { return s.cap; }", "slice or buffer .cap", "slice_cap_skip_ok");
    check_skip("fn f(b: i64[>..]&) -> i64 { return b.cap; }", "slice or buffer .cap", "grow_cap_skip_ok");
}

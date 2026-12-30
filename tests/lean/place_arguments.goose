// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: field_arg_ok
// CHECK: two_fields_ok
// CHECK: element_arg_ok
// CHECK: element_field_arg_ok
// CHECK: subslice_arg_ok
// CHECK: open_bounds_ok
// CHECK: from_end_bounds_ok
// CHECK: index_held_before_later_ok
// CHECK: index_held_for_call_ok
// CHECK: expression_arg_ok
// CHECK: index_checked_first_ok
// CHECK: range_checked_first_ok
// CHECK: view_sees_write_ok
// CHECK: pure_extern_arg_ok
// CHECK: same_place_skip_ok
// CHECK: two_elements_skip_ok
// CHECK: whole_and_field_skip_ok
// CHECK: two_ranges_skip_ok
// CHECK: extern_place_skip_ok
// CHECK: immutable_place_skip_ok
// CHECK: lowered_index_skip_ok
// CHECK: held_slice_skip_ok

// Place arguments (goose_spec.md §2, §7.2): a field, an element or a
// sub-slice of a variable given to a mutable parameter. Goose binds the
// parameter to the place, resolved where the argument is evaluated, and the
// callee writes it there. hiss passes the place's value and writes what the
// callee gives back into the place after the call, through the same
// indexes and bounds (a range with Hiss.putRange).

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

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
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

fn check_skip(src: const u8[:], diag_needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("bad.goose", src, opts, out, diags);
    if clean || !has_sub(out[..], "-- hiss: skipped f: unsupported ") || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    let rel = hiss::default_emit_options();
    var io = hiss::default_emit_options();
    io.allow_io = true;
    let decls = "struct V { x: i64, y: i64, } struct S { a: V, b: V, xs: i64[4], buf: u8[8], } fn bump(v: i64&) { v += 1; } fn two(p: i64&, q: i64&) { p += 1; q += 2; } fn fill(d: u8[:]) { d[0] = 7; } ";
    let more = "fn div0(a: i64, b: i64) -> i64 { return a / b; } fn addn(v: i64&, n: i64) { v += n; } fn bumpi(x: i64&) -> i64 { x += 1; return x; } ";
    var src: u8[>..] = [];

    // A field, written back into the variable.
    src.clear(); src.append(decls); src.append("fn f(s: S&) { bump(s.a.x); }");
    check_emit(src[..], "  let _h0 := bump s.a.x\n  s := { s with a := { s.a with x := _h0 } }", "field_arg_ok", rel);
    src.clear(); src.append(decls); src.append("fn f(s: S&) { two(s.a.x, s.b.y); }");
    check_emit(src[..], "  let (_h0, _h1) := two s.a.x s.b.y\n  s := { s with a := { s.a with x := _h0 } }\n  s := { s with b := { s.b with y := _h1 } }", "two_fields_ok", rel);
    // An element, read at the call and written back through its index.
    src.clear(); src.append(decls); src.append("fn f(s: S&, i: i64) { bump(s.xs[i]); }");
    check_emit(src[..], "  let _h0 := bump (← Hiss.get s.xs (i))\n  let _h1 ← Hiss.set s.xs (i) (_h0)\n  s := { s with xs := _h1 }", "element_arg_ok", rel);
    src.clear(); src.append(decls); src.append("struct R { v: V, } fn f(rs: R[:], i: i64) { bump(rs[i].v.x); }");
    check_emit(src[..], "  let _h1 ← Hiss.get rs (i)\n  rs := (← Hiss.set rs (i) ({ _h1 with v := { _h1.v with x := _h0 } }))", "element_field_arg_ok", rel);
    // A sub-slice, put back into its array.
    src.clear(); src.append(decls); src.append("fn f(s: S&, lo: i64) { fill(s.buf[lo..lo + 2]); }");
    check_emit(src[..], "  let _h0 ← fill (← Hiss.slice s.buf (lo) (lo + 2))\n  let _h1 ← Hiss.putRange s.buf (lo) (lo + 2) (_h0)\n  s := { s with buf := _h1 }", "subslice_arg_ok", rel);
    src.clear(); src.append(decls); src.append("fn f(b: u8[:]) { fill(b[2..]); }");
    check_emit(src[..], "  b := (← Hiss.putRange b (2) ((Hiss.len b)) (_h0))", "open_bounds_ok", rel);
    src.clear(); src.append(decls); src.append("fn f(b: u8[:]) { fill(b[^2..]); }");
    check_emit(src[..], "  let _h0 ← fill (← Hiss.slice b ((Hiss.len b) - 2) ((Hiss.len b)))", "from_end_bounds_ok", rel);

    // The index resolved where the argument is evaluated: held before a
    // later argument writes it, or where the call writes it back.
    src.clear(); src.append(decls); src.append(more); src.append("fn f(s: S&) { var k: i64 = 0; addn(s.xs[k], bumpi(k)); }");
    check_emit(src[..], "  let _h1 := k\n  let (_h3, _h2) := bumpi (k)\n  k := _h2\n  let _h0 := addn (← Hiss.get s.xs (_h1)) (_h3)", "index_held_before_later_ok", rel);
    src.clear(); src.append(decls); src.append("fn f(xs: i64[:]) { var i: i64 = 0; two(xs[i], i); }");
    check_emit(src[..], "  let _h2 := i\n  let (_h0, _h1) := two (← Hiss.get xs (_h2)) i\n  xs := (← Hiss.set xs (_h2) (_h0))\n  i := _h1", "index_held_for_call_ok", rel);
    // In an expression.
    src.clear(); src.append(decls); src.append("fn inc(v: i64&) -> i64 { v += 1; return v; } fn f(s: S&) -> i64 { if inc(s.a.x) > 3 { return 1; } return 0; }");
    check_emit(src[..], "  let (_h1, _h0) := inc (s.a.x)\n  s := { s with a := { s.a with x := _h0 } }", "expression_arg_ok", rel);
    // Checked before a later argument that may abort.
    src.clear(); src.append(decls); src.append(more); src.append("fn f(xs: i64[:], i: i64, z: i64) { addn(xs[i], div0(6, z)); }");
    check_emit(src[..], "  Hiss.checkIndex xs (i)\n  let _h0 := addn (← Hiss.get xs (i)) (← div0 6 z)", "index_checked_first_ok", rel);
    src.clear(); src.append(more); src.append("fn fill2(d: u8[:], v: u8) { d[0] = v; } fn f(b: u8[:], lo: i64, z: i64) { fill2(b[lo..lo + 2], div0(6, z) as u8); }");
    check_emit(src[..], "  let _ ← Hiss.view b (lo) (lo + 2)\n", "range_checked_first_ok", rel);
    // A view of the array sees what the callee wrote through the sub-slice.
    src.clear(); src.append(decls); src.append("fn f(b: u8[:]) -> u8 { let v = b[0..2]; fill(b[0..1]); return v[0]; }");
    check_emit(src[..], "  let v := (← Hiss.view b (0) (2))\n  let _h0 ← fill (← Hiss.slice b (0) (1))\n  b := (← Hiss.putRange b (0) (1) (_h0))\n  return ((← Hiss.get (v.of b) 0), b)", "view_sees_write_ok", rel);
    // A pure extern writes nothing past what it is given.
    check_emit(
        "struct V { x: i64, } extern pure fn ext_pure(v: i64&) -> i64; fn f(s: V&) -> i64 { return ext_pure(s.x); }",
        "  let (_h1, _h0) := ext_pure (s.x)\n  s := { s with x := _h0 }",
        "pure_extern_arg_ok",
        io,
    );

    // Skipped: arguments that may overlap, one written by the callee; a
    // place given to an extern with effects, which may write past it; a
    // place no write may reach; an index that needs statements; a slice held
    // in a local's field.
    src.clear(); src.append(decls); src.append("fn f(s: S&) { two(s.a.x, s.a.x); }");
    check_skip(src[..], "arguments that may overlap, one written by the callee: s.a.x and s.a.x", "same_place_skip_ok", rel);
    src.clear(); src.append(decls); src.append("fn f(s: S&, i: i64, j: i64) { two(s.xs[i], s.xs[j]); }");
    check_skip(src[..], "arguments that may overlap, one written by the callee: s.xs[i] and s.xs[j]", "two_elements_skip_ok", rel);
    src.clear(); src.append(decls); src.append("fn g(v: V&, k: i64&) { v.x += k; } fn f(s: S&) { g(s.a, s.a.x); }");
    check_skip(src[..], "arguments that may overlap, one written by the callee: s.a and s.a.x", "whole_and_field_skip_ok", rel);
    check_skip(
        "fn xorin(a: u8[:], b: const u8[:]) { a[0] = a[0] ^ b[0]; } fn f(buf: u8[:]) { xorin(buf[0..2], buf[2..4]); }",
        "arguments that may overlap, one written by the callee: buf[0..2] and buf[2..4]",
        "two_ranges_skip_ok",
        rel,
    );
    check_skip("struct V { x: i64, } extern fn ext_set(v: i64&); fn f(s: V&) { ext_set(s.x); }", "element, field or slice passed to extern fn ext_set", "extern_place_skip_ok", io);
    src.clear(); src.append(decls); src.append("fn f(s: const V&) { bump(s.x); }");
    check_skip(src[..], "immutable mutable ref argument", "immutable_place_skip_ok", rel);
    src.clear(); src.append(decls); src.append(more); src.append("fn f(xs: i64[:]) { var k: i64 = 0; bump(xs[bumpi(k)]); }");
    check_skip(src[..], "mutable ref argument with an index that needs statements", "lowered_index_skip_ok", rel);
    src.clear(); src.append(decls); src.append("struct H { s: u8[:], n: i64, } fn f(xs: u8[:]) -> u8 { var h = H { s: xs, n: 0 }; fill(h.s[0..1]); return xs[0]; }");
    check_skip(src[..], "array read after a write through a slice stored in a field or an element: xs", "held_slice_skip_ok", rel);
}

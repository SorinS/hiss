// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: nested_field_ok
// CHECK: nested_compound_ok
// CHECK: compound_index_ok
// CHECK: index_inc_ok
// CHECK: index_div_ok
// CHECK: index_shift_ok
// CHECK: field_index_compound_ok
// CHECK: element_field_ok
// CHECK: element_field_compound_ok
// CHECK: field_element_field_ok
// CHECK: old_read_first_ok
// CHECK: index_held_ok
// CHECK: earlier_index_held_ok
// CHECK: earlier_index_checked_ok
// CHECK: element_of_element_held_ok
// CHECK: element_of_element_checked_ok
// CHECK: element_reread_ok
// CHECK: debug_compound_ok
// CHECK: float_compound_ok
// CHECK: for_ref_path_ok
// CHECK: limited_leaf_ok
// CHECK: keyword_field_ok
// CHECK: copy_compound_ok
// CHECK: ref_binding_path_skip_ok
// CHECK: slice_alias_compound_skip_ok
// CHECK: growable_rhs_skip_ok
// CHECK: growable_compound_skip_ok
// CHECK: global_path_ok
// CHECK: value_param_path_skip_ok
// CHECK: field_slice_path_skip_ok
// CHECK: nested_array_skip_ok

// Place assignments (goose_spec.md §2): a compound assignment to an
// element, and any assignment to a field of a field or of an element.
// Goose resolves the place first, left to right, each index evaluated
// once and checked, reads a compound assignment's old value before the
// right-hand side runs, and writes the place last. hiss writes the new
// value back from the place up to its variable, reading the arrays and
// structs on the way as the right-hand side left them.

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
    let rel = hiss::default_emit_options();
    var dbg = hiss::default_emit_options();
    dbg.debug_mode = true;
    let outer = "struct Inner { v: i32 = 0, } struct Outer { inn: Inner, } ";
    let node = "struct N { p: i64, q: i64, } ";
    let bumpi = "fn bumpi(x: i64&) -> i64 { x = x + 1; return x; } ";
    var src: u8[>..] = [];

    // A field of a field, through a mutable reference, given back to callers.
    src.clear(); src.append(outer); src.append("fn f(o: Outer&) { o.inn.v = 1; }");
    check_emit(src[..], "  o := { o with inn := { o.inn with v := 1 } }\n  return o", "nested_field_ok", rel);
    src.clear(); src.append(outer); src.append("fn f(o: Outer&) { o.inn.v += 2; }");
    check_emit(src[..], "  o := { o with inn := { o.inn with v := o.inn.v + (2) } }", "nested_compound_ok", rel);

    // A compound element assignment: the old value is read first, which
    // checks the index; then the new value written.
    check_emit("fn f(out: u8[>..]&) { out[0] += 1; }", "  let _h0 ← Hiss.get out (0)\n  out := (← Hiss.set out (0) (_h0 + (1)))", "compound_index_ok", rel);
    check_emit("fn f(a: i64[:], i: i64) { a[i]++; }", "  let _h0 ← Hiss.get a (i)\n  a := (← Hiss.set a (i) (_h0 + (1)))", "index_inc_ok", rel);
    check_emit("fn f(a: i64[:], i: i64) { a[i] /= 3; }", "  let _h0 ← Hiss.get a (i)\n  let _h1 ← Hiss.div _h0 (3)\n  a := (← Hiss.set a (i) (_h1))", "index_div_ok", rel);
    check_emit("fn f(a: u32[:], i: i64) { a[i] <<= 3; }", "  a := (← Hiss.set a (i) (Hiss.shl _h0 (3)))", "index_shift_ok", rel);
    check_emit(
        "struct S { h: u32[4], } fn f(s: S&, t: u32) { s.h[1] ^= t; }",
        "  let _h0 ← Hiss.get s.h (1)\n  let _h1 ← Hiss.set s.h (1) (_h0 ^^^ (t))\n  s := { s with h := _h1 }",
        "field_index_compound_ok",
        rel,
    );

    // A field of an element: the element read, updated and written back.
    src.clear(); src.append(node); src.append("fn f(xs: N[:], i: i64) { xs[i].p = 3; }");
    check_emit(src[..], "  let _h0 ← Hiss.get xs (i)\n  xs := (← Hiss.set xs (i) ({ _h0 with p := 3 }))", "element_field_ok", rel);
    src.clear(); src.append(node); src.append("fn f(xs: N[:], i: i64) { xs[i].q -= 1; }");
    check_emit(src[..], "  xs := (← Hiss.set xs (i) ({ _h0 with q := _h0.q - (1) }))", "element_field_compound_ok", rel);
    src.clear(); src.append(node); src.append("struct D { ns: N[4], } fn f(d: D&, n: i64) { d.ns[n].p = 2; }");
    check_emit(
        src[..],
        "  let _h0 ← Hiss.get d.ns (n)\n  let _h1 ← Hiss.set d.ns (n) ({ _h0 with p := 2 })\n  d := { d with ns := _h1 }",
        "field_element_field_ok",
        rel,
    );

    // The old value before a right-hand side that writes the element.
    check_emit(
        "fn setx(xs: i64[:], v: i64) -> i64 { xs[1] = v; return 5; } fn f() -> i64 { var a: i64[3] = [1, 2, 3]; a[1] += setx(a, 100); return a[1]; }",
        "  let _h0 ← Hiss.get a (1)\n  let (_h2, _h1) ← setx (a) (100)\n  a := _h1\n  a := (← Hiss.set a (1) (_h0 + (_h2)))",
        "old_read_first_ok",
        rel,
    );
    // An index held before a right-hand side that writes it.
    src.clear(); src.append(bumpi); src.append("fn f() -> i64 { var a: i64[4] = [1, 2, 3, 4]; var i: i64 = 1; a[i] += bumpi(i); return a[1]; }");
    check_emit(src[..], "  let _h0 := i\n  let _h1 ← Hiss.get a (_h0)", "index_held_ok", rel);
    // An earlier index held before a later one writes it.
    let cells = "struct C { v: i64, } struct R { c: C[2], } ";
    src.clear(); src.append(bumpi); src.append(cells); src.append("fn f(rs: R[:]) { var i: i64 = 0; rs[i].c[bumpi(i)].v = 3; }");
    check_emit(src[..], "  let _h0 := i\n  let (_h2, _h1) := bumpi (i)\n  i := _h1\n  let _h3 ← Hiss.get rs (_h0)", "earlier_index_held_ok", rel);
    // And checked before a later one that may abort.
    src.clear(); src.append(cells); src.append("fn div0(a: i64, b: i64) -> i64 { return a / b; } fn f(rs: R[:], i: i64, z: i64) { rs[i].c[div0(1, z)].v = 5; }");
    check_emit(src[..], "  Hiss.checkIndex rs (i)\n  let _h0 := (← div0 1 z)", "earlier_index_checked_ok", rel);
    // So too an element assignment whose array is reached through an
    // element.
    src.clear(); src.append(bumpi); src.append("struct R { c: i64[2], } fn f(rs: R[:]) { var i: i64 = 0; rs[i].c[bumpi(i)] = 3; }");
    check_emit(src[..], "  let _h0 := i\n  let (_h2, _h1) := bumpi (i)\n  i := _h1\n  let _h3 ← Hiss.get rs (_h0)\n  let _h4 ← Hiss.set _h3.c (_h2) (3)", "element_of_element_held_ok", rel);
    check_emit(
        "struct R { c: i64[2], } fn div0(a: i64, b: i64) -> i64 { return a / b; } fn f(rs: R[:], i: i64, z: i64) { rs[i].c[div0(1, z)] = 5; }",
        "  Hiss.checkIndex rs (i)\n  let _h0 := (← div0 1 z)",
        "element_of_element_checked_ok",
        rel,
    );
    // The element read after a right-hand side that writes the array, so
    // what it wrote in the element stays.
    src.clear(); src.append(node); src.append("fn setq(ns: N[:], i: i64) -> i64 { ns[i].q = 9; return 4; } fn f(ns: N[:]) { ns[1].p = setq(ns, 1); }");
    check_emit(src[..], "  ns := _h0\n  let _h2 ← Hiss.get ns (1)\n  ns := (← Hiss.set ns (1) ({ _h2 with p := _h1 }))", "element_reread_ok", rel);

    // Checked signed operations under --mode debug.
    src.clear(); src.append(outer); src.append("fn f(o: Outer&, a: i32[:], i: i64) { o.inn.v += 2; a[i] += 1; }");
    check_emit(src[..], "  let _h0 ← Hiss.addChecked o.inn.v (2)\n  o := { o with inn := { o.inn with v := _h0 } }\n  let _h1 ← Hiss.get a (i)\n  let _h2 ← Hiss.addChecked _h1 (1)", "debug_compound_ok", dbg);
    check_emit("struct F { v: f64[2], } fn f(g: F&) { g.v[0] /= 2.0; }", "  let _h1 ← Hiss.set g.v (0) (_h0 / (2.0))", "float_compound_ok", rel);
    // A `for &x` binder's field, written back at the end of the iteration.
    check_emit(
        "struct P { x: i64, } struct M { p: P, } fn f(xs: M[:]) { for &n in xs { n.p.x = 1; } }",
        "    n := { n with p := { n.p with x := 1 } }\n    xs := (xs).set! _h0 n",
        "for_ref_path_ok",
        rel,
    );
    // A limited array checked against its capacity.
    check_emit(
        "struct L { tag: u8[..4], } struct W { l: L, } fn f(w: W&, a: u8[..8]) { w.l.tag = a; }",
        "  w := { w with l := { w.l with tag := (← Hiss.toBounded (a) 4) } }",
        "limited_leaf_ok",
        rel,
    );
    check_emit("struct P { end: i64, } struct Q { p: P, } fn f(q: Q&) { q.p.end = 1; }", "  q := { q with p := { q.p with «end» := 1 } }", "keyword_field_ok", rel);
    // A local copy is a variable of its own.
    check_emit(
        "struct S { h: u32[4], } fn f(s: const S&, t: u32) -> u32 { var c = s; c.h[1] ^= t; return c.h[1]; }",
        "  let _h1 ← Hiss.set c.h (1) (_h0 ^^^ (t))\n  c := { c with h := _h1 }",
        "copy_compound_ok",
        rel,
    );

    // Skipped: a write through a reference or slice binding, an array a
    // growing right-hand side writes, a parameter taken by value, a slice
    // held in a local's field, an array of arrays.
    src.clear(); src.append(outer); src.append("fn f(b: Outer&) { let r = &b; r.inn.v = 1; }");
    check_skip(src[..], "-- hiss: skipped f: unsupported write through reference binding r", "write through reference binding r", "ref_binding_path_skip_ok");
    check_skip("fn f(dst: u8[:]) { let s = dst[0..1]; s[0] += 1; }", "-- hiss: skipped f: unsupported field or index assignment", "field or index assignment", "slice_alias_compound_skip_ok");
    check_skip(
        "struct V { v: i64, } fn grow(xs: V[>..]&) -> i64 { xs.push(V { v: 0 }); return 7; } fn f() -> i64 { var xs: V[>..] = []; xs.push(V { v: 1 }); xs[0].v = grow(xs); return xs[0].v; }",
        "-- hiss: skipped f: unsupported view of an array before an operand that writes it: xs",
        "view of an array before an operand that writes it: xs",
        "growable_rhs_skip_ok",
    );
    check_skip(
        "fn grow(xs: i64[>..]&) -> i64 { xs.push(0); return 7; } fn f() -> i64 { var xs: i64[>..] = []; xs.push(1); xs[0] += grow(xs); return xs[0]; }",
        "-- hiss: skipped f: unsupported view of an array before an operand that writes it: xs",
        "view of an array before an operand that writes it: xs",
        "growable_compound_skip_ok",
    );
    // A global hiss threads is a variable of the function (tests/lean/global_state.goose).
    src.clear(); src.append(outer); src.append("var g: Outer = Outer { inn: Inner { v: 0 } }; fn f() { g.inn.v = 1; }");
    check_emit(src[..], "  let mut g := g\n  g := { g with inn := { g.inn with v := 1 } }\n  return g", "global_path_ok", rel);
    src.clear(); src.append(outer); src.append("fn f(o: Outer) { o.inn.v = 1; }");
    check_skip(src[..], "-- hiss: skipped f: unsupported field or index assignment", "field or index assignment", "value_param_path_skip_ok");
    src.clear(); src.append(node); src.append("struct H { s: N[:], n: i64, } fn f(xs: N[:]) -> i64 { var h = H { s: xs, n: 0 }; h.s[0].p = 1; return xs[0].p; }");
    check_skip(
        src[..],
        "-- hiss: skipped f: unsupported array read after a write through a slice stored in a field or an element: xs",
        "array read after a write through a slice stored in a field or an element: xs",
        "field_slice_path_skip_ok",
    );
    check_skip("fn f(m: i64[3][2], i: i64, j: i64) -> i64 { var g = m; g[i][j] += 4; return g[i][j]; }", "-- hiss: skipped f: unsupported field or index assignment", "field or index assignment", "nested_array_skip_ok");
}

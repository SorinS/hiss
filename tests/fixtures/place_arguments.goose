// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: fields 14753223 303245 1301 110002
// CHECK: elements 31315 123000780956 9 230 105606
// CHECK: more 203400645

// Place arguments: a field, an element or a sub-slice of a variable given
// to a mutable parameter (`bump(s.a.x)`, `bump(xs[i])`, `fill(buf[lo..hi])`),
// through locals and mutable references, in statements and expressions.
// Goose binds the parameter to the place, resolved where the argument is
// evaluated (each index and bound once, in order, and checked), and the
// callee writes it there (goose_spec.md §2, §7.2). Translated to
// lean/HissTests/Gen/PlaceArguments.lean.

struct V { x: i64, y: i64 }
struct S { a: V, b: V, xs: i64[4], buf: u8[8] }
struct T { inner: S, n: i64 }
struct R { buf: u8[4], v: V }

fn bump(v: i64&) { v += 1; }
fn two(p: i64&, q: i64&) { p += 10; q += 20; }
fn put(v: V&, n: i64) { v.x = n; v.y = n * 2; }
fn fill(d: u8[:], start: u8) {
    for i in d.len { d[i] = start + i as u8; }
}
fn inc(v: i64&) -> i64 {
    v += 1;
    return v * 100;
}
fn bumpi(x: i64&) -> i64 {
    x += 1;
    return x;
}
fn addn(v: i64&, n: i64) { v += n; }
fn div0(a: i64, b: i64) -> i64 { return a / b; }

fn new_s() -> S {
    return S { a: V { x: 1, y: 2 }, b: V { x: 3, y: 4 }, xs: [10, 20, 30, 40], buf: [0, 0, 0, 0, 0, 0, 0, 0] };
}

fn sum_buf(b: const u8[:]) -> i64 {
    var t: i64 = 0;
    for v in b { t = t * 10 + v; }
    return t;
}

// Fields: of a local, two at once, a field of a field of a field.
fn fields() -> i64 {
    var s = new_s();
    bump(s.a.x);
    two(s.a.y, s.b.x);
    var t = T { inner: new_s(), n: 0 };
    bump(t.inner.b.y);
    put(t.inner.a, 7);
    return s.a.x * 1000 + s.a.y * 100 + s.b.x + t.inner.b.y * 10000 + t.inner.a.x * 100000 + t.inner.a.y * 1000000;
}

// Elements: of an array, of a field, a struct element.
fn elements(i: i64) -> i64 {
    var s = new_s();
    var xs: i64[3] = [1, 2, 3];
    bump(xs[i]);
    bump(s.xs[i + 1]);
    var vs: V[2] = [V { x: 0, y: 0 }, V { x: 0, y: 0 }];
    put(vs[i], 5);
    return xs[i] * 10000 + s.xs[i + 1] * 10 + vs[i].x + vs[i].y * 100;
}

// Sub-slices.
fn slices(lo: i64) -> i64 {
    var s = new_s();
    fill(s.buf[lo..lo + 3], 1);
    var b: u8[6] = [0, 0, 0, 0, 0, 0];
    fill(b[4..], 5);
    fill(b[..2], 7);
    fill(b[^3..^2], 9);
    return sum_buf(s.buf[..]) * 1000000 + sum_buf(b[..]);
}

// Through a mutable reference parameter: given back to the caller.
fn via_ref(s: S&, i: i64) {
    bump(s.a.x);
    bump(s.xs[i]);
    fill(s.buf[1..3], 4);
}

fn via_ref_caller() -> i64 {
    var s = new_s();
    via_ref(s, 2);
    via_ref(s, 2);
    return s.a.x * 100000 + s.xs[2] * 100 + s.buf[1] * 10 + s.buf[2];
}

// An index is resolved where the argument is evaluated: before a later
// argument writes it.
fn index_held() -> i64 {
    var s = new_s();
    var k: i64 = 0;
    addn(s.xs[k], bumpi(k));
    return s.xs[0] * 100 + s.xs[1] * 10 + k;
}

// In an expression, and with a result.
fn in_expr() -> i64 {
    var s = new_s();
    var r: i64 = 0;
    if inc(s.a.x) > 150 { r = 1; }
    let v = inc(s.b.y);
    return r * 100000 + v * 10 + s.a.x + s.b.y * 1000;
}

// The index is checked where the argument is evaluated, before a later
// argument that may abort.
fn abort_order(i: i64, z: i64) -> i64 {
    var xs: i64[3] = [1, 2, 3];
    addn(xs[i], div0(6, z));
    return xs[0] + xs[1] + xs[2];
}

fn slice_abort_order(lo: i64, z: i64) -> i64 {
    var b: u8[4] = [0, 0, 0, 0];
    fill(b[lo..lo + 2], div0(6, z) as u8);
    return sum_buf(b[..]);
}

// Through an element and its fields: an element's field, a sub-slice of
// an element's array.
fn deep_paths(i: i64) -> i64 {
    var rs: R[2] = [R { buf: [0, 0, 0, 0], v: V { x: 0, y: 0 } }, R { buf: [0, 0, 0, 0], v: V { x: 0, y: 0 } }];
    bump(rs[i].v.x);
    fill(rs[i].buf[1..3], 5);
    put(rs[1 - i].v, 3);
    return rs[i].v.x * 100000 + sum_buf(rs[i].buf[..]) * 10 + rs[1 - i].v.y;
}

// A `for &x` binder's field, in a loop condition, in a `return`, and open
// bounds through an element.
fn for_ref(vs: V[:]) {
    for &n in vs { bump(n.x); }
}

fn in_while(v: V&) -> i64 {
    var t: i64 = 0;
    while inc(v.y) < 500 { t += 1; }
    return t;
}

fn in_return(vs: V[:], i: i64) -> i64 {
    return inc(vs[i].x) * 10;
}

fn more_shapes(i: i64) -> i64 {
    var vs: V[2] = [V { x: 1, y: 0 }, V { x: 2, y: 0 }];
    for_ref(vs);
    var w = V { x: 0, y: 1 };
    let t = in_while(w);
    let r = in_return(vs, i);
    var rs: R[2] = [R { buf: [0, 0, 0, 0], v: V { x: 0, y: 0 } }, R { buf: [0, 0, 0, 0], v: V { x: 0, y: 0 } }];
    fill(rs[i].buf[1..], 5);
    fill(rs[1 - i].buf[^2..], 7);
    return vs[0].x * 100000000 + t * 1000000 + r * 100 + sum_buf(rs[i].buf[..]) + sum_buf(rs[1 - i].buf[..]);
}

fn main() {
    print("fields ", fields(), " ", via_ref_caller(), " ", index_held(), " ", in_expr());
    print("elements ", elements(1), " ", slices(2), " ", abort_order(1, 2), " ", slice_abort_order(1, 3), " ", deep_paths(1));
    print("more ", more_shapes(1));
}

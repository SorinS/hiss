// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: addr 4 6 1 5 1 2
// CHECK: lowered 5 8
// CHECK: annotated 6 3 4 6 8 7
// CHECK: written 5 7 2
// CHECK: var 1 8 9
// CHECK: globals true false 1 2 2

// References bound to variables (goose_spec.md §3.8, §4.1): `let r = &c`,
// `let r: const T& = c`. hiss writes such a binding as a copy, which means
// what Goose means while nothing writes the storage it names; translated to
// lean/HissTests/Gen/ReferenceLets.lean. A `let` forbids only assigning
// the variable whole (§4.4, §9.5): a `let` global written through a
// reference is no constant, and a function reading it is skipped.

struct P { x: i64, y: i64 }

fn twice(x: i64) -> i64 { return x * 2; }

// `&x` read as a value is `x`.
fn addr_read() -> i64 {
    var c = 3;
    let r = &c;
    return r + 1;
}

fn addr_arg() -> i64 {
    var c = 3;
    return twice(&c);
}

fn addr_field() -> i64 {
    var p = P { x: 1, y: 2 };
    let r = &p.x;
    return r;
}

fn addr_elem(i: i64) -> i64 {
    var xs: i64[3] = [4, 5, 6];
    let r = &xs[i];
    return r;
}

// A construct choosing a reference gives a copy (Goose warns that the `&` is
// redundant), so the writes after it are not seen.
fn addr_choice(b: bool) -> i64 {
    var x = 1;
    var y = 2;
    let r = if b { &x } else { &y };
    x = 100;
    y = 200;
    return r;
}

// Through an operand that may abort, lowered to statements.
fn addr_lowered(b: bool, i: i64) -> i64 {
    var xs: i64[3] = [4, 5, 6];
    var ys: i64[2] = [7, 8];
    let v = if b { &xs[i] } else { &ys[i] };
    return v;
}

fn annotated_read() -> i64 {
    var c = 2;
    let r: const i64& = c;
    return r * 3;
}

fn annotated_struct() -> i64 {
    var p = P { x: 1, y: 2 };
    let r: const P& = p;
    return r.x + r.y;
}

// Written before the binding, the storage is what the binding names.
fn written_before() -> i64 {
    var c = 0;
    c = 4;
    let r: const i64& = c;
    return r;
}

// Bound again in each iteration, after that iteration's write.
fn per_iteration() -> i64 {
    var c = 0;
    var t = 0;
    for i in 3 {
        c += 1;
        let r: const i64& = c;
        t += r;
    }
    return t;
}

// Written after the block the binding lives in.
fn after_scope(b: bool) -> i64 {
    var c = 1;
    var t = 0;
    if b {
        let r: const i64& = c;
        t = r;
    }
    c = 7;
    return t + c;
}

// Skipped: the storage written while the binding names it, or a write
// through the binding, which a copy would not see or pass on.
fn write_after() -> i64 {
    var c = 0;
    let r: const i64& = c;
    c = 5;
    return r;
}

fn write_through() -> i64 {
    var c = 0;
    let r: i64& = c;
    r = 7;
    return c;
}

fn addr_write_after() -> i64 {
    var c = 0;
    let r = &c;
    c = 2;
    return r;
}

// A `var` reference: `=` writes through it, as `.=` would rebind it.
fn var_param(n: i64) -> i64 {
    var r: i64& = n;
    r = 1;
    return n;
}

fn var_compound(n: i64) -> i64 {
    var r: i64& = n;
    r += 3;
    return n;
}

fn var_field(var p: P) -> i64 {
    var r: P& = p;
    r.x = 9;
    return p.x;
}

let limit = 3;
let count = 0;

// `limit` is never written: a constant.
fn under_limit(n: i64) -> bool { return n < limit; }

// Skipped: `count` is written through `r`, so it is no constant, and a
// function reading it is skipped too.
fn count_up() -> i64 {
    var r: i64& = count;
    r += 1;
    return r;
}

fn read_count() -> i64 { return count; }

fn main() {
    print("addr ", addr_read(), " ", addr_arg(), " ", addr_field(), " ", addr_elem(1), " ", addr_choice(true), " ", addr_choice(false));
    print("lowered ", addr_lowered(true, 1), " ", addr_lowered(false, 1));
    print("annotated ", annotated_read(), " ", annotated_struct(), " ", written_before(), " ", per_iteration(), " ", after_scope(true), " ", after_scope(false));
    print("written ", write_after(), " ", write_through(), " ", addr_write_after());
    print("var ", var_param(5), " ", var_compound(5), " ", var_field(P { x: 1, y: 2 }));
    print("globals ", under_limit(2), " ", under_limit(3), " ", count_up(), " ", count_up(), " ", read_count());
}

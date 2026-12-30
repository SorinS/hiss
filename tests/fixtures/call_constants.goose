// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: origin 10 2
// CHECK: powers 1024 2048 1025
// CHECK: wide -7 evens 2
// CHECK: total 3084 ratio 26

// A global initialized by a call runs it once, before main, after the
// globals declared before it (goose_spec.md §11.1); an initializer that
// aborts ends the program there. hiss declares such a constant as the Lean
// def of the call where each function called is a pure def: it cannot
// abort, does no I/O and reads no global variable. The def comes after the
// function, and before any function naming the constant. Translated to
// lean/HissTests/Gen/CallConstants.lean.

struct Point { x: i64, y: i64 }

fn make_point(x: i64, y: i64) -> Point { return Point { x: x, y: y }; }

const BASE = 10;

// Without a written type: the function's result type, a struct here.
let ORIGIN = make_point(BASE, 2);

fn powers(n: i64) -> i64 {
    var p = 1;
    for _ in n { p = p * 2; }
    return p;
}

// With one, and a constant naming it, which comes after it.
let P10: i64 = powers(10);
let P11: i64 = P10 * 2;

// A function naming a call constant, which another one calls.
fn above(x: i64) -> i64 { return P10 + x; }

let ABOVE = above(1);

// A result the constant's type widens (§6.3).
fn small() -> i32 { return -7; }

let WIDE: i64 = small();

// An array.
fn evens() -> i64[4] { return [0, 2, 4, 6]; }

let EVENS: i64[4] = evens();

fn total() -> i64 { return ORIGIN.x + ORIGIN.y + P11 + ABOVE + WIDE + EVENS[3]; }

// Left out: an initializer that may abort, which skips what names it.
fn ratio(n: i64) -> i64 { return 100 / n; }

let RATIO = ratio(4);

fn use_ratio() -> i64 { return RATIO + 1; }

fn main() {
    print("origin ", ORIGIN.x, " ", ORIGIN.y);
    print("powers ", P10, " ", P11, " ", ABOVE);
    print("wide ", WIDE, " evens ", EVENS[1]);
    print("total ", total(), " ratio ", use_ratio());
}

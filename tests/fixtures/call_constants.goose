// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: origin 10 2
// CHECK: powers 1024 2048 1025
// CHECK: wide -7 evens 2
// CHECK: total 3084 ratio 26
// CHECK: squares 9 49

// A global initialized by a call runs it once, before main, after the
// globals declared before it (goose_spec.md §11.1); an initializer that
// aborts ends the program there, before main. hiss declares such a constant
// as the Lean def of the call where each function called is one it
// translates, with no I/O and no global variable read: the same each run,
// it never aborts, or always does and no function runs. One that may abort
// falls back on the type's default, which no run reads. The def comes after
// the function, and before any function naming the constant. Translated to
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

// Initializers that may abort: a division, a table built by indexing.
fn ratio(n: i64) -> i64 { return 100 / n; }

let RATIO = ratio(4);

fn use_ratio() -> i64 { return RATIO + 1; }

fn make_squares() -> u32[8] {
    var t: u32[8] = [0; 8];
    for i in 8 { t[i] = (i * i) as u32; }
    return t;
}

let SQUARES: u32[8] = make_squares();

fn square(i: i64) -> u32 { return SQUARES[i]; }

fn main() {
    print("origin ", ORIGIN.x, " ", ORIGIN.y);
    print("powers ", P10, " ", P11, " ", ABOVE);
    print("wide ", WIDE, " evens ", EVENS[1]);
    print("total ", total(), " ratio ", use_ratio());
    print("squares ", square(3), " ", square(7));
}

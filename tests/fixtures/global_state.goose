// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: counters 12 1 6 2 403 11 1
// CHECK: places 7 304 30 120 2
// CHECK: flow 4 10055 -12 2019 10 -1 3
// CHECK: kinds true 4 2 170

// Global mutable variables (goose_spec.md §11.1): `var` globals that
// functions read and write, in their own bodies and through the functions
// they call. hiss threads each global through the functions that use it:
// a parameter after their own, given back after their results where they
// write it. Translated to lean/HissTests/Gen/GlobalState.lean, where each
// global's initial value is a `def` (`counter'init`).

struct Pt { x: i64, y: i64 }
enum Mode { Off, On, Auto }

var counter = 0;
var calls: i64 = 0;
var total: i64 = 0;
var gp = Pt { x: 1, y: 2 };
var mode = Mode.Off;
var fast = true;
var small: u8 = 250;
var unset: i64;

// Every global but `fast`, which nothing writes, back at its initial value.
fn reset_all() {
    counter = 0;
    calls = 0;
    total = 0;
    gp = Pt { x: 1, y: 2 };
    mode = Mode.Off;
    small = 250;
    unset = 0;
}

fn bump() -> i64 {
    counter += 1;
    return counter;
}
fn peek() -> i64 { return counter; }
fn tick() -> i64 {
    calls += 1;
    return calls;
}

// Reads and writes of a scalar, through calls; an operand read before a
// call that writes the global (goose_spec.md §2).
fn twice() -> i64 {
    let a = bump();
    let b = bump();
    return a * 10 + b;
}
fn assign_self() -> i64 {
    counter = bump();
    return counter;
}
fn compound_self() -> i64 {
    counter = 5;
    counter += bump();
    return counter;
}
fn read_then_write() -> i64 { return counter + bump(); }
fn call_then_write() -> i64 { return peek() + bump() * 100; }
fn counters() -> i64 {
    reset_all();
    var h = twice();
    h = h * 1000 + assign_self();
    h = h * 1000 + compound_self();
    counter = 0;
    h = h * 1000 + read_then_write();
    h = h * 1000 + call_then_write();
    return h;
}

// A struct's fields, written in place and through a mutable parameter; a
// global given by `const` reference to a function that only reads it.
fn bump_ref(r: i64&) { r += 10; }
fn move_pt(dx: i64) {
    gp.x += dx;
    gp.y = gp.y * 2;
}
fn field_dest() -> i64 {
    gp.x = tick() + gp.x * 10;
    return gp.x;
}
fn through_ref() -> i64 {
    bump_ref(gp.y);
    return gp.y;
}
fn sum_ref(p: const Pt&) -> i64 { return p.x * 100 + gp.y; }
fn places() -> i64 {
    reset_all();
    move_pt(5);
    var h = gp.x * 100 + gp.y;
    h = h * 1000 + field_dest();
    h = h * 1000 + through_ref();
    h = h * 10000 + sum_ref(gp);
    return h;
}

// Loops, a guard, a `defer`, recursion, several results.
fn add(n: i64) -> bool {
    total += n;
    return total < 50;
}
fn while_cond() -> i64 {
    var n = 0;
    while tick() < 5 { n += 1; }
    return n;
}
fn counted_break(lim: i64) -> i64 {
    var i = 0;
    while i < lim {
        if !add(i) { break; }
        i += 1;
    }
    return i * 1000 + total;
}
fn counted_return(lim: i64) -> i64 {
    var i = 0;
    while i < lim {
        if tick() > 12 { return -i; }
        i += 1;
    }
    return calls;
}
recursive fn rec_add(n: i64) -> i64 {
    if n <= 0 { return total; }
    total += n;
    return rec_add(n - 1);
}
fn guarded(x: i64) -> i64 {
    guard add(x) else { return -1; }
    return total;
}
fn deferred() -> i64 {
    defer { calls += 100; }
    return calls;
}
fn two() -> i64, bool {
    calls += 1;
    return calls, calls > 3;
}
fn use_two() -> i64 {
    let a, b = two();
    return if b { a } else { -a };
}
fn flow() -> i64 {
    reset_all();
    var h = while_cond();
    h = h * 100000 + counted_break(20);
    h = h * 100 + counted_return(100) + 50;
    total = 0;
    h = h * 100 + rec_add(3);
    h = h * 100 + guarded(10) + 1;
    h = h * 100 + guarded(60) + 1;
    h = h * 1000 + deferred();
    h = h * 1000 + use_two() + 500;
    return h;
}

// A global only read is a parameter, given nothing back; a default that
// names a global is evaluated at the call (goose_spec.md §7.1); a global
// without an initializer starts at its type's default value.
fn set_mode(m: Mode) { mode = m; }
fn mode_num() -> i64 { return match mode { Off => 0, On => 1, Auto => 2 }; }
fn use_fast() -> bool { return fast; }
fn wrap() -> u8 {
    small += 10;
    return small;
}
fn with_default(n: i64 = calls) -> i64 { return n + 1; }
fn unset_plus(n: i64) -> i64 { return unset + n; }
fn kinds() -> i64 {
    reset_all();
    var h = mode_num();
    set_mode(Mode.Auto);
    h = h * 10 + mode_num();
    if use_fast() { h = h * 10 + 1; } else { h = h * 10; }
    h = h * 1000 + wrap();
    calls = 6;
    h = h * 100 + with_default();
    h = h * 100 + unset_plus(5);
    return h;
}

fn main() {
    print("counters ", counters(), " ", counter);
    print("places ", places(), " ", gp.x, " ", gp.y, " ", calls);
    print("flow ", flow(), " ", calls, " ", total);
    print("kinds ", kinds(), " ", small, " ", mode_num());
}

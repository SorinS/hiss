// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: summed 15 11 24 115 150
// CHECK: found 3 true -1 false
// CHECK: built 6 15055 225 12
// CHECK: captured 50 14 603 152
// CHECK: gated 503 0 13 4

// Calls that pass a generic function a block or a named function as a
// function value (goose_spec.md §7.6). hiss lifts a block into a function
// of the caller's module, whose parameters are the block's and then the
// caller's variables it names, and instantiates the generic function for
// the call, each `F(...)` calling the lifted function. A variable the block
// writes (`sum`, a field of `acc`) is passed by reference and threaded back;
// one only read is passed by value where nothing can write it (`scale`, a
// parameter). The block runs as often, and in the order, that its function
// calls it: in a loop, in a `while` condition, after `&&`. A block's value
// is the lifted function's result; one its call drops still runs. A block's
// parameter hides the caller's variable of its name; an untyped parameter
// takes a non-fixed variable by reference (`o`, the function's own buffer);
// one with no `=>` and one argument is `it`. A named function is called by
// name. Translated to lean/HissTests/Gen/BlockArguments.lean.

struct Acc { n: i64, hits: i64 }

fn each<F>(xs: const i64[:]) {
    for x in xs { F(x); }
}

fn apply<F>(x: i64) -> i64 { return F(x) + 1; }

fn apply2<F>(x: i64) -> i64 { return F(x) * 3; }

fn combine<G, F>(x: i64) -> i64 { return F(G(x)); }

fn first_where<F>(xs: const i64[:]) -> i64 {
    var i: i64 = 0;
    while i < xs.len && !F(xs[i]) { i += 1; }
    return if i < xs.len { i } else { -1 };
}

fn all_ok<F>(xs: const i64[:]) -> bool {
    for x in xs {
        if !F(x) { return false; }
    }
    return true;
}

fn build<F>(n: i64) -> i64 {
    var out: u8[>..] = [];
    for i in n { F(out); }
    return out.len;
}

fn pairs<F>(xs: const i64[:]) {
    var i: i64 = 0;
    while i + 1 < xs.len {
        F(xs[i], xs[i + 1]);
        i += 2;
    }
}

fn walk<F>(n: i64) {
    var c: i64 = 0;
    loop {
        let down = F(c, true);
        if !down || c >= n { return; }
        F(c, false);
        c += 1;
    }
}

fn each_over<F>(xs: const i64[:], limit: i64 = 2) {
    for x in xs {
        if x > limit { F(x); }
    }
}

fn double(v: i64) -> i64 { return v * 2; }

fn total(xs: const i64[:]) -> i64 {
    var sum: i64 = 0;
    each(xs) { c => sum += c; };
    return sum;
}

fn twice(x: i64) -> i64 { return apply(x) { y => y * 2 }; }

fn named(x: i64) -> i64 { return apply2(x, double); }

fn both(x: i64) -> i64 { return combine(x, double) { v => v + 1 }; }

fn shadow(xs: const i64[:]) -> i64 {
    let c: i64 = 100;
    var sum: i64 = 0;
    each(xs) { c => sum += c; };
    return sum + c;
}

fn implicit(xs: const i64[:]) -> i64 {
    var sum: i64 = 0;
    each(xs) { sum += it * 10; };
    return sum;
}

fn find_big(xs: const i64[:], lim: i64) -> i64 { return first_where(xs) { v => v > lim }; }

fn positives(xs: const i64[:]) -> bool { return all_ok(xs) { v => v > 0 }; }

fn made(n: i64) -> i64 { return build(n) { o => o.push(7); o.push(8); }; }

fn two_sites(xs: const i64[:]) -> i64 {
    var a: i64 = 0;
    var b: i64 = 0;
    each(xs) { v => a += v; };
    each(xs) { v => b += v * v; };
    return a * 1000 + b;
}

fn nested(xs: const i64[:]) -> i64 {
    var sum: i64 = 0;
    each(xs) { a =>
        each(xs) { b => sum += a * b; };
    };
    return sum;
}

fn over(xs: const i64[:]) -> i64 {
    var n: i64 = 0;
    each_over(xs) { v => n += v; };
    return n;
}

fn scaled(xs: const i64[:], k: i64) -> i64 {
    let scale: i64 = 3;
    var sum: i64 = 0;
    each(xs) { v => sum += v * scale + k; };
    return sum;
}

fn typed(xs: const i64[:]) -> i64 {
    var s: i64 = 0;
    pairs(xs) { a: i64, b: i64 => s += a * b; };
    return s;
}

fn walked(n: i64) -> i64 {
    var ins:  i64 = 0;
    var outs: i64 = 0;
    walk(n) { c, entering =>
        if entering { ins += c; } else { outs += 1; }
        true
    };
    return ins * 100 + outs;
}

fn counted(xs: const i64[:]) -> i64 {
    var acc = Acc { n: 0, hits: 0 };
    each(xs) { v =>
        acc.n += v;
        if v % 2 == 0 { acc.hits++; }
    };
    return acc.n * 10 + acc.hits;
}

fn gated(xs: const i64[:], gate: bool) -> i64 {
    var calls: i64 = 0;
    var hits:  i64 = 0;
    for x in xs {
        let ok = gate && apply(x) { y => calls += 1; y } > 3;
        if ok { hits += 1; }
    }
    return calls * 100 + hits;
}

fn main() {
    let xs:  i64[5] = [1, 2, 3, 4, 5];
    let neg: i64[2] = [3, -1];
    print("summed ", total(xs), " ", twice(5), " ", named(4), " ", shadow(xs), " ", implicit(xs));
    print("found ", find_big(xs, 3), " ", positives(xs), " ", find_big(xs, 9), " ", positives(neg));
    print("built ", made(3), " ", two_sites(xs), " ", nested(xs), " ", over(xs));
    print("captured ", scaled(xs, 1), " ", typed(xs), " ", walked(3), " ", counted(xs));
    print("gated ", gated(xs, true), " ", gated(xs, false), " ", both(6), " ", find_big(neg, 0) + 4);
}

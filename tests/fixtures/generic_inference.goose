// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: added 44 44 300
// CHECK: tagged 4 0 1 2
// CHECK: picked 2 1 4 1 4
// CHECK: summed 3705032705 9
// CHECK: keyed 14 6
// CHECK: bumped 8
// CHECK: grown 3
// CHECK: lengths 4 2
// CHECK: doubled 144 400
// CHECK: nested 44

// Calls of generic functions that write no type arguments: goose infers
// them from the arguments (goose_spec.md §7.1, §7.7), and hiss instantiates
// the function as goose does. A typed argument binds a type parameter and a
// literal adapts to it, whichever comes first (`add(200, x)` with `x: u8` is
// the u8 instance, which wraps). A concrete overload an argument meets
// exactly is chosen over a generic one, and a generic one that meets the
// call exactly over a concrete one that widens or converts; a reference
// meets a value parameter exactly, as what it refers to, and storage of
// another size no reference parameter takes. A whole array passed to
// `T[:]` binds T to its element; a struct to `const K&` binds K to the
// struct; a reference to a bare T binds T to the reference, so the instance
// writes through it; a limited array stays limited (its fifth push aborts);
// `u8[4]` and `u8[..4]`, whose names mangle alike, are two instances. An
// untyped parameter takes its argument's type, and an instance's own calls
// are inferred in turn. Translated to lean/HissTests/Gen/GenericInference.lean.

struct Key { k: i64 }

fn add<T>(a: T, b: T) -> T { return a + b; }

fn add_u8(x: u8) -> u8 { return add(200, x); }
fn add_u8_rev(x: u8) -> u8 { return add(x, 200); }
fn add_i64(x: i64) -> i64 { return add(x, 200); }

fn tag<T>(x: T) -> i64 { return 0; }
fn tag(x: u64[4]) -> i64 { return 4; }

fn tag_four() -> i64 { let w: u64[4] = [1, 2, 3, 4]; return tag(w); }
fn tag_six() -> i64 { let w: u64[6] = [0; 6]; return tag(w); }

fn widest<T>(a: T) -> i64 { return 1; }
fn widest(a: u32) -> i64 { return 2; }

fn widest_u16(x: u16) -> i64 { return widest(x); }
fn widest_u32(x: u32) -> i64 { return widest(x); }

fn g<K>(k: const K&) -> i64 { return 1; }
fn g(k: Key) -> i64 { return 2; }

fn g_ref(r: Key&) -> i64 { return g(r); }

fn half<T>(a: T) -> i64 { return 1; }
fn half(a: f64) -> i64 { return 2; }

fn half_f32(x: f32) -> i64 { return half(x); }

fn fx<T>(r: T&, a: const T&) -> i64 { return 1; }
fn fx(r: u64[4]&, a: const u64[4]&) -> i64 { return 4; }

fn fx_four() -> i64 {
    var r: u64[4] = [0; 4];
    let a: u64[4] = [1; 4];
    return fx(r, a);
}

fn fx_six() -> i64 {
    var r: u64[6] = [0; 6];
    let a: u64[6] = [1; 6];
    return fx(r, a);
}

fn fx_through(r: u64[4]&, a: const u64[4]&) -> i64 { return fx(r, a); }

fn sum_all<T>(xs: const T[:]) -> T {
    var s: T = 0;
    for x in xs { s += x; }
    return s;
}

fn sum_u32() -> u32 { let a: u32[3] = [4000000000, 4000000000, 1]; return sum_all(a); }
fn sum_bytes(xs: const u8[:]) -> u8 { return sum_all(xs); }

fn key_twice<K>(k: const K&) -> i64 { return k.k * 2; }

fn keyed(n: i64) -> i64 { let key = Key { k: n }; return key_twice(key); }
fn keyed_ref(key: const Key&) -> i64 { return key_twice(key); }

fn bump<T>(x: T) { x.k += 1; }

fn bump_ref(r: Key&) { bump(r); }
fn bumped(n: i64) -> i64 { var key = Key { k: n }; bump_ref(key); return key.k; }

fn put<A>(dst: A&, v: u8) { dst.push(v); }

fn grown(n: i64) -> i64 {
    var b: u8[..4] = [];
    for i in n { put(b, 9); }
    return b.len;
}

fn len_of<A>(a: A) -> i64 { return a.len; }

fn len_fixed() -> i64 { let a: u8[4] = [1, 2, 3, 4]; return len_of(a); }
fn len_bounded() -> i64 { var b: u8[..4] = [1, 2]; return len_of(b); }

fn doubled(x) -> i64 { let y = x + x; return y as i64; }

fn doubled_u8(x: u8) -> i64 { return doubled(x); }
fn doubled_i64(x: i64) -> i64 { return doubled(x); }

fn inner<T>(a: T, b: T) -> T { return a + b; }
fn outer<T>(a: T) -> T { return inner(a, 200); }

fn nested(x: u8) -> u8 { return outer(x); }

fn main() {
    print("added ", add_u8(100), " ", add_u8_rev(100), " ", add_i64(100));
    print("tagged ", tag_four(), " ", tag_six(), " ", widest_u16(1), " ", widest_u32(1));
    var key = Key { k: 1 };
    let h: f32 = 0.5;
    var r4: u64[4] = [0; 4];
    let a4: u64[4] = [1; 4];
    print("picked ", g_ref(key), " ", half_f32(h), " ", fx_four(), " ", fx_six(), " ", fx_through(r4, a4));
    let two: u8[2] = [4, 5];
    print("summed ", sum_u32(), " ", sum_bytes(two));
    let k3 = Key { k: 3 };
    print("keyed ", keyed(7), " ", keyed_ref(k3));
    print("bumped ", bumped(7));
    print("grown ", grown(3));
    print("lengths ", len_fixed(), " ", len_bounded());
    print("doubled ", doubled_u8(200), " ", doubled_i64(200));
    print("nested ", nested(100));
}

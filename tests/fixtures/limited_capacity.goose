// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: room 5 put true 2 false 0
// CHECK: config true 2 false 0
// CHECK: caps 1604 53
// CHECK: generic 3 -1
// CHECK: over true false

// `.cap` of a limited array of static capacity, `T[..k]`, is k (goose_spec.md
// §3.3): hiss writes it where the receiver is a variable or a field of one,
// whose evaluation has no effect. A `T[..]`'s capacity is chosen where it is
// built, which its type does not give; growable arrays and slices have no
// `.cap`. Translated to lean/HissTests/Gen/LimitedCapacity.lean.

const NAME_MAX = 16;

struct Cfg { user: u8[..255], tags: i64[..4], name: u8[..NAME_MAX] }

// A parameter: the room left.
fn room(b: u8[..8]) -> i64 { return b.cap - b.len; }

// Fits or not, as gslib's put_limited does.
fn put(out: u8[..3]&, s: const u8[:]) -> bool {
    out.clear();
    if s.len > out.cap { return false; }
    out.append(s);
    return true;
}

// A field, as goose-crypto's ssh client_config checks its names.
fn config(user: const u8[:]) -> Cfg, bool {
    var c = Cfg { user: [], tags: [], name: [] };
    if user.len > c.user.cap { return c, false; }
    c.user.append(user);
    return c, true;
}

// A capacity a named constant gives, and one of an array of i64.
fn caps() -> i64 {
    let c = Cfg { user: [], tags: [], name: [] };
    return c.name.cap * 100 + c.tags.cap + c.user.len;
}

// A local.
fn local_cap() -> i64 {
    var b: u8[..5] = [1, 2];
    b.push(3);
    return b.cap * 10 + b.len;
}

// A u64 against a `.cap`: unsigned, the capacity converted (§6.1).
fn over(x: u64, b: u8[..8]) -> bool { return x > b.cap || b.len > 8; }

// A generic function's instance at a limited array.
fn put_any<A>(out: A&, s: const u8[:]) -> bool {
    out.clear();
    if s.len > out.cap { return false; }
    out.append(s);
    return true;
}

fn put_generic(s: const u8[:]) -> i64 {
    var b: u8[..4] = [];
    let ok = put_any(b, s);
    return if ok { b.len } else { -1 };
}

fn main() {
    let b: u8[..8] = [1, 2, 3];
    var o: u8[..3] = [];
    let p1 = put(o, "ab");
    let n1 = o.len;
    let p2 = put(o, "abcd");
    print("room ", room(b), " put ", p1, " ", n1, " ", p2, " ", o.len);
    var long: u8[>..] = [];
    for i in 300 { long.push('a'); }
    let c1, ok1 = config("me");
    let c2, ok2 = config(long[..]);
    print("config ", ok1, " ", c1.user.len, " ", ok2, " ", c2.user.len);
    print("caps ", caps(), " ", local_cap());
    print("generic ", put_generic("abc"), " ", put_generic("abcde"));
    let big = (0 - 1) as! u64;
    print("over ", over(big, b), " ", over(3, b));
}

// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: nested 10329 78 20340
// CHECK: compound 2693 24919 368 2 5312
// CHECK: elements 1121 2232
// CHECK: order 7 1232 5 2 49 57
// CHECK: more 304 11124 79 5 5

// Place assignments: a compound assignment to an element (`a[i] += v`,
// `s.h[i]++`), and any assignment to a field of a field or of an element
// (`s.a.b = v`, `xs[i].f += v`), through locals, mutable references and
// `for &x` binders. Goose resolves the place before the right-hand side
// runs, left to right, each index evaluated once and checked; a compound
// assignment reads the old value then; the place is written last
// (goose_spec.md §2). Translated to lean/HissTests/Gen/PlaceAssignments.lean.

struct Pt { x: i64, y: i64 }
struct Box { lo: Pt, hi: Pt, n: i64 }
struct Node { parent: i64, next: i64, depth: u8 }
struct Doc { nodes: Node[4], count: i64, h: u32[4] }
struct Tree { doc: Doc, tag: i64 }
struct Freq { lit: u32[8], total: i64 }
struct Row { c: i64[2] }
struct W2 { rows: Row[2] }

// Nested field paths.
fn nested_set() -> i64 {
    var b = Box { lo: Pt { x: 1, y: 2 }, hi: Pt { x: 3, y: 4 }, n: 0 };
    b.lo.x = 10;
    b.hi.y += 5;
    b.lo.y++;
    b.hi.x -= 1;
    return b.lo.x * 1000 + b.lo.y * 100 + b.hi.x * 10 + b.hi.y;
}

fn nested_ref(b: Box&, v: i64) {
    b.lo.x = v;
    b.hi.y *= 2;
}

fn nested_ref_caller() -> i64 {
    var b = Box { lo: Pt { x: 1, y: 2 }, hi: Pt { x: 3, y: 4 }, n: 0 };
    nested_ref(b, 7);
    return b.lo.x * 10 + b.hi.y;
}

fn new_doc() -> Doc {
    let z = Node { parent: -1, next: -1, depth: 0 };
    return Doc { nodes: [z, z, z, z], count: 0, h: [1, 2, 3, 4] };
}

fn deep(t: Tree&) {
    t.doc.count += 1;
    t.doc.h[2] ^= 0xff;
    t.doc.nodes[1].parent = 3;
    t.doc.nodes[2].depth++;
    t.doc.nodes[2].depth += 4;
}

fn deep_caller() -> i64 {
    var t = Tree { doc: new_doc(), tag: 5 };
    deep(t);
    deep(t);
    return t.doc.count * 10000 + (t.doc.h[2] as i64) * 100 + t.doc.nodes[1].parent * 10 + t.doc.nodes[2].depth;
}

// Compound element assignments.
fn idx_compound(i: i64, v: i64) -> i64 {
    var a: i64[4] = [1, 2, 3, 4];
    a[i] += v;
    a[i + 1] *= 3;
    a[0]++;
    a[3]--;
    a[i] -= 1;
    return a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3];
}

fn idx_bits(q: u32[:], j: i64, t: u32) {
    q[j] ^= t;
    q[j + 1] |= t << 4;
    q[0] &= 0xf0f0;
    q[1] <<= 3;
    q[2] >>= 1;
}

fn idx_bits_caller() -> u32 {
    var q: u32[4] = [0xffff, 0x1234, 0x10, 7];
    idx_bits(q, 1, 0x0f);
    return q[0] ^ q[1] ^ q[2] ^ q[3];
}

fn idx_div(i: i64, z: i64) -> i64 {
    var a: i64[3] = [100, 200, 300];
    a[i] /= z;
    a[0] %= 7;
    return a[0] + a[1] + a[2];
}

fn idx_wrap() -> u8 {
    var b: u8[2] = [250, 3];
    b[0] += 10;
    b[1] -= 5;
    return b[0] + b[1];
}

fn count_lits(f: Freq&, xs: const u8[:]) {
    for c in xs {
        f.lit[c & 7]++;
        f.total += 1;
    }
}

fn count_lits_caller() -> i64 {
    var f = Freq { lit: [0, 0, 0, 0, 0, 0, 0, 0], total: 0 };
    count_lits(f, "hello, world");
    return (f.lit[4] as i64) * 1000 + (f.lit[7] as i64) * 100 + f.total;
}

// Fields of elements.
fn link(nodes: Node[:], i: i64, p: i64) {
    nodes[i].parent = p;
    nodes[i].depth += 1;
    if p >= 0 { nodes[p].next = i; }
}

fn link_caller() -> i64 {
    var ns: Node[3] = [Node { parent: -1, next: -1, depth: 0 }, Node { parent: -1, next: -1, depth: 0 }, Node { parent: -1, next: -1, depth: 0 }];
    link(ns, 1, 0);
    link(ns, 2, 1);
    return ns[0].next * 100 + ns[1].next * 10 + ns[2].parent + (ns[2].depth as i64) * 1000;
}

fn doc_link(d: Doc&, n: i64, parent: i64) {
    d.nodes[n].parent = parent;
    d.nodes[n].next = -1;
    d.count++;
    d.nodes[parent].next = n;
}

fn doc_link_caller() -> i64 {
    var d = new_doc();
    doc_link(d, 2, 0);
    doc_link(d, 3, 2);
    return d.count * 1000 + d.nodes[0].next * 100 + d.nodes[2].next * 10 + d.nodes[3].parent;
}

// Goose resolves the destination, then reads the old value, then runs
// the right-hand side.
fn setx(xs: i64[:], v: i64) -> i64 {
    xs[1] = v;
    return 5;
}

fn old_first() -> i64 {
    var a: i64[3] = [1, 2, 3];
    a[1] += setx(a, 100);
    return a[1];
}

fn bump(x: i64&) -> i64 {
    x += 1;
    return 10;
}

fn index_held() -> i64 {
    var a: i64[4] = [1, 2, 3, 4];
    var i: i64    = 1;
    a[i] += bump(i);
    return a[1] * 100 + a[2] * 10 + i;
}

fn div0(a: i64, b: i64) -> i64 { return a / b; }

fn abort_order(i: i64, z: i64) -> i64 {
    var a: i64[3] = [1, 2, 3];
    a[i] += div0(6, z);
    return a[i];
}

fn elem_abort_order(i: i64, z: i64) -> i64 {
    var ns: Node[2] = [Node { parent: 0, next: 0, depth: 0 }, Node { parent: 0, next: 0, depth: 0 }];
    ns[i].parent = div0(6, z);
    return ns[i].parent;
}

fn set_next(ns: Node[:], i: i64) -> i64 {
    ns[i].next = 9;
    return 4;
}

fn elem_rhs_writes_other() -> i64 {
    var ns: Node[2] = [Node { parent: 1, next: 1, depth: 0 }, Node { parent: 1, next: 1, depth: 0 }];
    ns[1].parent = set_next(ns, 1);
    return ns[1].parent * 10 + ns[1].next;
}

fn set_parent(ns: Node[:], i: i64) -> i64 {
    ns[i].parent = 50;
    ns[i].next = 7;
    return 4;
}

fn elem_compound_rhs_writes() -> i64 {
    var ns: Node[2] = [Node { parent: 1, next: 1, depth: 0 }, Node { parent: 1, next: 1, depth: 0 }];
    ns[1].parent += set_parent(ns, 1);
    return ns[1].parent * 10 + ns[1].next;
}

// An earlier index is read before a later one writes it.
fn bumpi(x: i64&) -> i64 {
    x += 1;
    return x;
}

fn later_index() -> i64 {
    var ns: Node[2] = [Node { parent: 0, next: 0, depth: 0 }, Node { parent: 0, next: 0, depth: 0 }];
    var w:  W2      = W2 { rows: [Row { c: [0, 0] }, Row { c: [0, 0] }] };
    var i:  i64     = 0;
    w.rows[i].c[bumpi(i)] = 3;
    ns[i].parent = 4;
    return w.rows[0].c[1] * 100 + w.rows[1].c[1] * 10 + ns[1].parent;
}

// A `for &x` loop writes its element back.
fn for_ref(ns: Node[:]) {
    for &n in ns {
        n.parent += 10;
        n.depth++;
    }
}

fn for_ref_caller() -> i64 {
    var ns: Node[2] = [Node { parent: 1, next: 0, depth: 0 }, Node { parent: 2, next: 0, depth: 3 }];
    for_ref(ns);
    return ns[0].parent * 1000 + ns[1].parent * 10 + ns[1].depth;
}

// The right-hand side writes the variable: the old value is read first,
// and what it wrote elsewhere stays.
fn setw(w: Freq&) -> u32 {
    w.lit[1] = 100;
    w.total = 9;
    return 5;
}

fn field_rhs_writes() -> i64 {
    var w = Freq { lit: [1, 2, 3, 4, 5, 6, 7, 8], total: 0 };
    w.lit[1] += setw(w);
    return (w.lit[1] as i64) * 10 + w.total;
}

// An earlier index is checked before a later one that may abort.
fn two_index_set(i: i64, z: i64) -> i64 {
    var rows: Row[2] = [Row { c: [0, 0] }, Row { c: [0, 0] }];
    rows[i].c[div0(1, z)] = 5;
    return rows[0].c[1];
}

fn two_index_add(i: i64, z: i64) -> i64 {
    var rows: Row[2] = [Row { c: [0, 0] }, Row { c: [0, 0] }];
    rows[i].c[div0(1, z)] += 5;
    return rows[0].c[1];
}

fn main() {
    print("nested ", nested_set(), " ", nested_ref_caller(), " ", deep_caller());
    print("compound ", idx_compound(1, 5), " ", idx_bits_caller(), " ", idx_div(1, 3), " ", idx_wrap(), " ", count_lits_caller());
    print("elements ", link_caller(), " ", doc_link_caller());
    print("order ", old_first(), " ", index_held(), " ", abort_order(1, 2), " ", elem_abort_order(1, 3), " ", elem_rhs_writes_other(), " ", elem_compound_rhs_writes());
    print("more ", later_index(), " ", for_ref_caller(), " ", field_rhs_writes(), " ", two_index_set(0, 1), " ", two_index_add(0, 1));
}

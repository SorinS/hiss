// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: sibling_type_ok
// CHECK: qualified_type_ok
// CHECK: chained_types_ok
// CHECK: loaded_imports_ok
// CHECK: ambiguous_skip_ok
// CHECK: program_skip_ok
// CHECK: excluded_dir_skip_ok
// CHECK: sidecar_dir_skip_ok
// CHECK: std_type_skip_ok
// CHECK: no_follow_skip_ok

// A name resolves over every file a program loads (goose_spec.md §11.1): a
// file naming a type that no file it imports declares compiles only in a
// program that loads the declaration otherwise. Following imports, hiss
// reads it where exactly one file of the package declares it, as goose
// resolves the name, and that file is no program; not where several do, a
// file the sidecar excludes or a directory with a sidecar of its own holds
// it, or the standard library may give the name.

import std;
import os;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub { return true; }
    }
    return false;
}

fn require_sub(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if !has_sub(out, needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn require_not_sub(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if has_sub(out, needle) {
        print(label, " unexpectedly contained: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn parent_dir(path: const u8[:], out: u8[>..]&) {
    out.clear();
    var last: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' { last = i; }
    }
    if last >= 0 {
        out.append(path[..last]);
    } else {
        out.append(".");
    }
}

fn join2(a: const u8[:], b: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(a);
    out.append("/");
    out.append(b);
}

fn put(dir: const u8[:], name: const u8[:], text: const u8[:]) {
    var p: u8[>..] = [];
    join2(dir, name, p);
    assert(write_file(p[..], text));
}

fn sub_dir(base: const u8[:], name: const u8[:], out: u8[>..]&) {
    join2(base, name, out);
    assert(make_dir(out[..]));
}

fn set_bounded<B>(dst: B&, src: const u8[:]) {
    dst.clear();
    for b in src {
        assert(dst.len < dst.cap);
        dst.push(b);
    }
}

// Translates `<root>/a.goose`, following imports or not, the package's root
// given.
fn run_case(root: const u8[:], follow: bool, out: u8[>..]&) {
    var opts = hiss::default_emit_options();
    opts.follow_imports = follow;
    set_bounded(opts.root_dir, root);
    var p:     u8[>..] = [];
    var diags: u8[>..] = [];
    join2(root, "a.goose", p);
    let _, _ = hiss::lean_of_file_opts(p[..], opts, out, diags);
}

let A_SRC: const u8[:] = "namespace pk;\nstruct W { s: S, n: i64 }\nfn wsum(w: W) -> i64 { return w.s.v + w.n; }\n";
let S_SRC: const u8[:] = "namespace pk;\nstruct S { v: i64 }\n";

fn main() {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); }
    else { pfx.append("."); }
    var base: u8[>..] = [];
    parent_dir(pfx[..], base);
    var top: u8[>..] = [];
    sub_dir(base[..], "import_closure", top);
    var root: u8[>..] = [];
    var dir:  u8[>..] = [];
    var out:  u8[>..] = [];

    // A sibling declares the type of a field: it is read, the struct and the
    // function translated.
    sub_dir(top[..], "pk1", root);
    put(root[..], "a.goose", A_SRC);
    put(root[..], "b.goose", S_SRC);
    run_case(root[..], true, out);
    require_sub(out[..], "structure S where", "sibling_type_ok");
    require_sub(out[..], "def wsum (w : W) : Int64", "sibling_type_ok");
    print("sibling_type_ok");

    // A qualified name, in its namespace.
    sub_dir(top[..], "pk2", root);
    put(root[..], "a.goose", "namespace pk;\nstruct W { t: other::T }\nfn wsum(w: W) -> i64 { return w.t.v; }\n");
    put(root[..], "c.goose", "namespace other;\nstruct T { v: i64 }\n");
    run_case(root[..], true, out);
    require_sub(out[..], "def wsum (w : W) : Int64", "qualified_type_ok");
    print("qualified_type_ok");

    // What the file read names in turn.
    sub_dir(top[..], "pk3", root);
    put(root[..], "a.goose", A_SRC);
    put(root[..], "b.goose", "namespace pk;\nstruct S { v: i64, u: U }\n");
    put(root[..], "c.goose", "namespace pk;\nstruct U { x: i64 }\n");
    run_case(root[..], true, out);
    require_sub(out[..], "structure U where", "chained_types_ok");
    require_sub(out[..], "def wsum (w : W) : Int64", "chained_types_ok");
    print("chained_types_ok");

    // And what it imports.
    sub_dir(top[..], "pk4", root);
    put(root[..], "a.goose", "namespace pk;\nstruct W { s: S }\nfn wsum(w: W) -> i64 { return twice(w.s.v); }\n");
    put(root[..], "b.goose", "namespace pk;\nimport d;\nstruct S { v: i64 }\n");
    put(root[..], "d.goose", "namespace pk;\nfn twice(x: i64) -> i64 { return x + x; }\n");
    run_case(root[..], true, out);
    require_sub(out[..], "def twice (x : Int64) : Int64", "loaded_imports_ok");
    require_sub(out[..], "def wsum (w : W) : Int64", "loaded_imports_ok");
    print("loaded_imports_ok");

    // Two files declare it: a program may load either.
    sub_dir(top[..], "pk5", root);
    put(root[..], "a.goose", A_SRC);
    put(root[..], "b.goose", S_SRC);
    put(root[..], "b2.goose", "namespace pk;\nstruct S { v: i64, w: i64 }\n");
    run_case(root[..], true, out);
    require_sub(out[..], "-- hiss: skipped wsum:", "ambiguous_skip_ok");
    require_not_sub(out[..], "structure S where", "ambiguous_skip_ok");
    print("ambiguous_skip_ok");

    // A program declares it (a global S, with main): no program loads it.
    sub_dir(top[..], "pk6", root);
    put(root[..], "a.goose", A_SRC);
    put(root[..], "p.goose", "struct S { v: i64 }\nfn main() {}\n");
    run_case(root[..], true, out);
    require_not_sub(out[..], "structure S where", "program_skip_ok");
    print("program_skip_ok");

    // A directory the sidecar excludes, one with a sidecar of its own.
    sub_dir(top[..], "pk7", root);
    put(root[..], "a.goose", A_SRC);
    put(root[..], "pk7.build", "// the generator's copies\nexclude = [\"gen\"];\n");
    sub_dir(root[..], "gen", dir);
    put(dir[..], "b.goose", S_SRC);
    run_case(root[..], true, out);
    require_not_sub(out[..], "structure S where", "excluded_dir_skip_ok");
    print("excluded_dir_skip_ok");
    sub_dir(top[..], "pk8", root);
    put(root[..], "a.goose", A_SRC);
    sub_dir(root[..], "tool", dir);
    put(dir[..], "tool.build", "");
    put(dir[..], "b.goose", S_SRC);
    run_case(root[..], true, out);
    require_not_sub(out[..], "structure S where", "sidecar_dir_skip_ok");
    print("sidecar_dir_skip_ok");

    // A name the standard library may give (std's global ByteSet).
    sub_dir(top[..], "pk9", root);
    put(root[..], "a.goose", "namespace pk;\nstruct W { b: ByteSet, n: i64 }\nfn wsum(w: W) -> i64 { return w.n; }\n");
    put(root[..], "b.goose", "namespace pk;\nstruct ByteSet { v: i64 }\n");
    run_case(root[..], true, out);
    require_not_sub(out[..], "structure ByteSet where", "std_type_skip_ok");
    print("std_type_skip_ok");

    // Each file alone, hiss reads nothing else.
    sub_dir(top[..], "pk10", root);
    put(root[..], "a.goose", A_SRC);
    put(root[..], "b.goose", S_SRC);
    run_case(root[..], false, out);
    require_not_sub(out[..], "structure S where", "no_follow_skip_ok");
    print("no_follow_skip_ok");
}

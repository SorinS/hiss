// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: explicit_instances_apart_ok
// CHECK: explicit_type_overload_name_ok
// CHECK: explicit_same_name_templates_ok

// The instances of generic functions hiss makes, and their names: one per
// template and type arguments, a name no other instance or concrete
// overload has.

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

fn require(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if !has_sub(out, needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn translate(src: const u8[:], out: u8[>..]&) {
    var diags: u8[>..] = [];
    out.clear();
    let _ = hiss::lean_of_source("gen.goose", src, "", out, diags);
}

fn parent_dir(path: const u8[:], out: u8[>..]&) {
    out.clear();
    var last: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' { last = i; }
    }
    if last >= 0 { out.append(path[..last]); } else { out.append("."); }
}

fn join_dir(dir: const u8[:], name: const u8[:], out: u8[>..]&) {
    out.clear();
    out.append(dir);
    out.append("/");
    out.append(name);
}

fn run_follow(dir: const u8[:], path: const u8[:], out: u8[>..]&) {
    var diags: u8[>..] = [];
    var opts = hiss::default_emit_options();
    opts.follow_imports = true;
    opts.root_dir.clear();
    for b in dir { opts.root_dir.push(b); }
    out.clear();
    let _, _ = hiss::lean_of_file_opts(path, opts, out, diags);
}

fn single_file_cases() {
    var out: u8[>..] = [];
    // `u8[4]` and `u8[..4]` mangle alike: two instances all the same.
    translate("fn len_of<A>(a: A) -> i64 { return a.len; }\nfn f() -> i64 { let a: u8[4] = [1, 2, 3, 4]; var b: u8[..4] = [1, 2]; return len_of<u8[4]>(a) * 10 + len_of<u8[..4]>(b); }\n", out);
    require(out[..], "def len_of__u8_4 (a : Array UInt8) : Int64", "explicit_instances_apart_ok");
    require(out[..], "def len_of__u8_4_2 (a : Array UInt8) : Int64", "explicit_instances_apart_ok");
    require(out[..], "return ((len_of__u8_4 a) * 10) + (len_of__u8_4_2 b)", "explicit_instances_apart_ok");
    print("explicit_instances_apart_ok");
    // An instance at a global struct takes another name than a concrete
    // overload of that struct, which a type overload names `g__Key`.
    translate("struct Key { k: i64 }\nfn g<K>(k: const K&) -> i64 { return 1; }\nfn g(k: Key) -> i64 { return 2; }\nfn h(n: i64) -> i64 { let k = Key { k: n }; return g<Key>(k) * 10 + g(k); }\n", out);
    require(out[..], "def g__Key (k : Key) : Int64 := Id.run do\n  return 2", "explicit_type_overload_name_ok");
    require(out[..], "def g__Key_2 (k : Key) : Int64 := Id.run do\n  return 1", "explicit_type_overload_name_ok");
    require(out[..], "return ((g__Key_2 k) * 10) + (g__Key k)", "explicit_type_overload_name_ok");
    print("explicit_type_overload_name_ok");
}

fn multi_file_cases(dir: const u8[:]) {
    var pa:  u8[>..] = [];
    var pb:  u8[>..] = [];
    var pm:  u8[>..] = [];
    var out: u8[>..] = [];
    // Two templates of one name in two namespaces at the same type
    // arguments: two instances, not one taken for both.
    join_dir(dir, "gen_pa.goose", pa);
    join_dir(dir, "gen_pb.goose", pb);
    join_dir(dir, "gen_two.goose", pm);
    assert(write_file(pa[..], "namespace pa;\nfn put<T>(d: T&, v: u8) { d.push(v); }\n"));
    assert(write_file(pb[..], "namespace pb;\nfn put<T>(d: T&, v: u8) { d.push(v); d.push(v); }\n"));
    assert(write_file(pm[..], "import gen_pa;\nimport gen_pb;\nfn both() -> i64 { var b: u8[..8] = []; pa::put<u8[..8]>(b, 1); pb::put<u8[..8]>(b, 2); return b.len; }\n"));
    run_follow(dir, pm[..], out);
    require(out[..], "def put__u8_8 (d : Array UInt8) (v : UInt8)", "explicit_same_name_templates_ok");
    require(out[..], "def put__u8_8_2 (d : Array UInt8) (v : UInt8)", "explicit_same_name_templates_ok");
    require(out[..], "let _h0 ← put__u8_8 b 1", "explicit_same_name_templates_ok");
    require(out[..], "let _h1 ← put__u8_8_2 b 2", "explicit_same_name_templates_ok");
    print("explicit_same_name_templates_ok");
}

fn main() {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); } else { pfx.append("."); }
    var dir: u8[>..] = [];
    parent_dir(pfx[..], dir);
    single_file_cases();
    multi_file_cases(dir[..]);
}

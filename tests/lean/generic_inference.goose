// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: explicit_instances_apart_ok
// CHECK: explicit_type_overload_name_ok
// CHECK: explicit_same_name_templates_ok
// CHECK: explicit_namespace_ok
// CHECK: instance_names_ok
// CHECK: literal_only_skip_ok
// CHECK: two_types_skip_ok
// CHECK: default_only_skip_ok
// CHECK: function_value_skip_ok
// CHECK: integer_generic_skip_ok
// CHECK: untyped_literal_skip_ok
// CHECK: inferred_result_skip_ok
// CHECK: untyped_by_reference_skip_ok
// CHECK: untyped_temporary_ok
// CHECK: overload_rank_skip_ok
// CHECK: float_context_skip_ok
// CHECK: float_typed_ok
// CHECK: partial_type_args_skip_ok
// CHECK: refused_call_skip_ok
// CHECK: type_overload_name_ok
// CHECK: twin_overload_ok
// CHECK: cross_ns_type_arg_ok
// CHECK: shadowed_type_arg_skip_ok
// CHECK: same_name_templates_ok

// The instances of generic functions hiss makes, and their names: one per
// template and type arguments, a name no other instance or concrete
// overload has. Calls without type arguments (sema/generics.goose): the
// instances made for them, and each reason hiss refuses a call, which skips
// the caller. The fixture tests/fixtures/generic_inference.goose checks what
// the instances compute against goose run.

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

fn require_not(out: const u8[:], needle: const u8[:], label: const u8[:]) {
    if has_sub(out, needle) {
        print(label, " unexpectedly contained: ", needle, "\nOUT:\n", out);
        exit(1);
    }
}

fn translate(src: const u8[:], out: u8[>..]&) {
    var diags: u8[>..] = [];
    out.clear();
    let _ = hiss::lean_of_source("gen.goose", src, "", out, diags);
}

// The skip line hiss writes for `caller`, its reason starting `why`.
fn check_skip(src: const u8[:], caller: const u8[:], why: const u8[:], label: const u8[:]) {
    var out:  u8[>..] = [];
    var line: u8[>..] = [];
    translate(src, out);
    line.append("-- hiss: skipped ");
    line.append(caller);
    line.append(": unsupported ");
    line.append(why);
    require(out[..], line[..], label);
    print(label);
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

fn explicit_cases() {
    var out: u8[>..] = [];
    // `u8[4]` and `u8[..4]` mangle alike: two instances all the same.
    translate("fn len_of<A>(a: A) -> i64 { return a.len; }\nfn f() -> i64 { let a: u8[4] = [1, 2, 3, 4]; var b: u8[..4] = [1, 2]; return len_of<u8[4]>(a) * 10 + len_of<u8[..4]>(b); }\n", out);
    require(out[..], "def len_of__u8_4 (a : Array UInt8) : Int64", "explicit_instances_apart_ok");
    require(out[..], "def len_of__u8_4_2 (a : Array UInt8) : Int64", "explicit_instances_apart_ok");
    require(out[..], "return ((len_of__u8_4 a) * 10) + (len_of__u8_4_2 b)", "explicit_instances_apart_ok");
    print("explicit_instances_apart_ok");
    // An instance at a global struct takes another name than a concrete
    // overload of that struct, which a type overload names `g__Key`.
    translate("struct Key { k: i64 }\nstruct Other { o: i64 }\nfn g<K>(k: const K&) -> i64 { return 1; }\nfn g(k: Key) -> i64 { return 2; }\nfn g(k: Other) -> i64 { return 3; }\nfn h(n: i64) -> i64 { let k = Key { k: n }; return g<Key>(k) * 10 + g(k); }\n", out);
    require(out[..], "def g__Key (k : Key) : Int64 := Id.run do\n  return 2", "explicit_type_overload_name_ok");
    require(out[..], "def g__Key_2 (k : Key) : Int64 := Id.run do\n  return 1", "explicit_type_overload_name_ok");
    require(out[..], "return ((g__Key_2 k) * 10) + (g__Key k)", "explicit_type_overload_name_ok");
    print("explicit_type_overload_name_ok");
}

fn explicit_multi_file_cases(dir: const u8[:]) {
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

    // A call with type arguments calls the generic function of its own
    // namespace's set (§11.1), not the first of its name hiss finds.
    join_dir(dir, "gen_xa.goose", pa);
    join_dir(dir, "gen_xb.goose", pb);
    join_dir(dir, "gen_xc.goose", pm);
    assert(write_file(pa[..], "namespace xa;\nfn pick<T>(x: T) -> i64 { return 1; }\n"));
    assert(write_file(pb[..], "namespace xb;\nimport gen_xa;\nfn pick<T>(x: T) -> i64 { return 2; }\n"));
    assert(write_file(pm[..], "namespace xa;\nimport gen_xb;\nfn use_pick(x: u8) -> i64 { return pick<u8>(x); }\n"));
    run_follow(dir, pm[..], out);
    require(out[..], "def pick__u8 (x : UInt8) : Int64 := Id.run do\n  return 1", "explicit_namespace_ok");
    print("explicit_namespace_ok");
}

fn single_file_cases() {
    var out: u8[>..] = [];
    translate("fn add<T>(a: T, b: T) -> T { return a + b; }\nfn f(x: u8) -> u8 { return add(200, x); }\nfn g(x: i64) -> i64 { return add(x, 1); }\n", out);
    require(out[..], "def add__u8 (a : UInt8) (b : UInt8) : UInt8", "instance_names_ok");
    require(out[..], "return add__u8 200 x", "instance_names_ok");
    require(out[..], "def add__i64 (a : Int64) (b : Int64) : Int64", "instance_names_ok");
    require_not(out[..], "skipped add:", "instance_names_ok");
    print("instance_names_ok");

    // A literal alone binding T is a literal parameter (goose_spec.md §7.7):
    // the body adapts it where it meets a type, which an i64 instance would not.
    check_skip(
        "fn store<T>(x: T) -> u8 { let y: u8 = x; return y; }\nfn stored() -> u8 { return store(5); }\n",
        "stored",
        "generic call whose type argument only a literal gives: store (T)",
        "literal_only_skip_ok",
    );
    check_skip(
        "fn first<T>(a: T, b: T) -> T { return a; }\nfn firsts(y: i64, z: u8) -> i64 { return first(y, z); }\n",
        "firsts",
        "generic call whose arguments bind a type parameter to two types: first (T)",
        "two_types_skip_ok",
    );
    // A default decides no type parameter (§7.1): goose rejects the call.
    check_skip(
        "fn deflt<T>(a: i64, b: T = 0) -> i64 { return a; }\nfn deflts() -> i64 { return deflt(1); }\n",
        "deflts",
        "generic call that no function of its overload set fits: deflt",
        "default_only_skip_ok",
    );
    check_skip(
        "fn apply<F>(x: i64) -> i64 { return F(x); }\nfn twice_fn(x: i64) -> i64 { return 2 * x; }\nfn ap() -> i64 { return apply(twice_fn, 3); }\n",
        "ap",
        "generic call with a function value or a block argument: apply",
        "function_value_skip_ok",
    );
    check_skip(
        "fn cnt<i64 N>(a: const u8[N]&) -> i64 { return N; }\nfn cnts() -> i64 { let a: u8[3] = [1, 2, 3]; return cnt(a); }\n",
        "cnts",
        "generic call with an integer generic parameter: cnt",
        "integer_generic_skip_ok",
    );
    check_skip(
        "fn one(x) -> i64 { return 1; }\nfn ones() -> i64 { return one(3); }\n",
        "ones",
        "generic call whose untyped parameter only a literal types: one",
        "untyped_literal_skip_ok",
    );
    check_skip(
        "fn noresult<T>(x: T) { return x; }\nfn noresults(x: u8) -> u8 { return noresult(x); }\n",
        "noresults",
        "generic call of a function whose result type goose infers: noresult",
        "inferred_result_skip_ok",
    );
    // A non-fixed variable binds an untyped parameter by reference (§4.1),
    // so the function may write it; a temporary is the function's own.
    let grow_src = "struct G { n: i64, xs: u8[>..] }\nfn readg(x) -> i64 { return x.n; }\nfn rd() -> i64 { var g = G { n: 1, xs: [] }; return readg(g); }\nfn rdt() -> i64 { return readg(G { n: 2, xs: [] }); }\n";
    check_skip(grow_src, "rd", "generic call passing a non-fixed variable by reference to an untyped parameter: readg", "untyped_by_reference_skip_ok");
    translate(grow_src, out);
    require(out[..], "def readg__G (x : G) : Int64", "untyped_temporary_ok");
    require(out[..], "def rdt : Int64", "untyped_temporary_ok");
    print("untyped_temporary_ok");
    // An integer converting to a float is the last resort (§7.1), which hiss
    // does not rank against a generic instance.
    check_skip(
        "fn pick<T>(a: T, b: i64) -> i64 { return 1; }\nfn pick(a: f64, b: i64) -> i64 { return 2; }\nfn pk(x: i32) -> i64 { return pick(x, 1); }\n",
        "pk",
        "generic call of an overload set hiss does not rank: pick",
        "overload_rank_skip_ok",
    );
    // An f32 destination may narrow a floating computation that binds T to
    // f64 (§7.7): `same(m)` with `m` a typed f64 is same<f64>, a call's
    // result in that place hiss refuses.
    let float_src = "fn same<T>(v: T) -> T { return v; }\nfn twice(x: f64) -> f64 { return x * 2.0; }\nfn typed(x: f64) -> f64 { return same(x); }\nfn nested(x: f64) -> f32 { let c: f32 = same(twice(x)); return c; }\n";
    check_skip(float_src, "nested", "generic call whose float type argument a destination may narrow: same", "float_context_skip_ok");
    translate(float_src, out);
    require(out[..], "def same__f64 (v : Float) : Float", "float_typed_ok");
    require(out[..], "def typed (x : Float) : Float := Id.run do\n  return same__f64 x", "float_typed_ok");
    print("float_typed_ok");
    // Type arguments written in part: goose infers the rest, hiss does not.
    check_skip(
        "fn pair<A, B>(a: A, b: B) -> A { return a; }\nfn half(x: u8) -> i64 { return pair<i64>(5, x); }\n",
        "half",
        "generic call whose written type arguments hiss does not take: pair",
        "partial_type_args_skip_ok",
    );
    // A refused call of a template other calls instantiated stays out, not
    // written as a call of the template.
    translate("fn idt<T>(x: T) -> T { return x; }\nfn ok(x: u8) -> u8 { return idt(x); }\nfn bad() -> i64 { return idt(5); }\n", out);
    require(out[..], "def ok (x : UInt8) : UInt8", "refused_call_skip_ok");
    require(out[..], "-- hiss: skipped bad: unsupported generic call whose type argument only a literal gives: idt (T)", "refused_call_skip_ok");
    print("refused_call_skip_ok");
    // A reference meets `g(k: Key)` exactly, as what it refers to: the
    // concrete overload is the call, as for a Key variable, and no instance
    // of g<K> is made.
    translate("struct Key { k: i64 }\nfn g<K>(k: const K&) -> i64 { return 1; }\nfn g(k: Key) -> i64 { return 2; }\nfn h(r: const Key&) -> i64 { return g(r); }\nfn hk(n: i64) -> i64 { let k = Key { k: n }; return g(k); }\n", out);
    require(out[..], "def g (k : Key) : Int64", "type_overload_name_ok");
    require(out[..], "return g r", "type_overload_name_ok");
    require(out[..], "return g k", "type_overload_name_ok");
    require_not(out[..], "def g__Key", "type_overload_name_ok");
    print("type_overload_name_ok");
    // A concrete function beside a generic one of its parameters (which a
    // function value takes besides) is no overload of the same signature.
    translate("fn fetch(x: i64) -> i64 { return x + 1; }\nfn fetch<F>(x: i64) -> i64 { return F(x); }\nfn use_fetch() -> i64 { return fetch(3); }\n", out);
    require(out[..], "def fetch (x : Int64) : Int64", "twin_overload_ok");
    require(out[..], "def use_fetch : Int64 := Id.run do\n  return fetch 3", "twin_overload_ok");
    require_not(out[..], "skipped fetch: unsupported overload", "twin_overload_ok");
    print("twin_overload_ok");
}

fn multi_file_cases(dir: const u8[:]) {
    var pa:  u8[>..] = [];
    var pb:  u8[>..] = [];
    var pm:  u8[>..] = [];
    var out: u8[>..] = [];
    // A struct of another namespace is the instance's type argument by its
    // qualified name, which the template's file reads as the same struct.
    join_dir(dir, "gen_pt.goose", pa);
    join_dir(dir, "gen_get.goose", pb);
    join_dir(dir, "gen_main.goose", pm);
    assert(write_file(pa[..], "namespace aa;\nstruct Pt { x: i64 }\n"));
    assert(write_file(pb[..], "namespace bb;\nstruct Pt { y: i64 }\nfn getx<P>(p: const P&) -> i64 { return p.x; }\n"));
    assert(write_file(pm[..], "import gen_pt;\nimport gen_get;\nfn use(p: const aa::Pt&) -> i64 { return bb::getx(p); }\n"));
    run_follow(dir, pm[..], out);
    require(out[..], "def getx__aa_Pt (p : Pt) : Int64", "cross_ns_type_arg_ok");
    require(out[..], "return getx__aa_Pt p", "cross_ns_type_arg_ok");
    print("cross_ns_type_arg_ok");

    // A global struct of the name the template's namespace declares a struct
    // of reads there as the other one: refused.
    join_dir(dir, "gen_shadow.goose", pm);
    assert(write_file(pm[..], "import gen_get;\nstruct Pt { x: i64 }\nfn use_global(p: const Pt&) -> i64 { return bb::getx(p); }\n"));
    run_follow(dir, pm[..], out);
    require(out[..], "-- hiss: skipped use_global: unsupported generic call whose type argument the template's file names otherwise: bb::getx (Pt)", "shadowed_type_arg_skip_ok");
    print("shadowed_type_arg_skip_ok");

    // Two templates of one name in two namespaces, instantiated alike: two
    // instances, not one taken for both.
    join_dir(dir, "gen_pa.goose", pa);
    join_dir(dir, "gen_pb.goose", pb);
    join_dir(dir, "gen_two.goose", pm);
    assert(write_file(pa[..], "namespace pa;\nfn put<T>(d: T&, v: u8) { d.push(v); }\n"));
    assert(write_file(pb[..], "namespace pb;\nfn put<T>(d: T&, v: u8) { d.push(v); d.push(v); }\n"));
    assert(write_file(pm[..], "import gen_pa;\nimport gen_pb;\nfn both() -> i64 { var b: u8[..8] = []; pa::put(b, 1); pb::put(b, 2); return b.len; }\n"));
    run_follow(dir, pm[..], out);
    require(out[..], "def put__u8_8 (d : Array UInt8) (v : UInt8)", "same_name_templates_ok");
    require(out[..], "def put__u8_8_2 (d : Array UInt8) (v : UInt8)", "same_name_templates_ok");
    require(out[..], "let _h0 ← put__u8_8 b 1", "same_name_templates_ok");
    require(out[..], "let _h1 ← put__u8_8_2 b 2", "same_name_templates_ok");
    print("same_name_templates_ok");
}

fn main() {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); } else { pfx.append("."); }
    var dir: u8[>..] = [];
    parent_dir(pfx[..], dir);
    explicit_cases();
    explicit_multi_file_cases(dir[..]);
    single_file_cases();
    multi_file_cases(dir[..]);
}

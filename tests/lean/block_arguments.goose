// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe %t
// CHECK: lifted_names_ok
// CHECK: named_value_ok
// CHECK: named_value_shared_ok
// CHECK: captured_kinds_ok
// CHECK: defaults_after_captures_ok
// CHECK: returns_skip_ok
// CHECK: break_skip_ok
// CHECK: var_param_skip_ok
// CHECK: declares_caller_name_skip_ok
// CHECK: passed_on_skip_ok
// CHECK: nested_fn_skip_ok
// CHECK: let_struct_skip_ok
// CHECK: literal_argument_skip_ok
// CHECK: different_types_skip_ok
// CHECK: guard_skip_ok
// CHECK: constant_value_skip_ok
// CHECK: arity_skip_ok
// CHECK: nested_value_skip_ok
// CHECK: overlap_skip_ok
// CHECK: tail_call_ok
// CHECK: tail_call_value_skip_ok
// CHECK: recursion_skip_ok
// CHECK: unparsed_caller_ok
// CHECK: recursive_caller_skip_ok
// CHECK: value_in_middle_skip_ok
// CHECK: caller_namespace_ok

// Calls passing a generic function a block or a named function as a
// function value (goose_spec.md §7.6): the instance made for each call,
// the function lifted from a block and their names; the variables a block
// captures and how they are passed; and each reason hiss leaves such a
// call out, which skips the caller. tests/fixtures/block_arguments.goose
// checks what the translations compute against goose run.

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

let EACH = "fn each<F>(xs: const i64[:]) { for x in xs { F(x); } }\n";

fn instance_cases() {
    var out: u8[>..] = [];
    var src: u8[>..] = [];
    // The block, lifted into the caller's module: its parameter, then the
    // caller's `sum`, which it writes, by reference; the instance takes
    // `sum` after its own parameters and hands it to each call.
    src.append(EACH);
    src.append("fn total(xs: const i64[:]) -> i64 { var sum: i64 = 0; each(xs) { c => sum += c; }; return sum; }\n");
    translate(src[..], out);
    require(out[..], "def blk__total (c : Int64) (sum : Int64) : Int64", "lifted_names_ok");
    require(out[..], "def each__blk (xs : Array Int64) (sum__c : Int64) : Int64", "lifted_names_ok");
    require(out[..], "let _h0 := blk__total x sum__c", "lifted_names_ok");
    require(out[..], "let _h0 := each__blk xs sum", "lifted_names_ok");
    require_not(out[..], "skipped total", "lifted_names_ok");
    print("lifted_names_ok");

    // A named function: called by name where the template calls F.
    translate("fn apply<F>(x: i64) -> i64 { return F(x) + 1; }\nfn dbl(v: i64) -> i64 { return 2 * v; }\nfn ap(x: i64) -> i64 { return apply(x, dbl); }\n", out);
    require(out[..], "def apply__dbl (x : Int64) : Int64 := Id.run do\n  return (dbl x) + 1", "named_value_ok");
    require(out[..], "return apply__dbl x", "named_value_ok");
    print("named_value_ok");
    // Calls passing the same function share an instance.
    translate("fn apply<F>(x: i64) -> i64 { return F(x) + 1; }\nfn dbl(v: i64) -> i64 { return 2 * v; }\nfn ap(x: i64) -> i64 { return apply(x, dbl) + apply(x + 1, dbl); }\n", out);
    require(out[..], "return (apply__dbl x) + (apply__dbl (x + 1))", "named_value_shared_ok");
    require_not(out[..], "apply__dbl_2", "named_value_shared_ok");
    print("named_value_shared_ok");

    // A `let` and a parameter of a primitive type by value, a slice as it is,
    // a `var` by reference.
    src.clear();
    src.append(EACH);
    src.append("fn mixed(xs: const i64[:], k: i64, tag: const u8[:]) -> i64 { let scale: i64 = 3; var sum: i64 = 0; each(xs) { v => sum += v * scale + k + tag.len; }; return sum; }\n");
    translate(src[..], out);
    require(out[..], "def blk__mixed (v : Int64) (sum : Int64) (scale : Int64) (k : Int64) (tag : Array UInt8) : Int64", "captured_kinds_ok");
    require(out[..], "def each__blk (xs : Array Int64) (sum__c : Int64) (scale__c : Int64) (k__c : Int64) (tag__c : Array UInt8) : Int64", "captured_kinds_ok");
    print("captured_kinds_ok");

    // The captured variables go after the written arguments, before the
    // parameters left to their defaults.
    translate("fn over<F>(xs: const i64[:], limit: i64 = 2) { for x in xs { if x > limit { F(x); } } }\nfn ov(xs: const i64[:]) -> i64 { var n: i64 = 0; over(xs) { v => n += v; }; return n; }\n", out);
    require(out[..], "def over__blk (xs : Array Int64) (n__c : Int64) (limit : Int64) : Int64", "defaults_after_captures_ok");
    require(out[..], "let _h0 := over__blk xs n 2", "defaults_after_captures_ok");
    print("defaults_after_captures_ok");
}

fn refusal_cases() {
    var src: u8[>..] = [];
    // A plain `return` in a block returns from the function it is written
    // in (§7.6), not from the lifted function.
    src.append(EACH);
    src.append("fn find(xs: const i64[:]) -> i64 { each(xs) { v => if v > 2 { return v; } }; return -1; }\n");
    check_skip(src[..], "find", "block argument that returns from the function it is written in: each", "returns_skip_ok");
    src.clear();
    src.append(EACH);
    src.append("fn brk(xs: const i64[:]) -> i64 { var n: i64 = 0; for i in 3 { each(xs) { v => n += v; break; }; } return n; }\n");
    check_skip(src[..], "brk", "block argument whose break or continue leaves it: each", "break_skip_ok");
    src.clear();
    src.append(EACH);
    src.append("fn vp(xs: const i64[:]) -> i64 { var n: i64 = 0; each(xs) { var v => v += 1; n += v; }; return n; }\n");
    check_skip(src[..], "vp", "block argument with a var parameter: each", "var_param_skip_ok");
    // A block's `let` of the name of a caller's variable: a name of its body
    // might mean either.
    src.clear();
    src.append(EACH);
    src.append("fn sh(xs: const i64[:]) -> i64 { var t: i64 = 0; var n: i64 = 0; each(xs) { v => n += t; let t = v; n += t; }; return n + t; }\n");
    check_skip(src[..], "sh", "block argument declaring a name of a variable of its caller: each", "declares_caller_name_skip_ok");
    check_skip(
        "fn each<F>(xs: const i64[:]) { for x in xs { F(x); } }\nfn outer<F>(xs: const i64[:]) { each(xs, F); }\nfn po(xs: const i64[:]) -> i64 { var n: i64 = 0; outer(xs) { v => n += v; }; return n; }\n",
        "po",
        "block argument its function passes on: outer",
        "passed_on_skip_ok",
    );
    src.clear();
    src.append(EACH);
    src.append("fn nf(xs: const i64[:]) -> i64 { fn helper(v: i64) -> i64 { return v; } var n: i64 = 0; each(xs) { v => n += helper(v); }; return n; }\n");
    check_skip(src[..], "nf", "block argument in a function that declares a function: each", "nested_fn_skip_ok");
    // A `let` struct a block might write through a view of (§9.5): not
    // passed by value.
    src.clear();
    src.append("struct P { n: i64 }\n");
    src.append(EACH);
    src.append("fn ls(xs: const i64[:]) -> i64 { let p = P { n: 2 }; var s: i64 = 0; each(xs) { v => s += v * p.n; }; return s; }\n");
    check_skip(src[..], "ls", "block argument naming a variable hiss does not pass to it: each", "let_struct_skip_ok");
    // A constant to an untyped parameter is a literal parameter (§7.7).
    check_skip(
        "fn lit<F>() -> i64 { return F(1); }\nfn li() -> i64 { return lit() { v => v + 1 }; }\n",
        "li",
        "block argument given an argument of a type hiss does not pass to it: lit",
        "literal_argument_skip_ok",
    );
    check_skip(
        "fn two<F>(a: i64, b: u8) { F(a); F(b); return; }\nfn tw() -> i64 { var n: i64 = 0; two(1, 2) { v => n += 1; }; return n; }\n",
        "tw",
        "block argument given arguments of different types: two",
        "different_types_skip_ok",
    );
    // A guard that does not leave, which this base writes as an `if` the
    // rest of the block runs after either way.
    src.clear();
    src.append(EACH);
    src.append("fn gd(xs: const i64[:]) -> i64 { var n: i64 = 0; each(xs) { v => guard v > 2; n += v; }; return n; }\n");
    check_skip(src[..], "gd", "block argument with a guard that does not leave: each", "guard_skip_ok");
    // A block's constant value adapts where its call's value goes (§7.6).
    check_skip(
        "fn narrow<F>() -> u8 { return F(); }\nfn na() -> u8 { return narrow() { 250 }; }\n",
        "na",
        "block argument whose value hiss does not type: narrow",
        "constant_value_skip_ok",
    );
    src.clear();
    src.append(EACH);
    src.append("fn ar(xs: const i64[:]) -> i64 { var n: i64 = 0; each(xs) { a, b => n += a + b; }; return n; }\n");
    check_skip(src[..], "ar", "block argument whose parameters its calls do not match: each", "arity_skip_ok");
    check_skip(
        "fn ap<F>(x: i64) -> i64 { return F(x); }\nfn nv(x: i64) -> i64 { fn inner(v: i64) -> i64 { return v + x; } return ap(x, inner); }\n",
        "nv",
        "function value of a nested function: ap",
        "nested_value_skip_ok",
    );
    // The block's variable is the one the instance writes through its
    // parameter: the call hands one variable to both, which hiss's check of
    // overlapping arguments leaves out.
    check_skip(
        "fn bump<F>(n: i64&) { n += 1; F(n); }\nfn bu() -> i64 { var k: i64 = 0; bump(k) { v => k += v; }; return k; }\n",
        "bu",
        "arguments that may overlap, one written by the callee",
        "overlap_skip_ok",
    );
    // A template of no written result that ends in a call of F: goose takes
    // that call's value for its result. A block of no value leaves it none.
    var out: u8[>..] = [];
    translate("fn rep<F>(x: i64) { F(x); F(x + 1) }\nfn re() -> i64 { var s: i64 = 0; rep(3) { v => s += v; }; return s; }\n", out);
    require(out[..], "def rep__blk (x : Int64) (s__c : Int64) : Int64", "tail_call_ok");
    require_not(out[..], "skipped re:", "tail_call_ok");
    print("tail_call_ok");
    check_skip(
        "fn tv<F>(x: i64) { F(x) }\nfn tvs() { tv(1) { v => v * 2 }; }\n",
        "tvs",
        "generic call of a function whose result type goose infers: tv",
        "tail_call_value_skip_ok",
    );
    // A template whose instance passes a block to the template again would
    // make an instance each round (goose rejects it, §7.7).
    check_skip(
        "fn rec<F>(n: i64) { if n > 0 { rec(n - 1) { x => F(n); }; } F(n); return; }\nfn user() -> i64 { var s: i64 = 0; rec(3) { v => s += v; }; return s; }\n",
        "rec__blk",
        "block argument to its own function's instance, recursively: rec",
        "recursion_skip_ok",
    );
    // A caller with a declaration hiss does not parse (`let x: i64;`): the
    // variable the block assigns would be none of the lifted function's.
    var uo: u8[>..] = [];
    translate("fn once<F>() { F(); return; }\nfn up() -> i64 { let x: i64; once() { x = 7; }; return x; }\n", uo);
    require(uo[..], "-- hiss: skipped up:", "unparsed_caller_ok");
    require_not(uo[..], "def blk__up", "unparsed_caller_ok");
    print("unparsed_caller_ok");
    // A recursive caller: called back through its block, a cycle of three
    // functions, which this base writes in an order Lean rejects.
    src.clear();
    src.append(EACH);
    src.append("recursive fn depth(xs: const i64[:], d: i64) -> i64 { var m: i64 = d; if d < 3 { each(xs) { v => m = max(m, depth(xs, d + 1)); }; } return m; }\n");
    check_skip(src[..], "depth", "block argument in a recursive function: each", "recursive_caller_skip_ok");
    check_skip(
        "fn apply<F>(x: i64) -> i64 { return F(x); }\nfn twice_fn(x: i64) -> i64 { return 2 * x; }\nfn mid() -> i64 { return apply(twice_fn, 3); }\n",
        "mid",
        "generic call with a function value or a block argument: apply",
        "value_in_middle_skip_ok",
    );
}

fn multi_file_cases(dir: const u8[:]) {
    var pa:  u8[>..] = [];
    var pb:  u8[>..] = [];
    var out: u8[>..] = [];
    // The block's names are the caller's: its `tag` is tb's, the template's
    // ta's, though the template's namespace declares one of its own.
    join_dir(dir, "blk_ta.goose", pa);
    join_dir(dir, "blk_tb.goose", pb);
    assert(write_file(pa[..], "namespace ta;\nfn tag(v: i64) -> i64 { return 1; }\nfn each<F>(xs: const i64[:]) { for x in xs { F(x * tag(x)); } }\n"));
    assert(write_file(pb[..], "namespace tb;\nimport blk_ta;\nfn tag(v: i64) -> i64 { return 2; }\nfn sum_tags(xs: const i64[:]) -> i64 { var s: i64 = 0; ta::each(xs) { v => s += tag(v); }; return s; }\n"));
    run_follow(dir, pb[..], out);
    require(out[..], "def blk__sum_tags (v : Int64) (s : Int64) : Int64 := Id.run do\n  let mut s := s\n  s := s + (tb__tag v)", "caller_namespace_ok");
    require(out[..], "let _h0 := blk__sum_tags (x * (ta__tag x)) s__c", "caller_namespace_ok");
    print("caller_namespace_ok");
}

fn main() {
    var pfx: u8[>..] = [];
    if arg_count() > 1 { arg(1, pfx); } else { pfx.append("."); }
    var dir: u8[>..] = [];
    parent_dir(pfx[..], dir);
    instance_cases();
    refusal_cases();
    multi_file_cases(dir[..]);
}

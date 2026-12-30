// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: read_only_param_ok
// CHECK: written_global_out_ok
// CHECK: initial_value_ok
// CHECK: caller_binds_ok
// CHECK: read_before_call_ok
// CHECK: call_before_call_ok
// CHECK: local_of_the_name_ok
// CHECK: u64_global_ok
// CHECK: default_initial_value_ok
// CHECK: struct_field_ok
// CHECK: place_argument_ok
// CHECK: const_ref_read_ok
// CHECK: default_argument_ok
// CHECK: refs_then_globals_ok
// CHECK: buffer_method_ok
// CHECK: loop_state_ok
// CHECK: debug_compound_ok
// CHECK: main_wrapper_ok
// CHECK: initializer_call_skip_ok
// CHECK: written_while_initialized_skip_ok
// CHECK: thread_fn_skip_ok
// CHECK: array_global_skip_ok
// CHECK: shared_name_skip_ok
// CHECK: hidden_skip_ok
// CHECK: qualified_skip_ok
// CHECK: alias_skip_ok
// CHECK: const_alias_skip_ok
// CHECK: generic_copy_skip_ok

// Global mutable variables (goose_spec.md §11.1). hiss threads a global
// through the functions that use it, in their bodies or the functions they
// call: a parameter after their own, given back after their results and
// mutable references where they write it. Its initial value is a `def`
// (`counter'init`). A global is threaded where hiss writes its initial
// value, no global's initializer may write it before `main`, no thread_fn
// uses it (a thread program has globals of its own, §11.2), and its type
// holds no array, slice or reference.

import std;
import hiss from "../..";

fn has_sub(s: const u8[:], sub: const u8[:]) -> bool {
    guard sub.len <= s.len else { return false; }
    for i in s.len {
        let tail = s[i..];
        guard sub.len <= tail.len else { return false; }
        if tail[..sub.len] == sub {
            return true;
        }
    }
    return false;
}

fn check_emit(src: const u8[:], needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("inline.goose", src, opts, out, diags);
    if !clean {
        print(label, " skipped unexpectedly\n", diags[..], "\n", out[..]);
        exit(1);
    }
    if !has_sub(out[..], needle) {
        print(label, " missing: ", needle, "\nOUT:\n", out[..]);
        exit(1);
    }
    print(label);
}

fn check_skip(src: const u8[:], diag_needle: const u8[:], label: const u8[:], opts: const hiss::EmitOptions&) {
    var out:   u8[>..] = [];
    var diags: u8[>..] = [];
    let clean = hiss::lean_of_source_opts("bad.goose", src, opts, out, diags);
    if clean || !has_sub(out[..], "-- hiss: skipped f: unsupported ") || !has_sub(diags[..], diag_needle) {
        print(label, " mismatch\nOUT:\n", out[..], "\nDIAGS:\n", diags[..]);
        exit(1);
    }
    print(label);
}

fn main() {
    let rel = hiss::default_emit_options();
    var io = hiss::default_emit_options();
    io.allow_io = true;
    var dbg = hiss::default_emit_options();
    dbg.debug_mode = true;
    let counter = "var counter = 0; fn bump() -> i64 { counter += 1; return counter; } fn peek() -> i64 { return counter; } ";
    let point = "struct P { x: i64, y: i64 } var gp = P { x: 1, y: 2 }; ";
    var src: u8[>..] = [];

    // A global a function only reads is a parameter; one it writes, also a
    // result, after its own; its initial value, a `def`.
    check_emit("var soft_only = false; fn use_soft() -> bool { return soft_only; }", "def use_soft (soft_only : Bool) : Bool := Id.run do\n  return soft_only", "read_only_param_ok", rel);
    check_emit(counter, "def bump (counter : Int64) : Int64 × Int64 := Id.run do\n  let mut counter := counter\n  counter := counter + (1)\n  return (counter, counter)", "written_global_out_ok", rel);
    check_emit(counter, "def counter'init : Int64 := 0\n", "initial_value_ok", rel);
    // A call passes the caller's global and binds what comes back.
    src.clear(); src.append(counter); src.append("fn f() -> i64 { let a = bump(); return a; }");
    check_emit(src[..], "  let (a, _h0) := bump counter\n  counter := _h0\n  return (a, counter)", "caller_binds_ok", rel);
    // An operand before a call that writes the global reads it first: the
    // global itself, or a call that reads it (goose_spec.md §2).
    src.clear(); src.append(counter); src.append("fn f() -> i64 { return counter + bump(); }");
    check_emit(src[..], "  let _h0 := counter\n  let (_h2, _h1) := bump counter\n  counter := _h1", "read_before_call_ok", rel);
    src.clear(); src.append(counter); src.append("fn f() -> i64 { return peek() + bump(); }");
    check_emit(src[..], "  let _h0 := peek counter\n  let (_h2, _h1) := bump counter", "call_before_call_ok", rel);
    // A local of the global's name hides it, as in Goose.
    check_emit("var counter = 0; fn f() -> i64 { let counter = 5; return counter; }", "def f : Int64 := Id.run do\n  let counter : Int64 := 5", "local_of_the_name_ok", rel);
    // A `var` is a value of its type, an integer constant an i64 or a u64
    // above i64.max (goose_spec.md §3.1); one without an initializer starts
    // at its type's default.
    check_emit("var big = 18446744073709551615; fn f() -> u64 { return big; }", "def big'init : UInt64 := 18446744073709551615\n\ndef f (big : UInt64) : UInt64", "u64_global_ok", rel);
    check_emit("var g: i64; fn f() -> i64 { return g; }", "def g'init : Int64 := default\n\ndef f (g : Int64) : Int64", "default_initial_value_ok", rel);
    // A struct's fields, in place and given to a mutable parameter; a
    // global given by `const` reference to a function that only reads it.
    src.clear(); src.append(point); src.append("fn f() { gp.x += 3; }");
    check_emit(src[..], "def f (gp : P) : P := Id.run do\n  let mut gp := gp\n  gp := { gp with x := gp.x + (3) }", "struct_field_ok", rel);
    src.clear(); src.append(point); src.append("fn add(r: i64&) { r += 1; } fn f() { add(gp.y); }");
    check_emit(src[..], "  let _h0 := add gp.y\n  gp := { gp with y := _h0 }", "place_argument_ok", rel);
    src.clear(); src.append(point); src.append("fn sum_ref(p: const P&) -> i64 { return p.x + gp.y; } fn f() -> i64 { return sum_ref(gp); }");
    check_emit(src[..], "def f (gp : P) : Int64 := Id.run do\n  return sum_ref gp gp", "const_ref_read_ok", rel);
    // A default naming a global is evaluated at the call (goose_spec.md §7.1).
    check_emit("var calls = 0; fn with_default(n: i64 = calls) -> i64 { return n + 1; } fn f() -> i64 { return with_default(); }", "def f (calls : Int64) : Int64 := Id.run do\n  return with_default calls", "default_argument_ok", rel);
    // Mutable references first, then the globals.
    check_emit("var counter = 0; fn both(r: i64&) { r += 1; counter += 1; } fn f() -> i64 { var x = 0; both(x); return x; }", "def both (r : Int64) (counter : Int64) : Int64 × Int64 := Id.run do", "refs_then_globals_ok", rel);
    // A buffer method calls no function of its name.
    check_emit(
        "struct C { cmd: u8[>..], } var flag = false; fn uses_flag() -> bool { return flag; } fn append(c: C&, a: const u8[:], b: const u8[:]) -> i64 { if uses_flag() { return 1; } return 0; } fn add_raw(c: C&, s: const u8[:]) { c.cmd.append(s); }",
        "def add_raw (c : C) (s : Array UInt8) : C := Id.run do",
        "buffer_method_ok",
        rel,
    );
    // A loop written as a recursion takes the global as its state.
    check_emit(
        "var total: i64 = 0; fn add(n: i64) -> bool { total += n; return total < 50; } fn f(lim: i64) -> i64 { var i = 0; while i < lim { if !add(i) { break; } i += 1; } return i; }",
        "  let rec _loop0 (total : type_of% total) (i : type_of% i) : type_of% total × type_of% i := Id.run do",
        "loop_state_ok",
        rel,
    );
    check_emit(counter, "def bump (counter : Int64) : Res (Int64 × Int64) := do\n  let mut counter := counter\n  counter := (← Hiss.addChecked counter (1))", "debug_compound_ok", dbg);
    // `main` starts the globals at their initial values.
    check_emit("var counter = 0; fn main() { counter += 1; print(counter); }", "def main : IO Unit := do\n  let _ ← Inline.main Inline.counter'init\n  pure ()\n", "main_wrapper_ok", io);

    // Not threaded: an initializer that calls a function, or that another
    // global's initializer may change before `main`; a global a thread_fn
    // uses; one whose type holds an array; one whose name another
    // declaration has.
    check_skip("fn seed() -> i64 { return 3; } var counter = seed(); fn f() -> i64 { return counter; }", "global mutable variable counter: initializer: call to seed (in f)", "initializer_call_skip_ok", rel);
    check_skip(
        "var ids = 0; fn next_id() -> i64 { ids += 1; return ids; } var first = next_id(); fn f() -> i64 { return ids; }",
        "global mutable variable ids: written while the globals are initialized, by next_id (in f)",
        "written_while_initialized_skip_ok",
        rel,
    );
    check_skip("var hits = 0; thread_fn w(n: i64) { hits += n; } fn f() -> i64 { return hits; }", "global mutable variable hits: used by thread_fn w (in f)", "thread_fn_skip_ok", rel);
    check_skip("var arr: i64[3] = [1, 2, 3]; fn f() -> i64 { return arr[0]; }", "global mutable variable arr: of a type that holds an array, a slice or a reference, or that hiss does not translate: i64[3] (in f)", "array_global_skip_ok", rel);
    check_skip("var count = 0; fn count(xs: const i64[:]) -> i64 { return xs.len; } fn f() -> i64 { count += 1; return 0; }", "assignment to global mutable variable count: whose name another declaration has (in f)", "shared_name_skip_ok", rel);
    // Skipped: a function declaring a variable of a global's name, which
    // would hide the global hiss passes on; a global named with `::`; a
    // global given by reference to a function that uses it, which would be
    // the one variable twice.
    check_skip("var counter = 0; fn bump() { counter += 1; } fn f() -> i64 { bump(); let counter = 3; return counter; }", "global mutable variable hidden by a variable of its name: counter (in f)", "hidden_skip_ok", rel);
    check_skip("var counter = 0; fn f() -> i64 { return ::counter; }", "global mutable variable named with its namespace: ::counter (in f)", "qualified_skip_ok", rel);
    check_skip("var counter = 0; fn add_both(r: i64&) { r += counter; counter += 1; } fn f() { add_both(counter); }", "global mutable variable given by reference to a function that uses it: counter (in f)", "alias_skip_ok", rel);
    src.clear(); src.append(point); src.append("fn rd(p: const P&) -> i64 { gp.x += 1; return p.x; } fn f() -> i64 { return rd(gp); }");
    check_skip(src[..], "global mutable variable given by reference to a function that uses it: gp (in f)", "const_alias_skip_ok", rel);
    // A monomorphized copy of a generic function, whose names hiss does not
    // resolve, says so.
    check_skip("var counter = 0; fn bump<T>(x: T) -> T { counter += 1; return x; } fn f() -> i64 { return bump<i64>(3); }", "assignment to global mutable variable counter: in a monomorphized copy of a generic function (in bump__i64)", "generic_copy_skip_ok", rel);
}

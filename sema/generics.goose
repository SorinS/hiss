// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// The type arguments of a call to a generic function that writes none:
// goose infers them from the arguments (goose_spec.md §7.1, §7.7), and hiss
// instantiates the function where it is sure it binds them as goose does
// (infer_generic_call). A call it is not sure of keeps its function's
// callers out, with the reason generic_call_problem gives.

import std;
import model.db;
import config.loader;
import frontend.hir;
import sema.types;
import sema.blocks;

// A type as goose writes it, `[const] base suffix...`, in the form hiss
// compares and substitutes: the base a primitive, or a struct or an enum by
// its qualified name; the suffixes array, slice and reference types,
// innermost first, a size a number, no spaces. `const` qualifies the first
// reference or slice among them, else the whole value (goose_spec.md §9.5).
struct TyText {
    cq:   bool          = false,
    base: u8[..160]     = [],
    sym:  i32           = -1,
    sfx:  u8[..16][..8] = [],
}

fn ty_ident_byte(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_';
}

// The length of the name a type starts with: `u8`, `Key`, `ns::Key`, `::Key`.
fn ty_base_len(s: const u8[:]) -> i64 {
    var i: i64 = if slice_starts_with(s, "::") { 2 } else { 0 };
    for step in s.len {
        guard i < s.len else { break; }
        if ty_ident_byte(s[i]) {
            i = inc_i64(i);
            continue;
        }
        let more = add_i64(i, 2) < s.len && s[i] == ':' && s[inc_i64(i)] == ':' && ty_ident_byte(s[add_i64(i, 2)]);
        guard more else { break; }
        i = add_i64(i, 2);
    }
    return i;
}

fn push_dim<B>(out: B&, open: const u8[:], n: i32) -> bool {
    var num: u8[>..] = [];
    format_int(num, n);
    return append_bounded_str_checked(out, open) && append_bounded_str_checked(out, num[..]) && append_bounded_str_checked(out, "]");
}

// One suffix in canonical form from what lies between `[` and `]`: `[:]`,
// `[]`, `[>..]`, `[>..<]`, `[..]`, `[..N]` or `[N]` with a size a number or
// a named constant (its value). False for a length type (`T[u8]`), varint
// or a size hiss does not evaluate.
fn ty_dim_sfx(db: const CompilerDb&, dim: const u8[:], file_id: i32, out: u8[..16]&) -> bool {
    out.clear();
    let d = trim_ascii_ws(dim);
    if d == "" || d == ":" || d == ">.." || d == ">..<" || d == ".." {
        return append_bounded_str_checked(out, "[") && append_bounded_str_checked(out, d) && append_bounded_str_checked(out, "]");
    }
    if slice_starts_with(d, "..") {
        let cap = resolve_dim_value(db, d[2..], file_id);
        return cap >= 0 && push_dim(out, "[..", cap);
    }
    let n = resolve_dim_value(db, d, file_id);
    return n >= 0 && push_dim(out, "[", n);
}

// The suffixes after a type's base. A relative reference (`T&<u32 in a>`),
// an optional, a variant type and anything else are refused.
fn ty_parse_sfx(db: const CompilerDb&, rest: const u8[:], file_id: i32, out: TyText&) -> bool {
    var i: i64 = 0;
    for step in inc_i64(rest.len) {
        guard i < rest.len else { return true; }
        let b = rest[i];
        if b == ' ' || b == '\t' {
            i = inc_i64(i);
            continue;
        }
        guard out.sfx.len < out.sfx.cap else { return false; }
        var one: u8[..16] = [];
        if b == '&' {
            guard inc_i64(i) >= rest.len || rest[inc_i64(i)] != '<' else { return false; }
            one.push('&');
            i = inc_i64(i);
        } else {
            guard b == '[' else { return false; }
            let tail = rest[i..];
            let close = slice_find(tail, "]");
            guard close > 0 && ty_dim_sfx(db, tail[1..close], file_id, one) else { return false; }
            i = add_i64(i, inc_i64(close));
        }
        out.sfx.push(one);
    }
    return true;
}

// The base of a type in canonical form: a primitive as written, a struct or
// an enum by its qualified name, which reads the same in any file, an alias
// of one of those as what it names. False for anything else: a generic
// type, a type parameter, varint, a name hiss does not find.
recursive fn ty_canon_base(db: const CompilerDb&, name: const u8[:], file_id: i32, depth: i32, out: TyText&) -> bool {
    guard depth < 8 else { return false; }
    let pk = ty_kind_from_prim_name_v2(name);
    if pk != TyKind.Unknown {
        guard pk != TyKind.Varint && pk != TyKind.Void else { return false; }
        return copy_bounded_str_checked(out.base, name);
    }
    let sym = find_symbol_in_file(db, file_id, name);
    guard sym >= 0 && sym < db.symbols.len else { return false; }
    let sk = db.symbols[sym].kind;
    if sk == SymKind.StructSym || sk == SymKind.EnumSym {
        let decl = db.symbols[sym].decl_node;
        guard decl >= 0 && decl < db.nodes.len && db.nodes[decl].gen_count == 0 else { return false; }
        out.sym = sym;
        return copy_bounded_str_checked(out.base, trim_ascii_ws(text_of(db, db.symbols[sym].qual_span)));
    }
    guard sk == SymKind.TypeAliasSym else { return false; }
    var t = TyText { .. };
    let tsp = db.symbols[sym].type_span;
    guard ty_parse_depth(db, text_of(db, tsp), tsp.file_id, inc_i32(depth), t) && !t.cq && t.sfx.len == 0 else { return false; }
    out.sym = t.sym;
    return copy_bounded_str_checked(out.base, t.base[..]);
}

recursive fn ty_parse_depth(db: const CompilerDb&, raw: const u8[:], file_id: i32, depth: i32, out: TyText&) -> bool {
    out.cq = false;
    out.base.clear();
    out.sym = -1;
    out.sfx.clear();
    var s = trim_ascii_ws(raw);
    if slice_starts_with(s, "const ") {
        out.cq = true;
        s = trim_ascii_ws(s[6..]);
    }
    let blen = ty_base_len(s);
    guard blen > 0 && ty_canon_base(db, s[..blen], file_id, depth, out) else { return false; }
    return ty_parse_sfx(db, s[blen..], file_id, out);
}

// A type written in a file, in canonical form; false where hiss has none.
fn ty_parse(db: const CompilerDb&, raw: const u8[:], file_id: i32, out: TyText&) -> bool {
    return ty_parse_depth(db, raw, file_id, 0, out);
}

fn ty_render(t: const TyText&, out: u8[..256]&) -> bool {
    out.clear();
    var ok = !t.cq || append_bounded_str_checked(out, "const ");
    ok = ok && append_bounded_str_checked(out, t.base[..]);
    for s in t.sfx { ok = ok && append_bounded_str_checked(out, s[..]); }
    return ok;
}

fn ty_prim(name: const u8[:]) -> TyText {
    var t = TyText { .. };
    copy_bounded_str(t.base, name);
    return t;
}

fn ty_last(t: const TyText&) -> const u8[:] {
    guard t.sfx.len > 0 else { return ""; }
    return t.sfx[dec_i64(t.sfx.len)][..];
}

fn ty_is_ref(t: const TyText&) -> bool { return ty_last(t) == "&"; }

fn ty_is_slice(t: const TyText&) -> bool { return ty_last(t) == "[:]"; }

// An array of any kind: what a slice parameter views whole (§3.10).
fn ty_is_array(t: const TyText&) -> bool { return t.sfx.len > 0 && !ty_is_ref(t) && !ty_is_slice(t); }

fn ty_is_int(t: const TyText&) -> bool {
    guard t.sfx.len == 0 else { return false; }
    let k = ty_kind_from_prim_name_v2(t.base[..]);
    return is_int_ty(k);
}

fn ty_is_float(t: const TyText&) -> bool { return t.sfx.len == 0 && (t.base[..] == "f32" || t.base[..] == "f64"); }

// The suffix `const` qualifies: the first reference or slice, else -1, the
// whole value (goose_spec.md §9.5).
fn ty_cq_layer(t: const TyText&) -> i64 {
    for i in t.sfx.len {
        if t.sfx[i][..] == "&" || t.sfx[i][..] == "[:]" { return i; }
    }
    return -1;
}

// Whether `const` qualifies the type itself, its outermost layer: what a
// parameter's constness is generic over (§9.5), and what goose's TopConstEq
// sets aside.
fn ty_cq_top(t: const TyText&) -> bool {
    guard t.cq else { return false; }
    let l = ty_cq_layer(t);
    return l < 0 || l == dec_i64(t.sfx.len);
}

// The type one layer in: what an array or slice holds, what a reference
// refers to. `const` goes with the layer it qualified.
fn ty_inner(t: const TyText&) -> TyText {
    var r = t;
    guard r.sfx.len > 0 else { return r; }
    if ty_cq_top(t) { r.cq = false; }
    r.sfx.pop();
    return r;
}

fn ty_ref_to(t: const TyText&) -> TyText {
    var r = t;
    if r.sfx.len < r.sfx.cap {
        var amp: u8[..16] = [];
        amp.push('&');
        r.sfx.push(amp);
    }
    return r;
}

// Equal but for the constness of the type itself (goose's TopConstEq).
fn ty_eq_top(a: const TyText&, b: const TyText&) -> bool {
    guard a.base[..] == b.base[..] && a.sfx.len == b.sfx.len else { return false; }
    for i in a.sfx.len {
        guard a.sfx[i][..] == b.sfx[i][..] else { return false; }
    }
    return (a.cq && !ty_cq_top(a)) == (b.cq && !ty_cq_top(b));
}

// The same type but for `const`.
fn ty_same_shape(a: const TyText&, b: const TyText&) -> bool {
    guard a.base[..] == b.base[..] && a.sfx.len == b.sfx.len else { return false; }
    for i in a.sfx.len {
        guard a.sfx[i][..] == b.sfx[i][..] else { return false; }
    }
    return true;
}

fn ty_eq(a: const TyText&, b: const TyText&) -> bool {
    return a.cq == b.cq && ty_eq_top(a, b);
}

// What an argument is to inference (goose's TryMatch): a value of a type,
// which binds; an integer or a float constant, which adapts to the type the
// others give (§3.1, §6.3); `[]` or `null`, which binds nothing; or a value
// whose type hiss is not sure of.
const ARG_TYPED:   u8 = 0;
const ARG_INT:     u8 = 1;
const ARG_FLOAT:   u8 = 2;
const ARG_NOTHING: u8 = 3;
const ARG_UNKNOWN: u8 = 4;

struct ArgTy {
    kind:   u8 = ARG_UNKNOWN,
    ty:     TyText,
    lvalue: bool = false,
}

fn arg_unknown() -> ArgTy { return ArgTy { kind: ARG_UNKNOWN, ty: TyText { .. }, .. }; }

fn arg_of_kind(k: u8) -> ArgTy { return ArgTy { kind: k, ty: TyText { .. }, .. }; }

fn arg_typed(t: TyText, lvalue: bool) -> ArgTy { return ArgTy { kind: ARG_TYPED, ty: t, lvalue: lvalue }; }

// An argument of a type written in a file: typed where hiss reads the type.
fn arg_written(db: const CompilerDb&, sp: Span, lvalue: bool) -> ArgTy {
    var t = TyText { .. };
    guard trim_ascii_ws(text_of(db, sp)).len > 0 && ty_parse(db, text_of(db, sp), sp.file_id, t) else { return arg_unknown(); }
    return arg_typed(t, lvalue);
}

fn prim_name_of(k: TyKind) -> const u8[:] {
    if k == TyKind.Bool { return "bool"; }
    if k == TyKind.I8 { return "i8"; }
    if k == TyKind.I16 { return "i16"; }
    if k == TyKind.I32 { return "i32"; }
    if k == TyKind.I64 { return "i64"; }
    if k == TyKind.U8 { return "u8"; }
    if k == TyKind.U16 { return "u16"; }
    if k == TyKind.U32 { return "u32"; }
    if k == TyKind.U64 { return "u64"; }
    if k == TyKind.F32 { return "f32"; }
    if k == TyKind.F64 { return "f64"; }
    return "";
}

// A value of the scalar type the sema recorded on a node, where it is one.
fn arg_recorded_scalar(db: const CompilerDb&, n: i32) -> ArgTy {
    let name = prim_name_of(db.nodes[n].ty_kind);
    guard name.len > 0 else { return arg_unknown(); }
    return arg_typed(ty_prim(name), false);
}

// What an operand is to inference: a constant (a literal, an untyped named
// constant, an operation on constants: goose's CK_INT and CK_FLT), a value
// that adapts as a constant does without being one (`1 << k`, flexint;
// `n * 0.5`, litfloat, §6.1, §6.3), or a typed value.
const OPND_CONST: u8 = 0;
const OPND_FLEX:  u8 = 1;
const OPND_TYPED: u8 = 2;

fn is_shift_op(op: u8) -> bool { return op == TOK_SHL || op == TOK_SHR; }

recursive fn has_float_constant(db: const CompilerDb&, n: i32) -> bool {
    guard n >= 0 && n < db.nodes.len else { return false; }
    let k = db.nodes[n].kind;
    if k == AstKind.FloatLit { return true; }
    guard k == AstKind.BinaryExpr || k == AstKind.UnaryExpr else { return false; }
    var c = db.nodes[n].first;
    for step in 2 {
        guard c >= 0 && c < db.nodes.len else { break; }
        if has_float_constant(db, c) { return true; }
        c = db.nodes[c].next;
    }
    return false;
}

recursive fn operand_class(db: const CompilerDb&, n: i32, depth: i32) -> u8 {
    guard depth < 32 && n >= 0 && n < db.nodes.len else { return OPND_FLEX; }
    let k = db.nodes[n].kind;
    if k == AstKind.IntLit || k == AstKind.CharLit || k == AstKind.FloatLit { return OPND_CONST; }
    if k == AstKind.Ident && db.nodes[n].ty_kind == TyKind.IntLit { return OPND_CONST; }
    if k == AstKind.UnaryExpr {
        let c = operand_class(db, db.nodes[n].first, inc_i32(depth));
        return if c == OPND_CONST && db.nodes[n].op_tok == TOK_TILDE { OPND_FLEX } else { c };
    }
    if k == AstKind.BinaryExpr { return binary_operand_class(db, n, depth); }
    let a = arg_ty_depth(db, n, inc_i32(depth));
    return if a.kind == ARG_TYPED { OPND_TYPED } else { OPND_FLEX };
}

// A binary operation's class: a shift takes its left operand's (a typed
// count does not make `1 << k` typed); otherwise typed where a typed operand
// meets another typed one or a constant, a constant of constants, and a
// float literal beside integers a float of literals (litfloat) unless a
// typed float operand gives the type.
recursive fn binary_operand_class(db: const CompilerDb&, n: i32, depth: i32) -> u8 {
    let l = db.nodes[n].first;
    let r = if l >= 0 { db.nodes[l].next } else { -1 };
    let lc = operand_class(db, l, inc_i32(depth));
    let rc = operand_class(db, r, inc_i32(depth));
    if is_shift_op(db.nodes[n].op_tok) {
        return if lc == OPND_TYPED { OPND_TYPED } else if lc == OPND_CONST && rc == OPND_CONST { OPND_CONST } else { OPND_FLEX };
    }
    if lc == OPND_CONST && rc == OPND_CONST { return OPND_CONST; }
    let float_lit = has_float_constant(db, l) || has_float_constant(db, r);
    let typed = (lc == OPND_TYPED || rc == OPND_TYPED) && lc != OPND_FLEX && rc != OPND_FLEX;
    let float_typed = typed_float_leaf(db, l) || typed_float_leaf(db, r);
    return if typed && (!float_lit || float_typed) { OPND_TYPED } else { OPND_FLEX };
}

fn typed_float_leaf(db: const CompilerDb&, n: i32) -> bool {
    guard n >= 0 && n < db.nodes.len && db.nodes[n].kind != AstKind.BinaryExpr && db.nodes[n].kind != AstKind.UnaryExpr else { return false; }
    let a = arg_ty_depth(db, n, 1);
    return a.kind == ARG_TYPED && ty_is_float(a.ty);
}

fn is_bool_op(op: u8) -> bool {
    return op == TOK_EQ || op == TOK_NE || op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE
        || op == TOK_ANDAND || op == TOK_OROR || op == TOK_BANG;
}

// An operation: a comparison or a logical one is a bool; on a typed value
// (operand_class) the type the sema recorded; a constant one an integer or
// a float constant; one that adapts without being a constant, unknown.
fn op_arg_ty(db: const CompilerDb&, n: i32) -> ArgTy {
    let op = db.nodes[n].op_tok;
    if is_bool_op(op) { return arg_typed(ty_prim("bool"), false); }
    guard !(db.nodes[n].kind == AstKind.UnaryExpr && op == TOK_AMP) else { return arg_unknown(); }
    let c = operand_class(db, n, 0);
    if c == OPND_CONST { return arg_of_kind(if has_float_constant(db, n) { ARG_FLOAT } else { ARG_INT }); }
    guard c == OPND_TYPED else { return arg_unknown(); }
    return arg_recorded_scalar(db, n);
}

fn int_lit_is_wide(db: const CompilerDb&, n: i32) -> bool {
    return db.nodes[n].has_const && db.nodes[n].const_val > 9223372036854775807;
}

// A local without a written type is what its initializer makes it: a
// struct literal's struct, a cast's type, a call's result, an integer
// literal's i64 (u64 past i64.max); otherwise the scalar the sema
// recorded. A float one may adapt as a float literal does (§6.3), and a
// place's value may be a reference (§3.8): both unknown.
recursive fn untyped_local_ty(db: const CompilerDb&, decl: i32, ident: i32, depth: i32) -> ArgTy {
    let init = db.nodes[decl].first;
    guard init >= 0 && init < db.nodes.len else { return arg_unknown(); }
    let k = db.nodes[init].kind;
    if k == AstKind.StructLit {
        var a = struct_lit_arg_ty(db, init);
        a.lvalue = a.kind == ARG_TYPED;
        return a;
    }
    if k == AstKind.IntLit { return arg_typed(ty_prim(if int_lit_is_wide(db, init) { "u64" } else { "i64" }), true); }
    if k == AstKind.CastExpr || k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        var a = arg_ty_depth(db, init, inc_i32(depth));
        guard a.kind == ARG_TYPED && !ty_is_ref(a.ty) else { return arg_unknown(); }
        a.lvalue = true;
        return a;
    }
    if k == AstKind.Ident || k == AstKind.FieldExpr || k == AstKind.IndexExpr { return place_local_ty(db, init, depth); }
    var a = arg_recorded_scalar(db, ident);
    guard a.kind == ARG_TYPED && !ty_is_float(a.ty) else { return arg_unknown(); }
    a.lvalue = true;
    return a;
}

// A local without a written type bound to a place (`let m = p.mark;`)
// copies a fixed-size value, and what a reference refers to where that is
// fixed-size (§3.8, §4.1); a non-fixed one it binds by reference, which
// hiss leaves unknown, as it does a float, which may adapt.
recursive fn place_local_ty(db: const CompilerDb&, init: i32, depth: i32) -> ArgTy {
    var a = arg_ty_depth(db, init, inc_i32(depth));
    guard a.kind == ARG_TYPED else { return arg_unknown(); }
    if ty_is_ref(a.ty) { a.ty = ty_inner(a.ty); }
    guard ty_fixed_size(db, a.ty, 0) && !ty_is_float(a.ty) else { return arg_unknown(); }
    if ty_cq_top(a.ty) { a.ty.cq = false; }
    a.lvalue = true;
    return a;
}

// The loop around an identifier whose binder list holds `binder`, or -1.
fn for_of_binder(db: const CompilerDb&, ident: i32, binder: i32) -> i32 {
    var cur = db.nodes[ident].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && db.nodes[cur].kind != AstKind.FnDecl else { return -1; }
        if db.nodes[cur].kind == AstKind.ForStmt {
            var b = db.nodes[cur].extra_start;
            for k in db.nodes[cur].extra_count {
                guard b >= 0 && b < db.nodes.len else { break; }
                if b == binder { return cur; }
                b = db.nodes[b].next;
            }
        }
        cur = db.nodes[cur].parent;
    }
    return -1;
}

// A loop's binder: a scalar the sema recorded, or an element of a struct
// copied (fixed-size, not `for &x`), where the sema recorded that struct.
fn for_binder_ty(db: const CompilerDb&, for_n: i32, ident: i32) -> ArgTy {
    guard (db.nodes[for_n].flags & FOR_FLAG_REF) == 0 else { return arg_unknown(); }
    let k = db.nodes[ident].ty_kind;
    let sym = db.nodes[ident].ty_sym;
    if k == TyKind.Struct && sym >= 0 && sym < db.symbols.len {
        var t = TyText { .. };
        guard copy_bounded_str_checked(t.base, trim_ascii_ws(text_of(db, db.symbols[sym].qual_span))) else { return arg_unknown(); }
        t.sym = sym;
        guard ty_fixed_size(db, t, 0) else { return arg_unknown(); }
        return arg_typed(t, true);
    }
    var a = arg_recorded_scalar(db, ident);
    a.lvalue = true;
    return a;
}

// A local: its written type, else what untyped_local_ty says; `let x .=`
// binds a reference, and several names one call's results, both unknown.
fn local_arg_ty(db: const CompilerDb&, sym: i32, ident: i32, depth: i32) -> ArgTy {
    let decl = db.symbols[sym].decl_node;
    guard decl >= 0 && decl < db.nodes.len else { return arg_unknown(); }
    let dk = db.nodes[decl].kind;
    if dk == AstKind.ForStmt { return for_binder_ty(db, decl, ident); }
    if dk == AstKind.ParamDecl {
        // A loop's binders are the ParamDecls of its binder list.
        let for_n = for_of_binder(db, ident, decl);
        guard for_n >= 0 && (db.nodes[decl].extra_flags & PARAM_FLAG_VAR) == 0 else { return arg_unknown(); }
        if trim_ascii_ws(text_of(db, db.nodes[decl].aux_span)).len > 0 { return arg_written(db, db.nodes[decl].aux_span, true); }
        return for_binder_ty(db, for_n, ident);
    }
    guard dk == AstKind.LetDecl && (db.nodes[decl].extra_flags & LET_FLAG_MULTI) == 0 && db.nodes[decl].op_tok != TOK_REBIND else {
        return arg_unknown();
    }
    let tsp = db.nodes[decl].aux_span;
    if trim_ascii_ws(text_of(db, tsp)).len > 0 { return arg_written(db, tsp, true); }
    return untyped_local_ty(db, decl, ident, depth);
}

// A global: its written type; untyped, a named constant, which adapts as
// its value would (§3.1), or a string.
fn global_arg_ty(db: const CompilerDb&, sym: i32) -> ArgTy {
    let tsp = db.symbols[sym].type_span;
    if trim_ascii_ws(text_of(db, tsp)).len > 0 { return arg_written(db, tsp, true); }
    let decl = db.symbols[sym].decl_node;
    let init = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    guard init >= 0 && init < db.nodes.len else { return arg_unknown(); }
    if db.nodes[init].ty_kind == TyKind.IntLit { return arg_of_kind(ARG_INT); }
    let it = trim_ascii_ws(text_of(db, db.nodes[init].span));
    if db.nodes[init].kind == AstKind.StringLit || (it.len >= 2 && it[0] == '"') { return arg_typed(string_lit_ty(), true); }
    return arg_unknown();
}

fn string_lit_ty() -> TyText {
    var t = ty_prim("u8");
    t.cq = true;
    var s: u8[..16] = [];
    copy_bounded_str(s, "[:]");
    t.sfx.push(s);
    return t;
}

fn ident_arg_ty(db: const CompilerDb&, n: i32, depth: i32) -> ArgTy {
    let name = trim_ascii_ws(text_of(db, db.nodes[n].span));
    // A string literal is a read-only byte slice (goose's NaturalType).
    if name.len >= 2 && name[0] == '"' { return arg_typed(string_lit_ty(), false); }
    let sym = db.nodes[n].ref_sym;
    guard sym >= 0 && sym < db.symbols.len else { return arg_unknown(); }
    let sk = db.symbols[sym].kind;
    if sk == SymKind.ParamSym { return arg_written(db, db.symbols[sym].type_span, true); }
    if sk == SymKind.LocalSym { return local_arg_ty(db, sym, n, depth); }
    if sk == SymKind.ConstSym { return global_arg_ty(db, sym); }
    return arg_unknown();
}

// A field: of a struct value, through a reference to one, or `.len` and
// `.cap` of an array (an i64). A field of storage is storage.
fn field_arg_ty(db: const CompilerDb&, n: i32, depth: i32) -> ArgTy {
    if db.nodes[n].ty_kind == TyKind.Enum && db.nodes[n].ty_sym >= 0 {
        var t = TyText { .. };
        let qn = trim_ascii_ws(text_of(db, db.symbols[db.nodes[n].ty_sym].qual_span));
        guard copy_bounded_str_checked(t.base, qn) else { return arg_unknown(); }
        t.sym = db.nodes[n].ty_sym;
        return arg_typed(t, false);
    }
    let fname = trim_ascii_ws(text_of(db, db.nodes[n].aux_span));
    let b = arg_ty_depth(db, db.nodes[n].first, inc_i32(depth));
    guard b.kind == ARG_TYPED else { return arg_unknown(); }
    let through_ref = ty_is_ref(b.ty);
    let bt = if through_ref { ty_inner(b.ty) } else { b.ty };
    if (fname == "len" || fname == "cap") && (ty_is_array(bt) || ty_is_slice(bt)) { return arg_typed(ty_prim("i64"), false); }
    guard bt.sfx.len == 0 && bt.sym >= 0 && db.symbols[bt.sym].kind == SymKind.StructSym else { return arg_unknown(); }
    let f, _ = find_struct_field(db, bt.sym, fname);
    guard f >= 0 else { return arg_unknown(); }
    return arg_written(db, db.nodes[f].aux_span, b.lvalue || through_ref);
}

// An element of an array or a slice, which is storage.
fn index_arg_ty(db: const CompilerDb&, n: i32, depth: i32) -> ArgTy {
    let b = arg_ty_depth(db, db.nodes[n].first, inc_i32(depth));
    guard b.kind == ARG_TYPED else { return arg_unknown(); }
    let bt = if ty_is_ref(b.ty) { ty_inner(b.ty) } else { b.ty };
    guard ty_is_array(bt) || ty_is_slice(bt) else { return arg_unknown(); }
    return arg_typed(ty_inner(bt), true);
}

// `a[i..j]`: a slice of a's elements, read-only where a is a read-only
// slice or what a read-only reference refers to (§9.5).
fn slice_arg_ty(db: const CompilerDb&, n: i32, depth: i32) -> ArgTy {
    let b = arg_ty_depth(db, db.nodes[n].first, inc_i32(depth));
    guard b.kind == ARG_TYPED else { return arg_unknown(); }
    let ro_ref = ty_is_ref(b.ty) && ty_cq_top(b.ty);
    let bt = if ty_is_ref(b.ty) { ty_inner(b.ty) } else { b.ty };
    guard ty_is_array(bt) || ty_is_slice(bt) else { return arg_unknown(); }
    let ro = ro_ref || (ty_is_slice(bt) && ty_cq_top(bt));
    var t = ty_inner(bt);
    guard !t.cq && t.sfx.len < t.sfx.cap else { return arg_unknown(); }
    var s: u8[..16] = [];
    copy_bounded_str(s, "[:]");
    t.sfx.push(s);
    t.cq = ro;
    return arg_typed(t, false);
}

// The single result type a function declares, read where it is declared.
fn fn_result_span(db: const CompilerDb&, fn_n: i32) -> Span, bool {
    if db.nodes[fn_n].ret_count > 1 { return Span { .. }, false; }
    if db.nodes[fn_n].ret_count == 1 {
        let r = db.nodes[fn_n].ret_start;
        guard r >= 0 && r < db.nodes.len else { return Span { .. }, false; }
        return db.nodes[r].span, true;
    }
    let raw = trim_ascii_ws(text_of(db, db.nodes[fn_n].aux_span));
    guard raw.len > 0 && raw != "void" && slice_find(raw, ",") < 0 else { return Span { .. }, false; }
    return db.nodes[fn_n].aux_span, true;
}

// A call's result: what the function it calls declares, where the sema
// recorded a value of that kind; a builtin's scalar result.
fn call_arg_ty(db: const CompilerDb&, n: i32) -> ArgTy {
    let sym = db.nodes[n].ref_sym;
    let callee = if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.FnSym { db.symbols[sym].decl_node } else { -1 };
    if callee < 0 || callee >= db.nodes.len || db.nodes[callee].kind != AstKind.FnDecl {
        return arg_recorded_scalar(db, n);
    }
    guard !is_generic_template(db, callee) else { return arg_unknown(); }
    let sp, ok = fn_result_span(db, callee);
    guard ok else { return arg_unknown(); }
    let a = arg_written(db, sp, false);
    guard a.kind == ARG_TYPED && recorded_agrees(db, n, a.ty) else { return arg_unknown(); }
    return a;
}

// Whether the kind the sema recorded on a node is the kind of a type: where
// hiss's own overload pick took another function, the two disagree.
fn recorded_agrees(db: const CompilerDb&, n: i32, t: const TyText&) -> bool {
    let k = db.nodes[n].ty_kind;
    if t.sfx.len == 0 && t.sym < 0 { return prim_name_of(k) == t.base[..]; }
    if t.sfx.len == 0 { return (k == TyKind.Struct || k == TyKind.Enum) && db.nodes[n].ty_sym == t.sym; }
    return k != TyKind.Unknown && k != TyKind.Unsupported;
}

// A struct literal: a value of its struct (not a variant's literal).
fn struct_lit_arg_ty(db: const CompilerDb&, n: i32) -> ArgTy {
    var t = TyText { .. };
    let sp = db.nodes[n].span;
    guard ty_parse(db, text_of(db, sp), sp.file_id, t) && t.sfx.len == 0 && t.sym >= 0 && db.symbols[t.sym].kind == SymKind.StructSym else { return arg_unknown(); }
    return arg_typed(t, false);
}

fn lit_arg_ty(db: const CompilerDb&, n: i32) -> ArgTy {
    let k = db.nodes[n].kind;
    if k == AstKind.IntLit || k == AstKind.CharLit { return arg_of_kind(ARG_INT); }
    if k == AstKind.FloatLit { return arg_of_kind(ARG_FLOAT); }
    if k == AstKind.NullLit || (k == AstKind.ArrayLit && db.nodes[n].first < 0) { return arg_of_kind(ARG_NOTHING); }
    if k == AstKind.BoolLit { return arg_typed(ty_prim("bool"), false); }
    if k == AstKind.StringLit { return arg_typed(string_lit_ty(), false); }
    return arg_unknown();
}

fn is_lit_kind(k: AstKind) -> bool {
    return k == AstKind.IntLit || k == AstKind.CharLit || k == AstKind.FloatLit || k == AstKind.NullLit
        || k == AstKind.ArrayLit || k == AstKind.BoolLit || k == AstKind.StringLit;
}

// What an argument is to inference. Anything not listed (an array literal
// with elements, a conditional, a block, `&x`) is unknown.
recursive fn arg_ty_depth(db: const CompilerDb&, n: i32, depth: i32) -> ArgTy {
    guard depth < 16 && n >= 0 && n < db.nodes.len else { return arg_unknown(); }
    let k = db.nodes[n].kind;
    if is_lit_kind(k) { return lit_arg_ty(db, n); }
    if k == AstKind.Ident { return ident_arg_ty(db, n, depth); }
    if k == AstKind.FieldExpr { return field_arg_ty(db, n, depth); }
    if k == AstKind.IndexExpr { return index_arg_ty(db, n, depth); }
    if k == AstKind.SliceExpr { return slice_arg_ty(db, n, depth); }
    if k == AstKind.CastExpr { return arg_written(db, db.nodes[n].aux_span, false); }
    if k == AstKind.StructLit { return struct_lit_arg_ty(db, n); }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { return call_arg_ty(db, n); }
    if k == AstKind.BinaryExpr || k == AstKind.UnaryExpr { return op_arg_ty(db, n); }
    return arg_unknown();
}

fn arg_ty(db: const CompilerDb&, n: i32) -> ArgTy {
    return arg_ty_depth(db, n, 0);
}

// A function goose instantiates per call: one with type parameters, or with
// a parameter of no written type (§7.1).
fn is_generic_template(db: const CompilerDb&, fn_n: i32) -> bool {
    guard fn_n >= 0 && fn_n < db.nodes.len && db.nodes[fn_n].kind == AstKind.FnDecl else { return false; }
    if db.nodes[fn_n].gen_count > 0 { return true; }
    var p = db.nodes[fn_n].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl && trim_ascii_ws(text_of(db, db.nodes[p].aux_span)).len == 0 { return true; }
        p = db.nodes[p].next;
    }
    return false;
}

// How a parameter's written type mentions the type parameters: not at all
// (a concrete type), as `T`, `T&` or `const T&`, `T[:]` or `const T[:]`,
// `T[N]` or `T[..N]`, or any other way (a generic struct's instance,
// `T[>..]&`, two of them), which hiss does not match against an argument.
const PAT_NONE:  u8 = 0;
const PAT_BARE:  u8 = 1;
const PAT_REF:   u8 = 2;
const PAT_SLICE: u8 = 3;
const PAT_ARRAY: u8 = 4;
const PAT_OTHER: u8 = 5;

struct ParamPat {
    pat:   u8       = PAT_NONE,
    which: i64      = -1,
    cq:    bool     = false,
    arr:   u8[..16] = [],
}

// How many times the names occur in a type as identifiers of their own (not
// `ns::T`), and the last one that does.
fn count_name_uses(raw: const u8[:], names: const u8[..64][>..]&) -> i32, i64 {
    var uses:  i32 = 0;
    var which: i64 = -1;
    var i:     i64 = 0;
    for step in inc_i64(raw.len) {
        guard i < raw.len else { break; }
        if !ty_ident_byte(raw[i]) {
            i = inc_i64(i);
            continue;
        }
        var j = i;
        for k in raw.len {
            guard j < raw.len && ty_ident_byte(raw[j]) else { break; }
            j = inc_i64(j);
        }
        let qualified = i >= 2 && raw[dec_i64(i)] == ':' && raw[sub_i64(i, 2)] == ':';
        for ni in names.len {
            if !qualified && names[ni][..] == raw[i..j] {
                uses = inc_i32(uses);
                which = ni;
            }
        }
        i = j;
    }
    return uses, which;
}

fn param_pattern(db: const CompilerDb&, raw: const u8[:], file_id: i32, names: const u8[..64][>..]&) -> ParamPat {
    var pp = ParamPat { .. };
    let uses, which = count_name_uses(raw, names);
    pp.which = which;
    if uses == 0 { return pp; }
    pp.pat = PAT_OTHER;
    guard uses == 1 else { return pp; }
    var t = trim_ascii_ws(raw);
    pp.cq = slice_starts_with(t, "const ");
    if pp.cq { t = trim_ascii_ws(t[6..]); }
    var s: u8[..128] = [];
    for b in t {
        if b != ' ' && b != '\t' && s.len < s.cap { s.push(b); }
    }
    let g = names[which][..];
    guard slice_starts_with(s[..], g) else { return pp; }
    let rest = s[g.len..];
    if rest == "" && !pp.cq { pp.pat = PAT_BARE; }
    else if rest == "&" { pp.pat = PAT_REF; }
    else if rest == "[:]" { pp.pat = PAT_SLICE; }
    else if !pp.cq && rest.len > 2 && rest[0] == '[' && slice_find(rest[1..], "[") < 0 && slice_find(rest, "]") == dec_i64(rest.len)
        && ty_dim_sfx(db, rest[1..dec_i64(rest.len)], file_id, pp.arr) && slice_find(pp.arr[..], "..]") < 0 && pp.arr[..] != "[]" && pp.arr[..] != "[:]" {
        pp.pat = PAT_ARRAY;
    }
    return pp;
}

// How an argument meets its parameter, and how a candidate meets the call
// (its worst argument, goose_spec.md §7.1): exactly (goose's TopConstEq), by
// coercion (widening, a whole array viewed as a slice, a literal's fit, a
// reference read as its value), not at all (goose does not consider it),
// or hiss cannot tell.
const FIT_EXACT:  i32 = 0;
const FIT_COERCE: i32 = 2;
const FIT_FAIL:   i32 = 3;
const FIT_UNSURE: i32 = 4;

fn worse_fit(a: i32, b: i32) -> i32 { return if b > a { b } else { a }; }

// What a typed argument binds a pattern's type parameter to (goose's
// UnifyArg): a bare T the argument's own type, a reference staying one; T&
// the storage an lvalue is, or what a reference refers to; T[:] the
// elements of a slice or of an array (viewed whole, §3.10), through a
// reference too; T[N] the elements of an array of that kind and size.
fn bind_typed(pp: const ParamPat&, a: const ArgTy&, out: TyText&) -> i32 {
    if pp.pat == PAT_BARE {
        out = a.ty;
        return FIT_EXACT;
    }
    if pp.pat == PAT_REF {
        if ty_is_ref(a.ty) {
            out = ty_inner(a.ty);
            return FIT_EXACT;
        }
        guard a.lvalue else { return FIT_FAIL; }
        out = a.ty;
        return FIT_EXACT;
    }
    let v = if ty_is_ref(a.ty) { ty_inner(a.ty) } else { a.ty };
    guard ty_is_slice(v) || ty_is_array(v) else { return FIT_FAIL; }
    if pp.pat == PAT_ARRAY && ty_last(v) != pp.arr[..] {
        // Of another kind, or a fixed one of another size, it does not fit;
        // a limited one of another capacity may be built from it (§4.2).
        let fixed = ty_is_fixed(v);
        let pat_fixed = pp.arr.len > 2 && pp.arr[1] >= '0' && pp.arr[1] <= '9';
        let same_kind = ty_is_array(v) && fixed == pat_fixed && slice_starts_with(ty_last(v), "[..") == slice_starts_with(pp.arr[..], "[..");
        return if same_kind && !fixed { FIT_UNSURE } else { FIT_FAIL };
    }
    out = ty_inner(v);
    return FIT_EXACT;
}

// A pattern's parameter type with its type parameter bound to t.
fn pattern_type(pp: const ParamPat&, t: const TyText&) -> TyText {
    guard pp.pat != PAT_BARE else { return t; }
    var r = t;
    var s: u8[..16] = [];
    if pp.pat == PAT_REF { s.push('&'); }
    else if pp.pat == PAT_SLICE { copy_bounded_str(s, "[:]"); }
    else { copy_bounded_str(s, pp.arr[..]); }
    if r.sfx.len < r.sfx.cap { r.sfx.push(s); }
    if pp.cq { r.cq = true; }
    return r;
}

fn widens_to(a: const TyText&, p: const TyText&) -> bool {
    return ty_is_int(a) && ty_is_int(p) && can_implicitly_widen(ty_kind_from_prim_name_v2(a.base[..]), ty_kind_from_prim_name_v2(p.base[..]));
}

// How a typed argument meets a parameter of type p. A reference parameter
// takes storage (an lvalue, or what a reference refers to), §4.1.
recursive fn typed_fit(a: const ArgTy&, p: const TyText&) -> i32 {
    let a_in = ty_inner(a.ty);
    let p_in = ty_inner(p);
    if ty_is_ref(p) {
        let pointee = if ty_is_ref(a.ty) { a_in } else { a.ty };
        guard ty_is_ref(a.ty) || a.lvalue else { return FIT_FAIL; }
        if ty_eq(pointee, p_in) { return FIT_EXACT; }
        // Another type's storage no reference parameter takes; where only
        // `const` tells them apart, hiss does not say.
        return if ty_same_shape(pointee, p_in) { FIT_UNSURE } else { FIT_FAIL };
    }
    // A reference meets a value parameter as what it refers to: goose's
    // UnifyArg, failing the reference, retries the pointee, which meets it
    // as that storage would (exactly, `h(r)` with `r: Key&` for `h(k: Key)`).
    if ty_is_ref(a.ty) {
        let d = ArgTy { kind: ARG_TYPED, ty: a_in, lvalue: true };
        return typed_fit(d, p);
    }
    if ty_eq_top(a.ty, p) { return FIT_EXACT; }
    let a_agg = a.ty.sfx.len > 0;
    guard a_agg == (p.sfx.len > 0) else { return FIT_FAIL; }
    guard a_agg else { return scalar_fit(a.ty, p); }
    // Arrays and slices: of other elements no array converts.
    if !ty_eq(a_in, p_in) { return if a_in.base[..] != p_in.base[..] || a_in.sfx.len != p_in.sfx.len { FIT_FAIL } else { FIT_UNSURE }; }
    if ty_is_slice(p) { return FIT_COERCE; }
    if ty_is_fixed(p) && ty_is_fixed(a.ty) { return FIT_FAIL; }
    return FIT_UNSURE;
}

// A fixed-size array, `T[N]`.
fn ty_is_fixed(t: const TyText&) -> bool {
    let l = ty_last(t);
    return l.len > 2 && l[1] >= '0' && l[1] <= '9';
}

// How a scalar, a struct or an enum meets another such parameter type: an
// integer widens (§6.3), an f32 converts to an f64; a narrower one, another
// struct or enum do not fit. An integer converting to a float, the last
// resort (§7.1), hiss does not rank.
fn scalar_fit(a: const TyText&, p: const TyText&) -> i32 {
    if widens_to(a, p) { return FIT_COERCE; }
    if ty_is_int(a) && ty_is_int(p) { return FIT_FAIL; }
    // An f32 converts to an f64 (§6.3); an f64 to an f32 never implicitly.
    if ty_is_float(a) && ty_is_float(p) { return if a.base[..] == "f32" { FIT_COERCE } else { FIT_FAIL }; }
    if a.sym >= 0 || p.sym >= 0 { return FIT_FAIL; }
    if a.base[..] == "bool" || p.base[..] == "bool" { return FIT_FAIL; }
    return FIT_UNSURE;
}

// How a constant argument meets a parameter of type p: an integer one an
// integer type (exactly only i64, its own type), a float one a float type
// (exactly only f64), `[]` an array or a slice. An integer meeting a float
// converts, the last resort (§7.1), which hiss does not rank.
fn constant_fit(kind: u8, p: const TyText&) -> i32 {
    if kind == ARG_INT {
        if ty_is_int(p) { return if p.base[..] == "i64" { FIT_EXACT } else { FIT_COERCE }; }
        return if ty_is_float(p) { FIT_UNSURE } else { FIT_FAIL };
    }
    if kind == ARG_FLOAT {
        if ty_is_float(p) { return if p.base[..] == "f64" { FIT_EXACT } else { FIT_COERCE }; }
        return FIT_FAIL;
    }
    return if ty_is_array(p) || ty_is_slice(p) { FIT_COERCE } else { FIT_UNSURE };
}

fn arg_fit(a: const ArgTy&, p: const TyText&) -> i32 {
    if a.kind == ARG_TYPED { return typed_fit(a, p); }
    if a.kind == ARG_UNKNOWN { return FIT_UNSURE; }
    return constant_fit(a.kind, p);
}

// A candidate function of a call, as goose's TryMatch weighs it: how it
// meets the call, why hiss cannot tell, and what a generic one's type
// parameters (then its untyped parameters, in order) are bound to.
struct CandMatch {
    fn_node: i32  = -1,
    generic: bool = false,
    fit:     i32  = FIT_FAIL,
    // Bound, but how well it meets the call hiss cannot tell: fine where it
    // is the only function that may take the call.
    rank_unsure: bool         = false,
    why:         u8[..120]    = [],
    detail:      u8[..80]     = [],
    vals:        TyText[..16] = [],
    uvals:       TyText[..16] = [],
    // The type parameters the call's function values take, in order: those
    // no parameter's type names, which no argument binds (§7.6).
    fvs: i32[..8] = [],
}

// Marks a candidate one hiss cannot weigh: why (a category of reasons) and
// about what.
fn cand_unsure(m: CandMatch&, why: const u8[:], detail: const u8[:]) {
    m.fit = FIT_UNSURE;
    copy_bounded_str(m.why, why);
    copy_bounded_str(m.detail, detail);
}

fn gen_param_names(db: const CompilerDb&, fn_n: i32, out: u8[..64][>..]&) -> u8 {
    out.clear();
    var flags: u8 = 0;
    var g = db.nodes[fn_n].gen_start;
    for step in db.nodes[fn_n].gen_count {
        guard g >= 0 && g < db.nodes.len else { break; }
        var b: u8[..64] = [];
        copy_bounded_str(b, trim_ascii_ws(text_of(db, db.nodes[g].span)));
        out.push(b);
        flags = flags | db.nodes[g].extra_flags;
        g = db.nodes[g].next;
    }
    return flags;
}

fn fn_params(db: const CompilerDb&, fn_n: i32, out: i32[>..]&) {
    out.clear();
    var p = db.nodes[fn_n].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl { out.push(p); }
        p = db.nodes[p].next;
    }
}

// Whether a type's values are fixed-size (goose_spec.md §1.1): a scalar, a
// reference, a slice, a fixed or limited array of fixed-size elements, a
// struct of fixed-size fields. A root struct, an enum, a variable or a
// resizable array hiss takes for not.
recursive fn ty_fixed_size(db: const CompilerDb&, t: const TyText&, depth: i32) -> bool {
    guard depth < 8 else { return false; }
    var i = t.sfx.len;
    for step in t.sfx.len {
        guard i > 0 else { break; }
        let s = t.sfx[dec_i64(i)][..];
        if s == "&" || s == "[:]" { return true; }
        let sized = (s.len > 2 && s[1] >= '0' && s[1] <= '9') || (slice_starts_with(s, "[..") && s.len > 4);
        guard sized else { return false; }
        i = dec_i64(i);
    }
    guard t.sym >= 0 else { return true; }
    guard db.symbols[t.sym].kind == SymKind.StructSym else { return false; }
    let decl = db.symbols[t.sym].decl_node;
    guard (db.nodes[decl].extra_flags & STRUCT_FLAG_ROOT) == 0 else { return false; }
    var f = db.nodes[decl].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            var ft = TyText { .. };
            let fsp = db.nodes[f].aux_span;
            guard ty_parse(db, text_of(db, fsp), fsp.file_id, ft) && ty_fixed_size(db, ft, inc_i32(depth)) else { return false; }
        }
        f = db.nodes[f].next;
    }
    return true;
}

// An untyped parameter's type is its argument's (§7.1). A fixed-size value
// is copied, a reference stays one, and so does a temporary passed on; a
// non-fixed variable, field or element binds by reference (§4.1), which
// lets the function write through it: hiss does not take that.
fn untyped_takes(db: const CompilerDb&, a: const ArgTy&) -> bool {
    return !a.lvalue || ty_fixed_size(db, a.ty, 0);
}

// Binds what the typed arguments say: each untyped parameter, and each type
// parameter a pattern mentions (goose binds the typed arguments first, in
// order; a constant adapts after them, §7.7). False once the match is
// decided: it fails, or hiss cannot tell.
fn bind_typed_args(db: const CompilerDb&, params: const i32[>..]&, names: const u8[..64][>..]&, args: const ArgTy[..32]&, m: CandMatch&, bound: bool[..16]&) -> bool {
    for i in args.len {
        let p = params[i];
        let raw = trim_ascii_ws(text_of(db, db.nodes[p].aux_span));
        let a = args[i];
        if raw.len == 0 {
            if a.kind == ARG_INT || a.kind == ARG_FLOAT { cand_unsure(m, "generic call whose untyped parameter only a literal types", ""); return false; }
            if a.kind == ARG_NOTHING { m.fit = FIT_FAIL; return false; }
            if a.kind != ARG_TYPED { cand_unsure(m, "generic call with an argument of a type hiss does not infer", ""); return false; }
            if !untyped_takes(db, a) { cand_unsure(m, "generic call passing a non-fixed variable by reference to an untyped parameter", ""); return false; }
            m.uvals.push(a.ty);
            continue;
        }
        let pp = param_pattern(db, raw, db.nodes[p].aux_span.file_id, names);
        if pp.pat == PAT_OTHER { cand_unsure(m, "generic call with a parameter type hiss does not match", raw); return false; }
        if pp.pat == PAT_NONE || a.kind != ARG_TYPED {
            if pp.pat != PAT_NONE && a.kind == ARG_UNKNOWN { cand_unsure(m, "generic call with an argument of a type hiss does not infer", ""); return false; }
            continue;
        }
        var t = TyText { .. };
        let f = bind_typed(pp, a, t);
        if f != FIT_EXACT { m.fit = f; if f == FIT_UNSURE { cand_unsure(m, "generic call with an array hiss does not match", raw); } return false; }
        if bound[pp.which] && !ty_eq(m.vals[pp.which], t) { cand_unsure(m, "generic call whose arguments bind a type parameter to two types", names[pp.which][..]); return false; }
        m.vals[pp.which] = t;
        bound[pp.which] = true;
    }
    return true;
}

// Why a type parameter no typed argument binds leaves the call: a constant
// alone binds it to a literal parameter (§7.7), which hiss does not model;
// `[]`, `null`, a default, or nothing: goose cannot infer it, so this
// candidate fails (a function value, §7.6, takes such a parameter, or an
// explicit type argument).
fn check_all_bound(db: const CompilerDb&, params: const i32[>..]&, names: const u8[..64][>..]&, args: const ArgTy[..32]&, m: CandMatch&, bound: const bool[..16]&) -> bool {
    for g in names.len {
        if bound[g] { continue; }
        for i in args.len {
            let raw = trim_ascii_ws(text_of(db, db.nodes[params[i]].aux_span));
            let pp = param_pattern(db, raw, db.nodes[params[i]].aux_span.file_id, names);
            if pp.which == g && (args[i].kind == ARG_INT || args[i].kind == ARG_FLOAT) {
                cand_unsure(m, "generic call whose type argument only a literal gives", names[g][..]);
                return false;
            }
        }
        m.fit = FIT_FAIL;
        return false;
    }
    return true;
}

// The parameter's type for this call: a pattern's with its type parameter
// bound, a concrete one as written, an untyped one its argument's.
fn param_type_for(db: const CompilerDb&, p: i32, names: const u8[..64][>..]&, m: const CandMatch&, ui: i64&, out: TyText&) -> bool {
    let raw = trim_ascii_ws(text_of(db, db.nodes[p].aux_span));
    if raw.len == 0 {
        guard ui < m.uvals.len else { return false; }
        out = m.uvals[ui];
        ui = inc_i64(ui);
        return true;
    }
    let pp = param_pattern(db, raw, db.nodes[p].aux_span.file_id, names);
    if pp.pat == PAT_NONE { return ty_parse(db, raw, db.nodes[p].aux_span.file_id, out); }
    guard pp.which >= 0 && pp.which < m.vals.len else { return false; }
    out = pattern_type(pp, m.vals[pp.which]);
    return true;
}

// How every written argument meets its parameter, the worst of them. A
// default is no argument (§7.1).
fn rank_args(db: const CompilerDb&, params: const i32[>..]&, names: const u8[..64][>..]&, args: const ArgTy[..32]&, m: CandMatch&) {
    var worst = FIT_EXACT;
    var ui: i64 = 0;
    for i in args.len {
        var pt = TyText { .. };
        guard param_type_for(db, params[i], names, m, ui, pt) else {
            cand_unsure(m, "generic call with a parameter type hiss does not read", trim_ascii_ws(text_of(db, db.nodes[params[i]].aux_span)));
            return;
        }
        let f = arg_fit(args[i], pt);
        if f == FIT_UNSURE {
            guard args[i].kind != ARG_UNKNOWN else {
                cand_unsure(m, "generic call with an argument of a type hiss does not infer", "");
                return;
            }
            m.rank_unsure = true;
            copy_bounded_str(m.why, "generic call of an overload set hiss does not rank");
        }
        worst = worse_fit(worst, if f == FIT_UNSURE { FIT_COERCE } else { f });
    }
    m.fit = worst;
}

// Weighs one candidate of a call whose written arguments are `args` and
// that passes `extra` more (function values, a trailing block).
fn match_candidate(db: const CompilerDb&, fn_n: i32, args: const ArgTy[..32]&, extra: i32, m: CandMatch&) {
    m.fn_node = fn_n;
    m.generic = is_generic_template(db, fn_n);
    m.fit = FIT_FAIL;
    m.rank_unsure = false;
    m.why.clear();
    m.detail.clear();
    m.vals.clear();
    m.uvals.clear();
    m.fvs.clear();
    var names: u8[..64][>..] = [];
    let gflags = gen_param_names(db, fn_n, names);
    var params: i32[>..] = [];
    fn_params(db, fn_n, params);
    guard names.len <= m.vals.cap && args.len <= params.len && args.len >= count_required_params(db, fn_n) else { return; }
    // A function value binds a type parameter, never a concrete function
    // (goose's TryMatch).
    guard extra == 0 || m.generic else { return; }
    // A type parameter with a bound takes a function value (§7.6), which
    // this call does not pass; an integer one hiss does not infer.
    guard extra > 0 || (gflags & GEN_PARAM_FLAG_BOUND) == 0 else { return; }
    if (gflags & GEN_PARAM_FLAG_CONST) != 0 { cand_unsure(m, "generic call with an integer generic parameter", ""); return; }
    var bound: bool[..16] = [];
    for g in names.len {
        bound.push(false);
        m.vals.push(TyText { .. });
    }
    guard bind_typed_args(db, params, names, args, m, bound) else { return; }
    guard bind_fn_values(db, params, names, extra, m, bound) && check_all_bound(db, params, names, args, m, bound) else { return; }
    rank_args(db, params, names, args, m);
}

// The type parameters a call's `extra` function values take (§7.6): those
// left over, in order, which goose binds to the function values written
// after the arguments and then to the trailing block. hiss takes for left
// over a type parameter no parameter's type names; one a parameter names,
// which no typed argument bound, is check_all_bound's. A count that does
// not match fails, as in goose.
fn bind_fn_values(db: const CompilerDb&, params: const i32[>..]&, names: const u8[..64][>..]&, extra: i32, m: CandMatch&, bound: bool[..16]&) -> bool {
    for g in names.len {
        guard !bound[g] else { continue; }
        var one: u8[..64][>..] = [];
        one.push(names[g]);
        var named = false;
        for p in params {
            let uses, _ = count_name_uses(text_of(db, db.nodes[p].aux_span), one);
            if uses > 0 { named = true; }
        }
        guard !named else { continue; }
        guard m.fvs.len < m.fvs.cap else { m.fit = FIT_FAIL; return false; }
        m.fvs.push(g as i32);
        bound[g] = true;
    }
    if m.fvs.len != extra {
        m.fit = FIT_FAIL;
        return false;
    }
    return true;
}

// The namespace a symbol is declared in: its qualified name's prefix.
fn sym_ns(db: const CompilerDb&, sym: i32) -> const u8[:] {
    let q = trim_ascii_ws(text_of(db, db.symbols[sym].qual_span));
    var last: i64 = -1;
    for i in q.len {
        if inc_i64(i) < q.len && q[i] == ':' && q[inc_i64(i)] == ':' { last = i; }
    }
    return if last > 0 { q[..last] } else { "" };
}

fn i32_listed(xs: const i32[>..]&, v: i32) -> bool {
    for x in xs {
        if x == v { return true; }
    }
    return false;
}

// The functions named `bare` that namespace `ns` declares.
fn fns_named(db: const CompilerDb&, bare: const u8[:], ns: const u8[:], out: i32[>..]&) {
    out.clear();
    for i in db.symbols.len {
        guard db.symbols[i].kind == SymKind.FnSym else { continue; }
        let d = db.symbols[i].decl_node;
        guard d >= 0 && d < db.nodes.len && db.nodes[d].kind == AstKind.FnDecl else { continue; }
        guard trim_ascii_ws(text_of(db, db.symbols[i].name_span)) == bare && sym_ns(db, i as i32) == ns else { continue; }
        if !i32_listed(out, d) { out.push(d); }
    }
}

// The namespace a UFCS call's receiver's struct or enum is declared in.
fn receiver_ns(db: const CompilerDb&, call_n: i32) -> const u8[:] {
    let a = arg_ty(db, db.nodes[call_n].first);
    guard a.kind == ARG_TYPED else { return ""; }
    let t = if ty_is_ref(a.ty) { ty_inner(a.ty) } else { a.ty };
    guard t.sfx.len == 0 && t.sym >= 0 else { return ""; }
    return sym_ns(db, t.sym);
}

// The overload set a call's name means (goose_spec.md §11.1): a qualified
// name's namespace's functions; for `x.f(...)`, those of the namespace x's
// struct or enum is declared in, where it declares f; else the set of the
// first that declares the name of the calling function's namespace and the
// global one. Sets never merge across namespaces.
fn call_candidates(db: const CompilerDb&, call_n: i32, caller: i32, out: i32[>..]&) {
    out.clear();
    let raw = trim_ascii_ws(text_of(db, db.nodes[call_n].span));
    var resolved: u8[>..] = [];
    let name = if resolve_ns_alias_dyn(db, db.nodes[call_n].span.file_id, raw, resolved) { resolved[..] } else { raw };
    let bare = strip_ns_prefix(name);
    if slice_starts_with(name, "::") {
        fns_named(db, bare, "", out);
        return;
    }
    let qn = slice_find(name, "::");
    if qn > 0 {
        fns_named(db, bare, trim_ascii_ws(name[..sub_i64(name.len, add_i64(bare.len, 2))]), out);
        return;
    }
    if db.nodes[call_n].kind == AstKind.UfcsCallExpr {
        let rns = receiver_ns(db, call_n);
        if rns.len > 0 {
            fns_named(db, bare, rns, out);
            if out.len > 0 { return; }
        }
    }
    let cns = effective_decl_ns(db, file_ns_of(db, db.nodes[caller].span.file_id), caller);
    fns_named(db, bare, cns, out);
    if out.len == 0 && cns.len > 0 { fns_named(db, bare, "", out); }
}

// What infer_generic_call decides for a call: the generic function goose
// calls, to instantiate with `texts` (its type arguments in order, then its
// untyped parameters' types, all canonical); the concrete overload goose
// calls instead of a generic one; or why hiss cannot tell, where the call
// may be generic. All unset: the call is no generic call.
struct GenericChoice {
    tmpl:  i32             = -1,
    texts: u8[..256][..32] = [],
    // The type parameters the call's function values take, in order
    // (bind_fn_values); texts leaves them out.
    fvs:      i32[..8] = [],
    concrete: i32      = -1,
    // A generic function of the call's overload set: what a call hiss
    // refuses is pointed at, which keeps its caller out.
    generic: i32       = -1,
    why:     u8[..120] = [],
    detail:  u8[..80]  = [],
}

fn choice_why(gc: GenericChoice&, why: const u8[:], detail: const u8[:]) {
    copy_bounded_str(gc.why, why);
    copy_bounded_str(gc.detail, detail);
}

// A call hiss writes as a builtin, never as a call of the program's own
// function: `default<T>()`, `assert`, the scalar builtins, a buffer's
// methods, the I/O builtins.
fn call_is_builtin(db: const CompilerDb&, call_n: i32) -> bool {
    let raw = trim_ascii_ws(text_of(db, db.nodes[call_n].span));
    let name = strip_ns_prefix(raw);
    if name == "default" || name == "assert" || is_scalar_builtin_name(raw) { return true; }
    if db.nodes[call_n].kind == AstKind.UfcsCallExpr { return is_buf_ufcs_name(name); }
    return name == "print" || name == "format" || name == "str" || name == "exit";
}

// A call's written arguments, and how many function values and trailing
// blocks follow them, which go to the leftover type parameters (§7.6).
fn call_arg_nodes(db: const CompilerDb&, call_n: i32, out: i32[>..]&) -> i32 {
    out.clear();
    var c = db.nodes[call_n].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        out.push(c);
        c = db.nodes[c].next;
    }
    var extra: i32 = 0;
    for step in out.len {
        guard out.len > 0 else { break; }
        let last = out[dec_i64(out.len)];
        guard db.nodes[last].kind == AstKind.TrailingBlock || names_fn(db, last) else { break; }
        out.pop();
        extra = inc_i32(extra);
    }
    return extra;
}

// An identifier that names a function, not a variable: a function value
// (§7.6), as `x509::sign_data` is in `request(c, ..., x509::sign_data)`.
fn names_fn(db: const CompilerDb&, n: i32) -> bool {
    guard db.nodes[n].kind == AstKind.Ident else { return false; }
    var sym = db.nodes[n].ref_sym;
    if sym < 0 || sym >= db.symbols.len {
        sym = find_symbol_in_file(db, db.nodes[n].span.file_id, trim_ascii_ws(text_of(db, db.nodes[n].span)));
    }
    return sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.FnSym;
}

// goose's builtin functions (its src/builtins.h), which take a call no
// function of the program fits (goose_spec.md §7.1).
let GOOSE_BUILTINS = [
    "abort", "alloc_index", "alloc_ref", "alloc_slice", "append", "assert", "bytes_of", "cap",
    "check_length", "chunk", "chunk_at", "clear", "copy", "default", "embed_file", "embed_shader",
    "exit", "format", "free", "free_slice", "from_bytes", "hardware_threads", "index_of", "len",
    "move_from", "pop", "pop_n", "print", "push", "qget", "qlimit", "qpoll", "qput", "range_index",
    "realloc_slice", "replace", "resize", "result", "resume", "src_file", "src_line", "str", "take",
    "thread_spawn", "thread_spawn_contained", "thread_wait", "to_bytes",
];

fn is_goose_builtin_name(n: const u8[:]) -> bool {
    for b in GOOSE_BUILTINS {
        if b == n { return true; }
    }
    return false;
}

fn first_generic(db: const CompilerDb&, fns: const i32[>..]&) -> i32 {
    for f in fns {
        if is_generic_template(db, f) { return f; }
    }
    return -1;
}

// Where a type parameter's name occurs in the types a template writes (its
// parameters, result, locals, casts, literals and type arguments): after
// `const`, and before a suffix (`T[`, `T&`, `T?`).
struct NameContexts {
    after_const: bool = false,
    before_sfx:  bool = false,
}

fn scan_name_in(text: const u8[:], name: const u8[:], nc: NameContexts&) {
    var i: i64 = 0;
    for step in inc_i64(text.len) {
        guard i < text.len else { break; }
        let rest = text[i..];
        let at = slice_find(rest, name);
        guard at >= 0 else { break; }
        let s = add_i64(i, at);
        let e = add_i64(s, name.len);
        let own = (s == 0 || !ty_ident_byte(text[dec_i64(s)])) && (e >= text.len || !ty_ident_byte(text[e]));
        if own {
            let before = trim_ascii_ws(text[..s]);
            if slice_ends_with(before, "const") { nc.after_const = true; }
            var j = e;
            for k in text.len {
                guard j < text.len && (text[j] == ' ' || text[j] == '\t') else { break; }
                j = inc_i64(j);
            }
            if j < text.len && (text[j] == '[' || text[j] == '&' || text[j] == '?') { nc.before_sfx = true; }
        }
        i = e;
    }
}

fn scan_chain(db: const CompilerDb&, start: i32, count: i32, name: const u8[:], nc: NameContexts&) {
    var g = start;
    for step in count {
        guard g >= 0 && g < db.nodes.len else { break; }
        scan_name_in(text_of(db, db.nodes[g].span), name, nc);
        g = db.nodes[g].next;
    }
}

fn name_contexts(db: const CompilerDb&, tmpl: i32, name: const u8[:]) -> NameContexts {
    var nc = NameContexts { .. };
    var cur = tmpl;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if k == AstKind.ParamDecl || k == AstKind.LetDecl || k == AstKind.CastExpr || k == AstKind.FnDecl {
            scan_name_in(text_of(db, db.nodes[cur].aux_span), name, nc);
        } else if k == AstKind.StructLit || k == AstKind.Ident {
            scan_name_in(text_of(db, db.nodes[cur].span), name, nc);
        }
        scan_chain(db, db.nodes[cur].gen_start, db.nodes[cur].gen_count, name, nc);
        scan_chain(db, db.nodes[cur].ret_start, db.nodes[cur].ret_count, name, nc);
        if k == AstKind.ForStmt { scan_chain(db, db.nodes[cur].extra_start, db.nodes[cur].extra_count, name, nc); }
        cur = advance_preorder(db, tmpl, cur);
    }
    return nc;
}

fn has_sfx(t: const TyText&, s: const u8[:]) -> bool {
    for x in t.sfx {
        if x[..] == s { return true; }
    }
    return false;
}

// Whether a type argument reads in the template's file as what it was
// bound to: a struct or an enum by its qualified name, which an alias of
// that file or a type its namespace declares could take for another.
fn reads_same_in(db: const CompilerDb&, t: const TyText&, file_id: i32) -> bool {
    guard t.sym >= 0 else { return true; }
    return find_symbol_in_file(db, file_id, t.base[..]) == t.sym;
}

fn fv_param_listed(fvs: const i32[..8]&, g: i32) -> bool {
    for f in fvs {
        if f == g { return true; }
    }
    return false;
}

fn push_choice_text(gc: GenericChoice&, t: const TyText&) -> bool {
    var r: u8[..256] = [];
    guard ty_render(t, r) && gc.texts.len < gc.texts.cap else { return false; }
    gc.texts.push(r);
    return true;
}

// Each type argument, then each untyped parameter's type, as texts the
// template's types take: false, with gc.why, where one would read
// otherwise there (reads_same_in) or would not substitute cleanly (a
// `const` before a type parameter bound to a type with a `const` or a
// reference or slice of its own, which `const` would qualify instead; a
// reference inside another type).
fn choice_texts(db: const CompilerDb&, m: const CandMatch&, gc: GenericChoice&) -> bool {
    let tf = db.nodes[m.fn_node].span.file_id;
    var names: u8[..64][>..] = [];
    let _ = gen_param_names(db, m.fn_node, names);
    for i in names.len {
        guard !fv_param_listed(m.fvs, i as i32) else { continue; }
        let t = m.vals[i];
        let nc = name_contexts(db, m.fn_node, names[i][..]);
        let own_const = t.cq || has_sfx(t, "[:]") || has_sfx(t, "&");
        if (own_const && nc.after_const) || (has_sfx(t, "&") && nc.before_sfx) {
            choice_why(gc, "generic call whose type argument the template's types would read otherwise", names[i][..]);
            return false;
        }
        guard reads_same_in(db, t, tf) else {
            choice_why(gc, "generic call whose type argument the template's file names otherwise", t.base[..]);
            return false;
        }
        guard push_choice_text(gc, t) else { choice_why(gc, "generic call with a type argument too long for hiss", names[i][..]); return false; }
    }
    for u in m.uvals {
        guard reads_same_in(db, u, tf) else {
            choice_why(gc, "generic call whose type argument the template's file names otherwise", u.base[..]);
            return false;
        }
        guard push_choice_text(gc, u) else { choice_why(gc, "generic call with a type argument too long for hiss", ""); return false; }
    }
    return true;
}

// Whether an f32 destination may narrow a call's float type argument
// (goose_spec.md §7.7, floating computation context): the function returns
// a bare type parameter that the arguments bind to f64, and a call meets a
// bare parameter of it, which may be a floating computation of its own
// (`same(min(w / 960.0, h / 600.0))` stored in an f32 is same<f32>). Typed
// places and casts commit their type; hiss does not follow the rest.
fn float_context_may_narrow(db: const CompilerDb&, m: const CandMatch&, nodes: const i32[>..]&) -> bool {
    let rsp, ok = fn_result_span(db, m.fn_node);
    guard ok else { return false; }
    var names: u8[..64][>..] = [];
    let _ = gen_param_names(db, m.fn_node, names);
    let res = trim_ascii_ws(text_of(db, rsp));
    var g: i64 = -1;
    for i in names.len {
        if names[i][..] == res { g = i; }
    }
    guard g >= 0 && ty_is_float(m.vals[g]) else { return false; }
    var params: i32[>..] = [];
    fn_params(db, m.fn_node, params);
    for i in nodes.len {
        guard i < params.len else { break; }
        let raw = trim_ascii_ws(text_of(db, db.nodes[params[i]].aux_span));
        let k = db.nodes[nodes[i]].kind;
        if raw == res && (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) { return true; }
    }
    return false;
}

fn is_stmt_kind(k: AstKind) -> bool {
    return k == AstKind.LetDecl || k == AstKind.AssignStmt || k == AstKind.IfStmt || k == AstKind.MatchStmt
        || k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt || k == AstKind.ReturnStmt
        || k == AstKind.BreakStmt || k == AstKind.ContinueStmt || k == AstKind.GuardStmt || k == AstKind.DeferStmt
        || k == AstKind.Block || k == AstKind.ConstIf || k == AstKind.ConstAssert;
}

// Whether a function without a written result gives one, which goose takes
// as its result type (§7.1) and hiss, writing such a function as returning
// nothing, would lose: a `return` with a value, or a final expression other
// than a call of a buffer's method or of a function of no result. A final
// call of one of its function values (`fvs`, of its type parameters) is
// left to the instance, which knows what that value gives (hiss.goose,
// fv_tail_problem).
fn body_gives_value(db: const CompilerDb&, fn_n: i32, fvs: const i32[..8]&) -> bool {
    let body = db.nodes[fn_n].last;
    guard body >= 0 && body < db.nodes.len && db.nodes[body].kind == AstKind.Block else { return false; }
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.ReturnStmt && db.nodes[cur].first >= 0 { return true; }
        cur = advance_preorder(db, body, cur);
    }
    let tail = db.nodes[body].last;
    guard tail >= 0 && tail < db.nodes.len && !is_stmt_kind(db.nodes[tail].kind) else { return false; }
    let tk = db.nodes[tail].kind;
    guard tk == AstKind.CallExpr || tk == AstKind.UfcsCallExpr else { return true; }
    if tk == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[tail].span))) { return false; }
    if tk == AstKind.CallExpr && calls_fv_param(db, fn_n, tail, fvs) { return false; }
    let sym = db.nodes[tail].ref_sym;
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.FnSym else { return true; }
    let d = db.symbols[sym].decl_node;
    guard d >= 0 && d < db.nodes.len else { return true; }
    return db.nodes[d].ret_count > 0 || trim_ascii_ws(text_of(db, db.nodes[d].aux_span)) != "void";
}

// Whether a call calls one of function fn_n's function values: the type
// parameters `fvs`, by name.
fn calls_fv_param(db: const CompilerDb&, fn_n: i32, call_n: i32, fvs: const i32[..8]&) -> bool {
    var names: u8[..64][>..] = [];
    let _ = gen_param_names(db, fn_n, names);
    let t = trim_ascii_ws(text_of(db, db.nodes[call_n].span));
    for g in fvs {
        if g >= 0 && g < names.len && names[g][..] == t { return true; }
    }
    return false;
}

// How the functions of a call's overload set meet it (match_candidate):
// how many may take it, how many hiss cannot weigh (and why the first),
// how many it cannot rank, and the best, by rank key (0 a concrete exact
// match, 1 a generic exact one, 2 a coercion), with how many share it.
struct CandRanking {
    viable:        i32       = 0,
    unsure:        i32       = 0,
    rank_unsure:   i32       = 0,
    best:          i32       = 9,
    at_best:       i32       = 0,
    unsure_why:    u8[..120] = [],
    unsure_detail: u8[..80]  = [],
    chosen:        CandMatch,
}

fn rank_candidates(db: const CompilerDb&, cands: const i32[>..]&, args: const ArgTy[..32]&, extra: i32, rk: CandRanking&) {
    var m = CandMatch { .. };
    for c in cands {
        match_candidate(db, c, args, extra, m);
        if m.fit == FIT_FAIL { continue; }
        rk.viable = inc_i32(rk.viable);
        if m.fit == FIT_UNSURE {
            if rk.unsure == 0 {
                copy_bounded_str(rk.unsure_why, m.why[..]);
                copy_bounded_str(rk.unsure_detail, m.detail[..]);
            }
            rk.unsure = inc_i32(rk.unsure);
            continue;
        }
        if m.rank_unsure { rk.rank_unsure = inc_i32(rk.rank_unsure); }
        let key: i32 = if m.fit == FIT_COERCE { 2 } else if m.generic { 1 } else { 0 };
        if key < rk.best {
            rk.best = key;
            rk.at_best = 1;
            rk.chosen = m;
        } else if key == rk.best {
            rk.at_best = inc_i32(rk.at_best);
        }
    }
}

// Why the overload set's ranking leaves the call to no one function hiss
// is sure of; true with gc.why set. How well each meets the call decides
// between several; one alone is goose's choice however well it meets it,
// unless a builtin of its name would take the call where it did not fit
// (§7.1).
fn ranking_problem(db: const CompilerDb&, call_n: i32, rk: const CandRanking&, gc: GenericChoice&) -> bool {
    if rk.viable == 0 {
        choice_why(gc, "generic call that no function of its overload set fits", "");
        return true;
    }
    if rk.unsure > 0 {
        if rk.viable == 1 { choice_why(gc, rk.unsure_why[..], rk.unsure_detail[..]); }
        else { choice_why(gc, "generic call of an overload set hiss does not rank", ""); }
        return true;
    }
    let builtin = is_goose_builtin_name(strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[call_n].span))));
    if rk.rank_unsure > 0 && (rk.viable > 1 || builtin) {
        choice_why(gc, "generic call of an overload set hiss does not rank", "");
        return true;
    }
    if rk.at_best > 1 {
        choice_why(gc, "generic call of an overload set without one best fit", "");
        return true;
    }
    return false;
}

// Why the generic function a call is decided for is no instance hiss
// writes faithfully; true with gc.why set: a result type goose infers from
// the body, a float type argument a destination may narrow.
fn chosen_problem(db: const CompilerDb&, chosen: const CandMatch&, nodes: const i32[>..]&, gc: GenericChoice&) -> bool {
    let res = trim_ascii_ws(text_of(db, db.nodes[chosen.fn_node].aux_span));
    if db.nodes[chosen.fn_node].ret_count == 0 && res == "void" && body_gives_value(db, chosen.fn_node, chosen.fvs) {
        choice_why(gc, "generic call of a function whose result type goose infers", "");
        return true;
    }
    if float_context_may_narrow(db, chosen, nodes) {
        choice_why(gc, "generic call whose float type argument a destination may narrow", "");
        return true;
    }
    return false;
}

// The written arguments' types; false with gc.why set where hiss refuses
// the call for them: too many, or a function value among them (§7.6).
fn gather_args(db: const CompilerDb&, nodes: const i32[>..]&, extra: i32, args: ArgTy[..32]&, gc: GenericChoice&) -> bool {
    if nodes.len > args.cap {
        choice_why(gc, "generic call with more arguments than hiss weighs", "");
        return false;
    }
    var fn_args: i32 = extra;
    for n in nodes {
        if names_fn(db, n) { fn_args = inc_i32(fn_args); }
        args.push(arg_ty(db, n));
    }
    if fn_args != extra {
        choice_why(gc, "generic call with a function value or a block argument", "");
        return false;
    }
    return true;
}

// Decides a call that writes no type arguments, as goose resolves it
// (goose_spec.md §7.1, §7.7): weighs each function of the call's overload
// set (rank_candidates), and takes the one that meets the call best: a
// concrete exact match, then a generic one, then a coercion; a tie is no
// call goose accepts. Where one hiss cannot weigh may be goose's choice,
// it says why instead.
fn infer_generic_call(db: const CompilerDb&, call_n: i32, caller: i32) -> GenericChoice {
    var gc = GenericChoice { .. };
    guard !call_is_builtin(db, call_n) else { return gc; }
    // Type arguments written in part (`f<i64>(x) { ... }`), which goose
    // binds first and infers the rest of, or that hiss's explicit pass did
    // not take: no inference of hiss's own.
    guard db.nodes[call_n].gen_count == 0 else {
        choice_why(gc, "generic call whose written type arguments hiss does not take", "");
        return gc;
    }
    var cands: i32[>..] = [];
    call_candidates(db, call_n, caller, cands);
    gc.generic = first_generic(db, cands);
    guard gc.generic >= 0 else { return gc; }
    var nodes: i32[>..]    = [];
    var args:  ArgTy[..32] = [];
    let extra = call_arg_nodes(db, call_n, nodes);
    guard gather_args(db, nodes, extra, args, gc) else { return gc; }
    var rk = CandRanking { chosen: CandMatch { .. }, .. };
    rank_candidates(db, cands, args, extra, rk);
    guard !ranking_problem(db, call_n, rk, gc) else { return gc; }
    if !rk.chosen.generic {
        gc.concrete = rk.chosen.fn_node;
        return gc;
    }
    guard !chosen_problem(db, rk.chosen, nodes, gc) && choice_texts(db, rk.chosen, gc) else { return gc; }
    guard extra == 0 || !fv_choice_problem(db, call_n, caller, rk.chosen, extra, gc) else { return gc; }
    gc.fvs = rk.chosen.fvs;
    gc.tmpl = rk.chosen.fn_node;
    return gc;
}

// The extra arguments of a call: the function values after its written
// arguments, then its trailing block (call_arg_nodes counts them).
fn call_extra_nodes(db: const CompilerDb&, call_n: i32, extra: i32, out: i32[>..]&) {
    out.clear();
    let total = count_call_args(db, call_n);
    var c = db.nodes[call_n].first;
    for i in total {
        guard c >= 0 && c < db.nodes.len else { break; }
        if i >= sub_i32(total, extra) { out.push(c); }
        c = db.nodes[c].next;
    }
}

// Why hiss leaves out a call passing function values (sema/blocks.goose):
// a note an instance left on it (fv_note), or what the function values
// are; true with gc.why set.
fn fv_choice_problem(db: const CompilerDb&, call_n: i32, caller: i32, chosen: const CandMatch&, extra: i32, gc: GenericChoice&) -> bool {
    let note = fv_note(db, call_n);
    if note.len > 0 {
        choice_why(gc, note, "");
        return true;
    }
    var extras: i32[>..] = [];
    call_extra_nodes(db, call_n, extra, extras);
    var names: u8[..64][>..] = [];
    let _ = gen_param_names(db, chosen.fn_node, names);
    for k in extras.len {
        let x = extras[k];
        let fname = names[chosen.fvs[k]][..];
        let why = if db.nodes[x].kind == AstKind.TrailingBlock {
            block_call_problem(db, call_n, caller, chosen.fn_node, fname, x)
        } else {
            named_fv_problem(db, chosen.fn_node, fname, x)
        };
        if why.len > 0 {
            choice_why(gc, why, "");
            return true;
        }
    }
    return false;
}

// Why hiss leaves a call of a generic function as it is, for its caller's
// skip, "WHY: NAME (DETAIL)": what infer_generic_call found, else that hiss
// did not instantiate the function (too many instances).
fn generic_call_problem(db: const CompilerDb&, call_n: i32, caller: i32, out: u8[..256]&) {
    let gc = infer_generic_call(db, call_n, caller);
    out.clear();
    let why = if gc.why.len > 0 { gc.why[..] } else { "generic call hiss does not instantiate" };
    let _ = append_bounded_str_checked(out, why);
    let _ = append_bounded_str_checked(out, ": ");
    let _ = append_bounded_str_checked(out, trim_ascii_ws(text_of(db, db.nodes[call_n].span)));
    if gc.detail.len > 0 {
        let _ = append_bounded_str_checked(out, " (");
        let _ = append_bounded_str_checked(out, gc.detail[..]);
        let _ = append_bounded_str_checked(out, ")");
    }
}

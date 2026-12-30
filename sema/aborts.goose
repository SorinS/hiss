// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Function/type validation, --fn filtering with transitive closure,
// namespace/type-aware overload resolution, cycle detection, may-abort
// fixpoint, and topological ordering.

import std;
import model.db;
import config.loader;
import sema.types;
import sema.generics;

struct FnPlan {
    fn_node:          i32       = -1,
    fn_sym:           i32       = -1,
    file_id:          i32       = -1,
    body_node:        i32       = -1,
    ret_is_void:      bool      = false,
    ret_count:        i32       = 0,
    mut_ref_count:    i32       = 0,
    may_abort:        bool      = false,
    selected:         bool      = true,
    skipped:          bool      = false,
    skip_reason:      u8[..256] = [],
    skip_line:        i32       = 0,
    skip_col:         i32       = 0,
    visit_state:      u8        = 0,
    topo_order:       i32       = -1,
    callee_start:     i32       = 0,
    callee_count:     i32       = 0,
    mangle_arity:     bool      = false,
    mangle_types:     bool      = false,
    mono_name:        u8[..128] = [],
    is_mono:          bool      = false,
    is_recursive:     bool      = false,
    is_inline:        bool      = false,
    is_simd:          bool      = false,
    has_float:        bool      = false,
    uses_long_return: bool      = false,
    // hiss lean --io: an I/O builtin in the body or a callee, so `IO`.
    uses_io: bool = false,
    // An extern fn whose calls hiss writes as a Hiss builtin (Hiss.popcount):
    // not declared, and reported as such (check_extern_header).
    builtin_extern: bool = false,
    // A declaration of std hiss added (add_std_decls): no function of the
    // program. A std model's calls are a Hiss model (std_model_lean_name):
    // neither selected nor declared.
    std_decl:  bool = false,
    std_model: bool = false,
    // A function of a call cycle of several functions (find_cycles): the
    // least plan index among them, all written in one `mutual` block; -1
    // otherwise.
    cycle: i32 = -1,
    // plan_views refused the function (views_refused, while its body is
    // walked): fix/reference-let's referent check leaves it to that skip.
    views_refused: bool = false,
    // A skip plan_views found while callees were being collected, made
    // once they are (apply_view_skips).
    view_skip:   bool      = false,
    view_reason: u8[..256] = [],
    view_line:   i32       = 0,
    view_col:    i32       = 0,
}

const NODE_ABORT_UNKNOWN: u8 = 0;
const NODE_ABORT_PURE:    u8 = 1;
const NODE_ABORT_MAY:     u8 = 2;

// A `var` global of the program (plan_globals): its symbol, and why hiss
// does not thread it through the functions that use it ("" if it does).
struct GlobalVar {
    sym: i32       = -1,
    why: u8[..256] = [],
}

struct AnalysisState {
    plans:   FnPlan[>..]&,
    callees: i32[>..]&,
    // For each of callees, the constant the caller names whose initializer
    // calls it (record_const_callees), or -1 for a call of its own.
    callee_via:  i32[>..]&,
    topo:        i32[>..]&,
    used_types:  i32[>..]&,
    used_consts: i32[>..]&,
    sym_to_plan: i32[>..]&,
    node_abort:  u8[>..]&,
    // Locals hiss reads out of the storage they name at each use
    // (plan_views), and for each node that binds, assigns or reads one,
    // its index in views (-1 for any other node).
    views:     ViewLocal[>..]&,
    node_view: i32[>..]&,
    // The program's `var` globals (plan_globals), and for each plan, a bit
    // a global for those it uses, its own body or a callee, and for those
    // it writes: g_words words a plan.
    gvars:          GlobalVar[>..]&,
    g_uses:         u64[>..]&,
    g_writes:       u64[>..]&,
    g_words:        i64  = 0,
    debug_mode:     bool = false,
    bounded_loops:  bool = false,
    record_callees: bool = true,
    allow_io:       bool = false,
    // hiss lean --fn: only the selected functions and what they use.
    fn_filtered: bool = false,
    // hiss read every module the program imports, std's aside
    // (program_reads_all_imports): a call it cannot resolve may be one
    // into std (std_call_reaches_std).
    closed_world: bool = false,
    // `let` globals the program writes (collect_written_lets).
    written_lets: i32[>..] = [],
}

fn is_scalar_ty_kind(k: TyKind) -> bool {
    return k == TyKind.Bool || is_int_ty(k) || is_float_ty(k);
}

fn is_bounded_arr_kind(ak: ArrayKind) -> bool {
    return ak == ArrayKind.Bounded || ak == ArrayKind.StaticCap;
}

fn is_enum_or_variant_ty(k: TyKind) -> bool {
    return k == TyKind.Enum || k == TyKind.Variant;
}

fn enum_is_plain(db: const CompilerDb&, sym_id: i32) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[f].aux_span)).len > 0 {
            return false;
        }
        f = db.nodes[f].next;
    }
    return true;
}

// An enum hiss declares as an inductive type: one with variants (Lean
// derives no Inhabited for one without), each payload field of a type hiss
// translates.
recursive fn enum_is_supported(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].first >= 0 else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let pf = db.nodes[f].first;
        var cur = pf;
        for ps in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FieldDecl {
                let ftd = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
                if ftd.is_ref || !is_supported_value_ty(db, ftd, inc_i32(depth)) {
                    return false;
                }
            }
            cur = db.nodes[cur].next;
        }
        f = db.nodes[f].next;
    }
    return true;
}

recursive fn is_supported_slice_elem(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 else { return false; }
    if is_scalar_ty_kind(td.elem_kind) || td.elem_kind == TyKind.ByteSlice { return true; }
    if td.elem_kind == TyKind.ByteBuf || td.elem_kind == TyKind.Slice { return true; }
    if td.elem_kind == TyKind.Enum {
        return td.sym_id >= 0 && enum_is_supported(db, td.sym_id, inc_i32(depth));
    }
    if td.elem_kind == TyKind.Struct {
        return td.sym_id >= 0 && struct_is_supported(db, td.sym_id, inc_i32(depth));
    }
    return false;
}

recursive fn is_supported_value_ty(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 else { return false; }
    if is_scalar_ty_kind(td.kind) { return true; }
    if td.kind == TyKind.ByteSlice { return !td.is_ref; }
    if td.kind == TyKind.Slice {
        if td.array_kind == ArrayKind.Fixed || td.is_buf {
            return is_supported_slice_elem(db, td, depth);
        }
        return !td.is_ref && is_supported_slice_elem(db, td, depth);
    }
    if td.kind == TyKind.ByteBuf { return true; }
    // A variant type (`Shape.Circle`, goose_spec.md §8.2) is a struct-like
    // type of its own; Lean has none for it (`Shape.Circle` is the
    // constructor), so it is supported nowhere a type is written.
    if td.kind == TyKind.Enum {
        return td.sym_id >= 0 && enum_is_supported(db, td.sym_id, inc_i32(depth));
    }
    if td.kind == TyKind.Struct {
        return td.sym_id >= 0 && struct_is_supported(db, td.sym_id, inc_i32(depth));
    }
    return false;
}

// A struct, or a variant's payload, whose fields hiss translates. Not
// another symbol a literal's name finds (a type alias of a struct).
recursive fn struct_is_supported(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let sk = db.symbols[sym_id].kind;
    guard sk == SymKind.StructSym || sk == SymKind.VariantSym else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            if (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) != 0 {
                f = db.nodes[f].next;
                continue;
            }
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref || !is_supported_value_ty(db, ftd, inc_i32(depth)) {
                return false;
            }
        }
        f = db.nodes[f].next;
    }
    return true;
}

// Whether hiss declares a type alias, as an `abbrev` of what it names: a
// type hiss translates, not a reference. A use of it may still be
// unsupported (alias_target_desc).
fn alias_is_declared(db: const CompilerDb&, sym: i32) -> bool {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.TypeAliasSym else { return false; }
    let tsp = db.symbols[sym].type_span;
    let td = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
    return !td.is_ref && is_supported_value_ty(db, td, 0);
}

// The variant a literal builds (`Shape.Circle { r: 1 }`), or -1.
fn variant_lit_sym(db: const CompilerDb&, lit: i32) -> i32 {
    let sp = db.nodes[lit].span;
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    return if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.VariantSym { sym } else { -1 };
}

// The declaration of the struct, or of the variant, a literal builds, or -1.
fn struct_lit_decl(db: const CompilerDb&, lit: i32) -> i32 {
    var sym = db.nodes[lit].ty_sym;
    if sym < 0 || sym >= db.symbols.len || db.symbols[sym].kind != SymKind.StructSym {
        let sp = db.nodes[lit].span;
        sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    }
    guard sym >= 0 && sym < db.symbols.len else { return -1; }
    guard db.symbols[sym].kind == SymKind.StructSym || db.symbols[sym].kind == SymKind.VariantSym else { return -1; }
    let decl = db.symbols[sym].decl_node;
    return if decl >= 0 && decl < db.nodes.len { decl } else { -1 };
}

fn lit_names_field(db: const CompilerDb&, lit: i32, fname: const u8[:]) -> bool {
    var cur = db.nodes[lit].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FieldDecl && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == fname {
            return true;
        }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Whether a literal ending in `..` gives declared field `f` its type's
// default value: a field the literal leaves out that declares no default
// (goose_spec.md §4.2).
fn rest_field_is_filled(db: const CompilerDb&, lit: i32, f: i32) -> bool {
    guard (db.nodes[lit].flags & STRUCT_LIT_HAS_REST) != 0 else { return false; }
    guard db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 else { return false; }
    return db.nodes[f].first < 0 && !lit_names_field(db, lit, trim_ascii_ws(text_of(db, db.nodes[f].span)));
}

// A name in a field default that hiss writes in the structure declaration:
// a string, `default<T>()` of a type whose default value Lean gets right, or
// a constant the module declares before its types (const_is_early; other
// constants and functions come after them).
fn ident_default_in_structure(db: const CompilerDb&, node_id: i32, depth: i32) -> bool {
    let sp = db.nodes[node_id].span;
    let txt = trim_ascii_ws(text_of(db, sp));
    guard txt.len > 0 else { return false; }
    if txt[0] == '"' { return true; }
    if slice_starts_with(txt, "default<") {
        let tsp = db.nodes[node_id].aux_span;
        let td = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
        return td.kind != TyKind.Unknown && td.kind != TyKind.Unsupported && default_value_is_exact(db, td, inc_i32(depth));
    }
    let sym = find_symbol_in_file(db, sp.file_id, txt);
    return const_is_declared(db, sym) && !const_is_late(db, sym);
}

// A literal: an integer, character, bool, float or string.
fn is_literal_kind(k: AstKind) -> bool {
    return k == AstKind.IntLit || k == AstKind.CharLit || k == AstKind.BoolLit || k == AstKind.FloatLit || k == AstKind.StringLit;
}

// `E.V` of an enum's variant.
fn is_enum_variant_expr(db: const CompilerDb&, node_id: i32) -> bool {
    let a = db.nodes[node_id].first;
    guard a >= 0 && a < db.nodes.len && db.nodes[a].kind == AstKind.Ident else { return false; }
    let esym = find_symbol_in_file(db, db.nodes[a].span.file_id, trim_ascii_ws(text_of(db, db.nodes[a].span)));
    return esym >= 0 && esym < db.symbols.len && db.symbols[esym].kind == SymKind.EnumSym;
}

// Whether hiss writes a field's default in the structure declaration
// (goose_spec.md §3.2). Lean evaluates it there, outside `do`, after the
// scalar constants and before array constants and functions: literals,
// such names (ident_default_in_structure), enum variants, and operators,
// casts, array and struct literals over them that cannot abort. Any other
// default is left out of the declaration: a literal that leaves its field
// out, and a default value of its struct, skip their function.
recursive fn default_in_structure(db: const CompilerDb&, node_id: i32, depth: i32) -> bool {
    guard depth < 16 && node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if is_literal_kind(k) { return true; }
    if k == AstKind.Ident { return ident_default_in_structure(db, node_id, depth); }
    if k == AstKind.FieldExpr { return is_enum_variant_expr(db, node_id); }
    let op = db.nodes[node_id].op_tok;
    let is_op = k == AstKind.UnaryExpr || k == AstKind.CastExpr || (k == AstKind.BinaryExpr && op != TOK_DIV && op != TOK_MOD);
    guard is_op || k == AstKind.ArrayLit || k == AstKind.StructLit || k == AstKind.FieldDecl else { return false; }
    // A struct literal in a default leaves Lean nothing to fill wrongly either.
    if k == AstKind.StructLit && lit_left_out_field(db, node_id, inc_i32(depth)) >= 0 { return false; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if !default_in_structure(db, child, inc_i32(depth)) { return false; }
        child = db.nodes[child].next;
    }
    return true;
}

// Whether Lean's `default` of a type is its Goose default value
// (goose_spec.md §4.2). A structure has the field defaults its declaration
// has (default_in_structure), but an enum's first variant gets `default`
// for every payload field, whatever default the payload declares.
recursive fn default_value_is_exact(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 else { return false; }
    if td.kind == TyKind.Slice {
        guard td.array_kind == ArrayKind.Fixed else { return true; }
        return default_value_is_exact(db, TypeDesc { kind: td.elem_kind, sym_id: td.sym_id, .. }, inc_i32(depth));
    }
    guard td.kind == TyKind.Struct || td.kind == TyKind.Enum else { return true; }
    guard td.sym_id >= 0 && td.sym_id < db.symbols.len else { return false; }
    let decl = db.symbols[td.sym_id].decl_node;
    guard decl >= 0 && decl < db.nodes.len else { return false; }
    // A struct's fields, or the payload of an enum's first variant.
    var f = if td.kind == TyKind.Struct { db.nodes[decl].first } else if db.nodes[decl].first >= 0 { db.nodes[db.nodes[decl].first].first } else { -1 };
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let def_n = db.nodes[f].first;
            let fsp = db.nodes[f].aux_span;
            if def_n >= 0 {
                if td.kind == TyKind.Enum || !default_in_structure(db, def_n, inc_i32(depth)) { return false; }
            } else if !default_value_is_exact(db, parse_type_desc(db, text_of(db, fsp), fsp.file_id), inc_i32(depth)) {
                return false;
            }
        }
        f = db.nodes[f].next;
    }
    return true;
}

// The first field a literal leaves Lean to fill wrongly, or -1: a `..`
// field whose type's default value Lean gets wrong, or a field left out
// whose default the structure does not declare. Both skip the function.
recursive fn lit_left_out_field(db: const CompilerDb&, lit: i32, depth: i32 = 0) -> i32 {
    let decl = struct_lit_decl(db, lit);
    guard decl >= 0 else { return -1; }
    // A variant's constructor declares none of the payload's defaults.
    let declares = variant_lit_sym(db, lit) < 0;
    var f = db.nodes[decl].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let fsp = db.nodes[f].aux_span;
        if rest_field_is_filled(db, lit, f) && !default_value_is_exact(db, parse_type_desc(db, text_of(db, fsp), fsp.file_id), depth) {
            return f;
        }
        let def_n = db.nodes[f].first;
        let named = lit_names_field(db, lit, trim_ascii_ws(text_of(db, db.nodes[f].span)));
        if db.nodes[f].kind == AstKind.FieldDecl && def_n >= 0 && !named && !(declares && default_in_structure(db, def_n, depth)) { return f; }
        f = db.nodes[f].next;
    }
    return -1;
}

fn is_supported_param_ty(db: const CompilerDb&, td: TypeDesc) -> bool {
    if td.kind == TyKind.ByteBuf {
        if td.array_kind == ArrayKind.StaticCap || td.array_kind == ArrayKind.Bounded {
            return !td.is_const || !td.is_ref;
        }
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteSlice {
        if td.array_kind == ArrayKind.Fixed { return true; }
        return !td.is_ref;
    }
    if td.kind == TyKind.Slice {
        if td.array_kind == ArrayKind.Fixed { return is_supported_slice_elem(db, td, 0); }
        if td.is_buf {
            if is_bounded_arr_kind(td.array_kind) && !td.is_ref {
                return is_supported_slice_elem(db, td, 0);
            }
            return td.is_ref && !td.is_const && is_supported_slice_elem(db, td, 0);
        }
        return !td.is_ref && is_supported_slice_elem(db, td, 0);
    }
    if td.is_ref {
        if td.is_const {
            return td.kind == TyKind.Struct && td.sym_id >= 0 && struct_is_supported(db, td.sym_id, 0);
        }
        if is_scalar_ty_kind(td.kind) || td.kind == TyKind.Enum { return true; }
        return td.kind == TyKind.Struct && td.sym_id >= 0 && struct_is_supported(db, td.sym_id, 0);
    }
    return is_supported_value_ty(db, td, 0);
}

fn is_mut_ref_param(td: TypeDesc) -> bool {
    if td.array_kind == ArrayKind.Fixed {
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteBuf || td.kind == TyKind.Struct {
        return td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.ByteSlice {
        return td.array_kind == ArrayKind.Slice && !td.is_ref && !td.is_const;
    }
    if td.kind == TyKind.Slice {
        if td.is_buf { return td.is_ref && !td.is_const; }
        return td.array_kind == ArrayKind.Slice && !td.is_ref && !td.is_const;
    }
    return td.is_ref && !td.is_const && (is_scalar_ty_kind(td.kind) || is_enum_or_variant_ty(td.kind));
}

fn push_unique_i32(arr: i32[>..]&, val: i32) {
    guard val >= 0 else { return; }
    for x in arr {
        if x == val { return; }
    }
    arr.push(val);
}

recursive fn record_used_type(db: const CompilerDb&, st: AnalysisState&, td: TypeDesc, depth: i32) {
    guard depth < 16 else { return; }
    if td.kind == TyKind.Slice {
        if is_enum_or_variant_ty(td.elem_kind) || td.elem_kind == TyKind.Struct {
            record_used_type(db, st, TypeDesc { kind: td.elem_kind, sym_id: td.sym_id, .. }, inc_i32(depth));
        }
        return;
    }
    if is_enum_or_variant_ty(td.kind) {
        push_unique_i32(st.used_types, td.sym_id);
        return;
    }
    if td.kind == TyKind.Struct && td.sym_id >= 0 && td.sym_id < db.symbols.len {
        for x in st.used_types {
            if x == td.sym_id { return; }
        }
        let snode = db.symbols[td.sym_id].decl_node;
        if snode >= 0 && snode < db.nodes.len {
            var f = db.nodes[snode].first;
            for step in db.nodes.len {
                guard f >= 0 && f < db.nodes.len else { break; }
                if db.nodes[f].kind == AstKind.FieldDecl {
                    let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
                    record_used_type(db, st, ftd, inc_i32(depth));
                }
                f = db.nodes[f].next;
            }
        }
        st.used_types.push(td.sym_id);
    }
}

// A reason is written after "unsupported " (the header, the diagnostics,
// `hiss check`): one given with the word drops it.
fn mark_skip(plan: FnPlan&, reason: const u8[:], sp: Span) {
    if plan.skipped { return; }
    plan.skipped = true;
    copy_bounded_str(plan.skip_reason, if slice_starts_with(reason, "unsupported ") { reason[12..] } else { reason });
    plan.skip_line = sp.line;
    plan.skip_col = sp.col;
}

// Appends `name` with each run of whitespace, line breaks too, as one space:
// a name quoted from source (a construct taken for a call, say) can span
// lines, and a reason is one line. False if it did not fit.
fn push_one_line(buf: u8[..256]&, name: const u8[:]) -> bool {
    var gap = false;
    for b in name {
        if b == ' ' || b == '\t' || b == '\n' || b == '\r' {
            gap = true;
            continue;
        }
        if gap && buf.len < buf.cap { buf.push(' '); }
        gap = false;
        if buf.len >= buf.cap { return false; }
        buf.push(b);
    }
    return true;
}

fn reason_push(buf: u8[..256]&, s: const u8[:]) {
    for b in s {
        if buf.len < buf.cap { buf.push(b); }
    }
}

// The struct whose field keeps a struct from translating, and that field:
// for `struct Outer { next: Inner? }`, Outer and `next`; inside the field's
// own struct if that is why (`struct A { b: B }`). -1, -1 if none.
recursive fn unsupported_struct_field(db: const CompilerDb&, sym_id: i32, depth: i32) -> i32, i32 {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return -1, -1; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return -1, -1; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref || !is_supported_value_ty(db, ftd, inc_i32(depth)) {
                let inner = if ftd.kind == TyKind.Struct || ftd.elem_kind == TyKind.Struct { ftd.sym_id } else { -1 };
                if !ftd.is_ref && inner >= 0 && inner != sym_id {
                    let s2, f2 = unsupported_struct_field(db, inner, inc_i32(depth));
                    if f2 >= 0 { return s2, f2; }
                }
                return sym_id, f;
            }
        }
        f = db.nodes[f].next;
    }
    return -1, -1;
}

// The name a type is of at its base, past `const`, `&`, `?`, parentheses
// and array suffixes: `Name` of `const Name&` and of `Name[4]`.
fn type_base_name(raw: const u8[:]) -> const u8[:] {
    var t = trim_ascii_ws(raw);
    for step in 16 {
        let no_ref, _ = strip_ref_suffix_v2(t);
        t = trim_ascii_ws(no_ref);
        if slice_ends_with(t, "?") && t.len > 1 { t = trim_ascii_ws(t[..dec_i64(t.len)]); continue; }
        if slice_starts_with(t, "const ") { t = trim_ascii_ws(t[6..]); continue; }
        if t.len >= 2 && t[0] == '(' && t[dec_i64(t.len)] == ')' { t = trim_ascii_ws(t[1..dec_i64(t.len)]); continue; }
        let lb = if slice_ends_with(t, "]") { find_outer_bracket(t) } else { -1 };
        if lb > 0 { t = trim_ascii_ws(t[..lb]); continue; }
        break;
    }
    return t;
}

// The type alias a type names at its base (type_base_name), or -1.
fn alias_named_in(db: const CompilerDb&, raw: const u8[:], file_id: i32) -> i32 {
    let sym = find_symbol_in_file(db, file_id, type_base_name(raw));
    return if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.TypeAliasSym { sym } else { -1 };
}

// The name a type is of at its base when nothing declares it where it is
// written (a type of a module not loaded: `Tpm`, `asn1::Tlv`), or "".
fn unknown_type_named_in(db: const CompilerDb&, raw: const u8[:], file_id: i32) -> const u8[:] {
    let t = type_base_name(raw);
    guard is_const_name(t) && ty_kind_from_prim_name_v2(t) == TyKind.Unknown else { return ""; }
    return if find_symbol_in_file(db, file_id, t) < 0 { t } else { "" };
}

// Why a type alias does not resolve (alias_target_desc): what it names,
// "alias of an array type u8[..255]", "alias of u32 in nodes".
fn push_alias_reason(db: const CompilerDb&, asym: i32, buf: u8[..256]&) {
    let tsp = db.symbols[asym].type_span;
    let target = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
    let is_array = target.array_kind != ArrayKind.None || is_slice_or_buf_ty(target.kind);
    reason_push(buf, if target.is_ref { "alias of a reference type " } else if is_array { "alias of an array type " } else { "alias of " });
    let _ = push_one_line(buf, trim_ascii_ws(text_of(db, tsp)));
}

// A skip reason for a type hiss does not translate: `what` and the type as
// written, and where a struct is why, the field and its type, which hiss
// otherwise drops without a word: "parameter type const Outer&: field
// Outer.next: Inner?"; where an alias is why, what it names.
fn type_reason(db: const CompilerDb&, what: const u8[:], raw_ty: const u8[:], file_id: i32, td: TypeDesc, buf: u8[..256]&) {
    buf.clear();
    reason_push(buf, what);
    reason_push(buf, " ");
    let _ = push_one_line(buf, trim_ascii_ws(raw_ty));
    let asym = if td.kind == TyKind.Unsupported { alias_named_in(db, raw_ty, file_id) } else { -1 };
    if asym >= 0 {
        reason_push(buf, ": ");
        push_alias_reason(db, asym, buf);
        return;
    }
    let unknown = if td.kind == TyKind.Unsupported { unknown_type_named_in(db, raw_ty, file_id) } else { "" };
    if unknown.len > 0 {
        reason_push(buf, ": unknown type ");
        reason_push(buf, unknown);
        return;
    }
    if td.kind == TyKind.Variant || td.elem_kind == TyKind.Variant {
        reason_push(buf, ": variant type");
        return;
    }
    let esym = if td.kind == TyKind.Enum || td.elem_kind == TyKind.Enum { td.sym_id } else { -1 };
    if esym >= 0 && !enum_is_supported(db, esym, 0) {
        let v, f = unsupported_enum_payload(db, esym);
        let en = db.symbols[esym].decl_node;
        if v >= 0 {
            reason_push(buf, ": ");
            push_variant_reason(db, esym, v, f, buf);
        } else if en >= 0 && en < db.nodes.len && db.nodes[en].first < 0 {
            reason_push(buf, ": enum without variants");
        }
        return;
    }
    let sym = if td.kind == TyKind.Struct || td.elem_kind == TyKind.Struct { td.sym_id } else { -1 };
    guard sym >= 0 && !struct_is_supported(db, sym, 0) else { return; }
    push_struct_drop(db, sym, buf);
}

// Why hiss does not declare a struct: ": field Outer.next: Inner?", the
// field whose type it does not translate, inside a nested struct if that is
// why (unsupported_struct_field).
fn push_struct_drop(db: const CompilerDb&, sym: i32, buf: u8[..256]&) {
    let s, f = unsupported_struct_field(db, sym, 0);
    guard f >= 0 else { return; }
    reason_push(buf, ": ");
    push_member_reason(db, "field ", s, f, buf);
}

// "field Opt.a: i64?" or "variant Shape.Circle: field r: Opt": a member
// of type `sym` (`f`), and the type it has, as written.
fn push_member_reason(db: const CompilerDb&, what: const u8[:], sym: i32, f: i32, buf: u8[..256]&) {
    reason_push(buf, what);
    reason_push(buf, strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[sym].name_span))));
    reason_push(buf, ".");
    reason_push(buf, trim_ascii_ws(text_of(db, db.nodes[f].span)));
    reason_push(buf, ": ");
    let _ = push_one_line(buf, trim_ascii_ws(text_of(db, db.nodes[f].aux_span)));
}

// A declaration hiss leaves out of the module that is no function: the
// keyword declaring it (`struct`, `enum`, `type`, `const`, `let`, `var`),
// its name, why, and where. `hiss check` lists them after the functions,
// the module's header and the diagnostics after the skipped functions.
struct DeclSkip {
    kind:    u8[..8] = [],
    name:    Span,
    file_id: i32       = -1,
    reason:  u8[..256] = [],
    line:    i32       = 0,
    col:     i32       = 0,
}

// The variant and payload field that keep an enum from translating
// (enum_is_supported), or -1, -1.
fn unsupported_enum_payload(db: const CompilerDb&, sym: i32) -> i32, i32 {
    let node_id = db.symbols[sym].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return -1, -1; }
    var v = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        var pf = db.nodes[v].first;
        for ps in db.nodes.len {
            guard pf >= 0 && pf < db.nodes.len else { break; }
            if db.nodes[pf].kind == AstKind.FieldDecl {
                let ftd = parse_type_desc(db, text_of(db, db.nodes[pf].aux_span), db.nodes[pf].aux_span.file_id);
                if ftd.is_ref || !is_supported_value_ty(db, ftd, 1) { return v, pf; }
            }
            pf = db.nodes[pf].next;
        }
        v = db.nodes[v].next;
    }
    return -1, -1;
}

// "variant E.V: field v: i64?": the variant of enum `sym` and the payload
// field (unsupported_enum_payload) that keep it from translating.
fn push_variant_reason(db: const CompilerDb&, sym: i32, v: i32, f: i32, why: u8[..256]&) {
    reason_push(why, "variant ");
    reason_push(why, strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[sym].name_span))));
    reason_push(why, ".");
    reason_push(why, trim_ascii_ws(text_of(db, db.nodes[v].span)));
    reason_push(why, ": field ");
    reason_push(why, trim_ascii_ws(text_of(db, db.nodes[f].span)));
    reason_push(why, ": ");
    let _ = push_one_line(why, trim_ascii_ws(text_of(db, db.nodes[f].aux_span)));
}

// The first field of a struct whose type keeps it from translating, where
// a report of the struct points; -1 if none.
fn own_unsupported_field(db: const CompilerDb&, sym: i32) -> i32 {
    let node_id = db.symbols[sym].decl_node;
    var f = if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].first } else { -1 };
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if ftd.is_ref || !is_supported_value_ty(db, ftd, 1) { return f; }
        }
        f = db.nodes[f].next;
    }
    return -1;
}

fn push_decl_skip(db: const CompilerDb&, kind: const u8[:], decl: i32, at: i32, reason: const u8[:], out: DeclSkip[>..]&) {
    let where = if at >= 0 && at < db.nodes.len { db.nodes[at].span } else { db.nodes[decl].span };
    var d = DeclSkip { name: db.nodes[decl].span, file_id: db.nodes[decl].span.file_id, line: where.line, col: where.col, .. };
    copy_bounded_str(d.kind, kind);
    copy_bounded_str(d.reason, reason);
    out.push(d);
}

// Why hiss leaves out a struct, an enum or a type alias, and the node that
// is about; false if it declares it.
fn type_decl_problem(db: const CompilerDb&, decl: i32, why: u8[..256]&) -> bool, i32 {
    why.clear();
    let k = db.nodes[decl].kind;
    let sym = db.nodes[decl].ref_sym;
    guard sym >= 0 && sym < db.symbols.len else { reason_push(why, "declaration hiss does not resolve"); return true, -1; }
    if (k == AstKind.StructDecl || k == AstKind.EnumDecl) && db.nodes[decl].gen_count > 0 {
        reason_push(why, if k == AstKind.StructDecl { "generic struct" } else { "generic enum" });
        return true, -1;
    }
    if k == AstKind.StructDecl {
        guard !struct_is_supported(db, sym, 0) else { return false, -1; }
        let s, f = unsupported_struct_field(db, sym, 0);
        if f >= 0 { push_member_reason(db, "field ", s, f, why); }
        else { reason_push(why, "struct hiss does not translate"); }
        return true, own_unsupported_field(db, sym);
    }
    if k == AstKind.EnumDecl {
        guard !enum_is_supported(db, sym, 0) else { return false, -1; }
        let v, f = unsupported_enum_payload(db, sym);
        guard v >= 0 else { reason_push(why, if db.nodes[decl].first < 0 { "enum without variants" } else { "enum hiss does not translate" }); return true, -1; }
        push_variant_reason(db, sym, v, f, why);
        return true, f;
    }
    guard k == AstKind.TypeAlias && !alias_is_declared(db, sym) else { return false, -1; }
    let tsp = db.symbols[sym].type_span;
    type_reason(db, "aliased type", text_of(db, tsp), tsp.file_id, parse_type_desc(db, text_of(db, tsp), tsp.file_id), why);
    return true, -1;
}

// Every declaration of the files translated that hiss leaves out of the
// module, besides functions: structs and enums it does not translate (the
// field or variant why), type aliases of a type it does not, constants it
// cannot declare (const_problem), global variables. Under --fn none: the
// module holds what the selected functions use, and those that use one of
// these are skipped, naming it.
fn collect_decl_skips(db: const CompilerDb&, st: const AnalysisState&, out: DeclSkip[>..]&) {
    out.clear();
    guard !st.fn_filtered else { return; }
    var why:   u8[..256] = [];
    var stack: i32[..32] = [];
    for fi in db.files.len {
        guard db.files[fi].is_target else { continue; }
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            let sym = db.nodes[cur].ref_sym;
            if k == AstKind.StructDecl || k == AstKind.EnumDecl || k == AstKind.TypeAlias {
                let bad, at = type_decl_problem(db, cur, why);
                let kw = if k == AstKind.StructDecl { "struct" } else if k == AstKind.EnumDecl { "enum" } else { "type" };
                if bad { push_decl_skip(db, kw, cur, at, why[..], out); }
            } else if k == AstKind.LetDecl && is_var_global_sym(db, sym) {
                let g = gvar_index(st, sym);
                if !gvar_threaded(st, g) {
                    why.clear();
                    reason_push(why, "global mutable variable");
                    if g >= 0 {
                        reason_push(why, ": ");
                        reason_push(why, st.gvars[g].why[..]);
                    }
                    push_decl_skip(db, "var", cur, cur, why[..], out);
                }
            } else if (k == AstKind.ConstDecl || k == AstKind.LetDecl) && sym >= 0 && sym < db.symbols.len && !const_is_declared(db, sym) {
                stack.clear();
                let _, at = const_problem(db, sym, st.debug_mode, stack, why);
                const_left_reason(db, st, sym, why);
                let kw = if db.symbols[sym].is_var { "var" } else if k == AstKind.ConstDecl { "const" } else { "let" };
                push_decl_skip(db, kw, cur, at, why[..], out);
            } else if k == AstKind.LetDecl && sym >= 0 && i32_in_slice(st.written_lets[..], sym) {
                // Every declaration hiss translates is declared, but a `let`
                // the program writes is no constant (collect_written_lets).
                why.clear();
                reason_push(why, "let global the program writes");
                push_decl_skip(db, "let", cur, cur, why[..], out);
            }
            cur = db.nodes[cur].next;
        }
    }
}

// Whether a name quoted from source is a name: `a`, `ns::a`, `T.v`. Not
// text hiss took for one, such as `par for i in xs` or a block argument.
fn is_name_text(s: const u8[:]) -> bool {
    guard s.len > 0 else { return false; }
    for b in s {
        let ok = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == ':' || b == '.';
        if !ok { return false; }
    }
    return true;
}

fn mark_skip_callee(plan: FnPlan&, prefix: const u8[:], name: const u8[:], sp: Span) {
    if plan.skipped { return; }
    var buf: u8[..256] = [];
    copy_bounded_str(buf, prefix);
    if !push_one_line(buf, name) && buf.len >= 3 {
        buf[sub_i64(buf.len, 3)] = '.';
        buf[sub_i64(buf.len, 2)] = '.';
        buf[sub_i64(buf.len, 1)] = '.';
    }
    plan.skipped = true;
    copy_bounded_str(plan.skip_reason, buf[..]);
    plan.skip_line = sp.line;
    plan.skip_col = sp.col;
}

fn str_in_list(list: const u8[..64][>..]&, s: const u8[:]) -> bool {
    for item in list {
        if item[..] == s { return true; }
    }
    return false;
}

fn push_unique_name64(list: u8[..64][>..]&, s: const u8[:]) {
    if s.len == 0 || str_in_list(list, s) { return; }
    var b: u8[..64] = [];
    copy_bounded_str(b, s);
    list.push(b);
}

fn collect_param_slice_provenance(
    db:        const CompilerDb&,
    fn_node:   i32,
    mut_bufs:  u8[..64][>..]&,
    safe_srcs: u8[..64][>..]&,
) {
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let td = parse_type_desc(db, text_of(db, db.nodes[child].aux_span), db.nodes[child].aux_span.file_id);
            let pn = trim_ascii_ws(text_of(db, db.nodes[child].span));
            if td.kind == TyKind.ByteBuf && td.is_ref && !td.is_const {
                push_unique_name64(mut_bufs, pn);
            } else if (td.kind == TyKind.ByteSlice || td.kind == TyKind.Slice) && td.is_const && !td.is_buf {
                push_unique_name64(safe_srcs, pn);
            }
        }
        child = db.nodes[child].next;
    }
}

recursive fn expr_traces_to_safe_src(
    db:        const CompilerDb&,
    node_id:   i32,
    safe_srcs: const u8[..64][>..]&,
    mut_bufs:  const u8[..64][>..]&,
) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.StringLit { return true; }
    if k == AstKind.Ident {
        let nm = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        if str_in_list(mut_bufs, nm) { return false; }
        return str_in_list(safe_srcs, nm);
    }
    if k == AstKind.SliceExpr {
        return expr_traces_to_safe_src(db, db.nodes[node_id].first, safe_srcs, mut_bufs);
    }
    if k == AstKind.CallExpr {
        let callee = find_fn_decl_in_file_argc(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)), count_call_args(db, node_id));
        if callee >= 0 {
            var arg = db.nodes[node_id].first;
            var any_safe = false;
            for step in db.nodes.len {
                guard arg >= 0 && arg < db.nodes.len else { break; }
                let tk = db.nodes[arg].ty_kind;
                if tk == TyKind.ByteSlice || tk == TyKind.Slice {
                    if !expr_traces_to_safe_src(db, arg, safe_srcs, mut_bufs) { return false; }
                    any_safe = true;
                }
                arg = db.nodes[arg].next;
            }
            return any_safe;
        }
    }
    return false;
}

fn slice_ret_avoids_mut_bufs(db: const CompilerDb&, fn_node: i32) -> bool {
    var mut_bufs:  u8[..64][>..] = [];
    var safe_srcs: u8[..64][>..] = [];
    collect_param_slice_provenance(db, fn_node, mut_bufs, safe_srcs);
    if mut_bufs.len == 0 { return true; }
    if safe_srcs.len == 0 { return false; }
    var body: i32 = -1;
    var ch = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard ch >= 0 && ch < db.nodes.len else { break; }
        if db.nodes[ch].kind == AstKind.Block { body = ch; }
        ch = db.nodes[ch].next;
    }
    guard body >= 0 else { return false; }
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if k == AstKind.LetDecl && db.nodes[cur].first >= 0 {
            let rhs = db.nodes[cur].first;
            if expr_traces_to_safe_src(db, rhs, safe_srcs, mut_bufs) {
                let lhs = trim_ascii_ws(text_of(db, db.nodes[cur].span));
                if slice_find(lhs, ",") < 0 {
                    push_unique_name64(safe_srcs, lhs);
                } else {
                    let p0, _, _ = split_at_str(lhs, ",");
                    push_unique_name64(safe_srcs, trim_ascii_ws(p0));
                }
            }
        } else if k == AstKind.AssignStmt {
            let lhs = trim_ascii_ws(text_of(db, db.nodes[cur].span));
            let rhs = db.nodes[cur].first;
            if (db.nodes[cur].flags & ASSIGN_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0 {
                if lhs.len > 0 {
                    let p0, _, _ = split_at_str(lhs, ",");
                    if str_in_list(safe_srcs, trim_ascii_ws(p0)) && rhs >= 0
                        && !expr_traces_to_safe_src(db, rhs, safe_srcs, mut_bufs) {
                        return false;
                    }
                }
            } else if str_in_list(safe_srcs, lhs) && rhs >= 0
                && !expr_traces_to_safe_src(db, rhs, safe_srcs, mut_bufs) {
                return false;
            }
        } else if k == AstKind.ReturnStmt {
            let r0 = db.nodes[cur].first;
            if r0 >= 0 && !expr_traces_to_safe_src(db, r0, safe_srcs, mut_bufs) {
                return false;
            }
        }
        cur = advance_preorder(db, body, cur);
    }
    return true;
}

fn check_return_types(db: const CompilerDb&, plan: FnPlan&, has_mut_byte_buf: bool) -> bool {
    let ret_sp = db.nodes[plan.fn_node].aux_span;
    let raw = trim_ascii_ws(text_of(db, ret_sp));
    if raw.len == 0 || raw == "void" {
        plan.ret_is_void = true;
        plan.ret_count = 0;
        return true;
    }
    var rest = raw;
    var count: i32 = 0;
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_top_type_comma(rest);
        let td = parse_type_desc(db, part, ret_sp.file_id);
        if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { plan.has_float = true; }
        var why: u8[..256] = [];
        type_reason(db, "return type", part, ret_sp.file_id, td, why);
        // A reference result is not translated. A growable array result
        // (`u8[>..]`, `u8[>..<]`, `T[>..]`), alone or among several, is: a
        // value the caller owns, built in its destination, a returned local
        // moved, storage reaching it only through `copy` (goose_spec.md
        // §4.1, §7.3). Nothing aliases it, so it is the `Array` a builder
        // is, with nothing to write back.
        if td.is_ref {
            mark_skip(plan, why[..], ret_sp);
            return false;
        }
        if (td.kind == TyKind.ByteSlice || td.kind == TyKind.Slice) && td.array_kind == ArrayKind.Slice {
            if !td.is_const {
                mark_skip(plan, why[..], ret_sp);
                return false;
            }
            if has_mut_byte_buf && !slice_ret_avoids_mut_bufs(db, plan.fn_node) {
                mark_skip(plan, "slice return with mutable buffer param", ret_sp);
                return false;
            }
        }
        if !is_supported_value_ty(db, td, 0) {
            mark_skip(plan, why[..], ret_sp);
            return false;
        }
        count = inc_i32(count);
        if !has_comma { break; }
        rest = tail;
    }
    plan.ret_is_void = false;
    plan.ret_count = count;
    return true;
}

// An `extern fn` (goose_spec.md §7.10): a C function, which hiss declares
// opaque, its type without a body (emit/lean.goose write_extern_decl).
fn is_extern_fn(db: const CompilerDb&, fn_node: i32) -> bool {
    return (db.nodes[fn_node].flags & FN_FLAG_EXTERN) != 0 || (db.nodes[fn_node].mod_flags & FN_MOD_EXTERN) != 0;
}

// `extern pure fn`: no effects, so equal arguments give equal results.
fn is_pure_extern_fn(db: const CompilerDb&, fn_node: i32) -> bool {
    return is_extern_fn(db, fn_node) && (db.nodes[fn_node].mod_flags & FN_MOD_PURE) != 0;
}

// The C symbol of an extern fn: the string after `=` (or, deprecated,
// after `extern`), else its Goose leaf name (goose_spec.md §7.10).
fn extern_c_symbol(db: const CompilerDb&, fn_node: i32) -> const u8[:] {
    let sym_n = db.nodes[fn_node].ext_sym_node;
    if sym_n >= 0 && sym_n < db.nodes.len { return text_of(db, db.nodes[sym_n].span); }
    return strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[fn_node].span)));
}

let EXTERN_EFFECTS_REASON = "extern fn with effects (use --io)";

// An extern fn has no body to check. One whose calls hiss writes as a
// Hiss builtin (min, popcount, ...) is not declared. `extern pure fn`
// promises no effects. Any other extern may have some, an abort or a crash
// in C among them: with --io it is an IO action that may abort, and its
// callers are IO too (propagate_one_round); without --io it is skipped.
fn check_extern_header(db: const CompilerDb&, plan: FnPlan&, allow_io: bool) -> bool {
    // A std model's parameters are read as any function's (prepare_std_models).
    if plan.std_model { return true; }
    let sp = db.nodes[plan.fn_node].span;
    if is_scalar_builtin_name(trim_ascii_ws(text_of(db, sp))) {
        plan.selected = false;
        plan.builtin_extern = true;
        return false;
    }
    if is_pure_extern_fn(db, plan.fn_node) { return true; }
    guard allow_io else {
        mark_skip(plan, EXTERN_EFFECTS_REASON, sp);
        return false;
    }
    plan.may_abort = true;
    plan.uses_io = true;
    return true;
}

fn check_fn_header(db: const CompilerDb&, plan: FnPlan&, allow_io: bool) -> bool {
    let flags = db.nodes[plan.fn_node].flags;
    let mflags = db.nodes[plan.fn_node].mod_flags;
    let sp = db.nodes[plan.fn_node].span;
    if is_extern_fn(db, plan.fn_node) && !check_extern_header(db, plan, allow_io) {
        return false;
    }
    if (flags & FN_FLAG_GENERIC) != 0 || (mflags & FN_MOD_GENERIC) != 0 {
        mark_skip(plan, "generic fn", sp);
        return false;
    }
    // A coroutine's body yields (goose_spec.md §7.16); written as a function,
    // it lost its `yield`s.
    if (mflags & FN_MOD_CORO) != 0 {
        mark_skip(plan, "coro fn", sp);
        return false;
    }
    // `requires cond` is an assert that runs first in the body (goose_spec.md
    // §7.17), and an `ensures` follows it; written without, the function
    // would not abort where Goose does.
    if (mflags & FN_MOD_CLAUSE) != 0 {
        mark_skip(plan, "requires or ensures clause", sp);
        return false;
    }
    if (flags & FN_FLAG_RECURSIVE) != 0 || (mflags & FN_MOD_RECURSIVE) != 0 {
        plan.is_recursive = true;
    }
    if (mflags & FN_MOD_INLINE) != 0 { plan.is_inline = true; }
    if (mflags & FN_MOD_SIMD) != 0 { plan.is_simd = true; }
    var mut_refs:         i32  = 0;
    var struct_mut_refs:  i32  = 0;
    var has_mut_byte_buf: bool = false;
    var child = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let ck = db.nodes[child].kind;
        if ck == AstKind.ParamDecl {
            let ty_text = text_of(db, db.nodes[child].aux_span);
            if trim_ascii_ws(ty_text).len == 0 {
                mark_skip(plan, "untyped parameter", db.nodes[child].span);
                return false;
            }
            let td = parse_type_desc(db, ty_text, db.nodes[child].aux_span.file_id);
            if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { plan.has_float = true; }
            if !is_supported_param_ty(db, td) {
                var why: u8[..256] = [];
                type_reason(db, "parameter type", ty_text, db.nodes[child].aux_span.file_id, td, why);
                mark_skip(plan, why[..], db.nodes[child].span);
                return false;
            }
            if (db.nodes[child].extra_flags & PARAM_FLAG_DISTINCT) != 0 && !param_holds_storage(db, td, ty_text) {
                let pname = trim_ascii_ws(text_of(db, db.nodes[child].span));
                mark_skip_callee(plan, "distinct parameter whose type holds no reference or slice: ", pname, db.nodes[child].span);
                return false;
            }
            if is_mut_ref_param(td) {
                mut_refs = inc_i32(mut_refs);
                if td.kind == TyKind.ByteBuf { has_mut_byte_buf = true; }
                if td.kind == TyKind.Struct {
                    struct_mut_refs = inc_i32(struct_mut_refs);
                    if struct_mut_refs > 1 {
                        mark_skip(plan, "multiple mutable struct& parameters", db.nodes[child].span);
                        return false;
                    }
                }
            }
        } else if ck == AstKind.Block {
            plan.body_node = child;
        }
        child = db.nodes[child].next;
    }
    plan.mut_ref_count = mut_refs;
    return check_return_types(db, plan, has_mut_byte_buf);
}

fn effective_fn_ns(db: const CompilerDb&, fn_node: i32, file_id: i32) -> const u8[:] {
    let decl_ns = trim_ascii_ws(text_of(db, db.nodes[fn_node].decl_ns_span));
    if decl_ns.len > 0 { return decl_ns; }
    if (db.nodes[fn_node].extra_flags & IDENT_FLAG_GLOBAL_QUAL) != 0 { return ""; }
    if file_id >= 0 && file_id < db.files.len {
        return trim_ascii_ws(text_of(db, db.files[file_id].ns_span));
    }
    return "";
}

fn find_plan_by_name(db: const CompilerDb&, st: const AnalysisState&, name: const u8[:]) -> i32 {
    let has_ns = slice_find(name, "::") >= 0;
    let bare = strip_ns_prefix(name);
    var first_leaf: i32 = -1;
    for i in st.plans.len {
        let p_node = st.plans[i].fn_node;
        let pname = trim_ascii_ws(text_of(db, db.nodes[p_node].span));
        if has_ns {
            let pns = effective_fn_ns(db, p_node, st.plans[i].file_id);
            let want_ns = trim_ascii_ws(name[..slice_find(name, "::")]);
            if pns == want_ns && pname == bare {
                return i as i32;
            }
        } else if pname == name {
            if first_leaf < 0 { first_leaf = i as i32; }
            if effective_fn_ns(db, p_node, st.plans[i].file_id).len == 0 {
                return i as i32;
            }
        }
    }
    return if has_ns { -1 } else { first_leaf };
}

fn plan_param_sig_matches_call(db: const CompilerDb&, fn_node: i32, call_node: i32) -> bool {
    return plan_param_sig_score(db, fn_node, call_node) > 0;
}

fn record_ovl_candidate(
    score:     i32,
    idx:       i32,
    exact_m:   i32&,
    exact_amb: bool&,
    widen_m:   i32&,
    widen_amb: bool&,
) {
    if score == 2 {
        if exact_m >= 0 { exact_amb = true; }
        exact_m = idx;
    } else if score == 1 {
        if widen_m >= 0 { widen_amb = true; }
        widen_m = idx;
    }
}

fn find_plan_by_node(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let sym = db.nodes[node_id].ref_sym;
    if sym >= 0 && sym < st.sym_to_plan.len {
        let pidx = st.sym_to_plan[sym];
        if pidx >= 0 && pidx < st.plans.len {
            let p_node = st.plans[pidx].fn_node;
            // A call left pointing at a generic function (no instance took
            // it, sema/generics.goose) is a call of that function, whatever
            // other overloads its name has.
            if is_generic_template(db, p_node) { return pidx; }
            if fn_accepts_argc(db, p_node, count_call_args(db, node_id)) && !st.plans[pidx].mangle_types {
                return pidx;
            }
        }
    }
    let raw_name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    var resolved: u8[>..] = [];
    let name = if resolve_ns_alias_dyn(db, fid, raw_name, resolved) { resolved[..] } else { raw_name };
    let argc = count_call_args(db, node_id);
    let has_ns = slice_find(name, "::") >= 0;
    let bare = strip_ns_prefix(name);
    let want_ns = if has_ns {
        trim_ascii_ws(name[..slice_find(name, "::")])
    } else if fid >= 0 && fid < db.files.len {
        trim_ascii_ws(text_of(db, db.files[fid].ns_span))
    } else {
        ""
    };
    var ns_arity_match:  i32 = -1;
    var any_arity_match: i32 = -1;
    // Same-arity overloads (mangle_types): exact match beats widening/decay;
    // if tied or unmatched, return -1 rather than picking arbitrarily.
    var ovl_seen:      bool = false;
    var exact_match:   i32  = -1;
    var exact_amb:     bool = false;
    var widen_match:   i32  = -1;
    var widen_amb:     bool = false;
    var any_ovl_seen:  bool = false;
    var any_exact_m:   i32  = -1;
    var any_exact_amb: bool = false;
    var any_widen_m:   i32  = -1;
    var any_widen_amb: bool = false;
    for i in st.plans.len {
        let p_node = st.plans[i].fn_node;
        let pname = trim_ascii_ws(text_of(db, db.nodes[p_node].span));
        guard pname == bare && fn_accepts_argc(db, p_node, argc) else { continue; }
        let pns = effective_fn_ns(db, p_node, st.plans[i].file_id);
        let same_ns = if has_ns { pns == want_ns } else { pns == want_ns || pns.len == 0 };
        if same_ns {
            if st.plans[i].mangle_types {
                ovl_seen = true;
                record_ovl_candidate(plan_param_sig_score(db, p_node, node_id), i as i32, exact_match, exact_amb, widen_match, widen_amb);
                continue;
            }
            if plan_param_sig_matches_call(db, p_node, node_id) { return i as i32; }
            if ns_arity_match < 0 || pns == want_ns { ns_arity_match = i as i32; }
        } else if !has_ns {
            if st.plans[i].mangle_types {
                any_ovl_seen = true;
                record_ovl_candidate(plan_param_sig_score(db, p_node, node_id), i as i32, any_exact_m, any_exact_amb, any_widen_m, any_widen_amb);
            } else if any_arity_match < 0 {
                any_arity_match = i as i32;
            }
        }
    }
    if ovl_seen {
        if exact_match >= 0 { return if exact_amb { -1 } else { exact_match }; }
        return if widen_amb { -1 } else { widen_match };
    }
    if ns_arity_match >= 0 { return ns_arity_match; }
    if has_ns { return -1; }
    if any_ovl_seen {
        if any_exact_m >= 0 { return if any_exact_amb { -1 } else { any_exact_m }; }
        return if any_widen_amb { -1 } else { any_widen_m };
    }
    if any_arity_match >= 0 { return any_arity_match; }
    return find_plan_by_name(db, st, name);
}

fn is_supported_bin_op(op: u8) -> bool {
    if op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV || op == TOK_MOD {
        return true;
    }
    if op == TOK_EQ || op == TOK_NE || op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE {
        return true;
    }
    if op == TOK_REF_EQ || op == TOK_REF_NE { return true; }
    if op == TOK_ANDAND || op == TOK_OROR { return true; }
    if op == TOK_AMP || op == TOK_PIPE || op == TOK_CARET { return true; }
    return op == TOK_SHL || op == TOK_SHR;
}

fn is_debug_checked_bin(op: u8, ty: TyKind) -> bool {
    if !is_signed_ty(ty) { return false; }
    return op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL || op == TOK_DIV;
}

fn is_extra_pure_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    if base == "abs" || base == "clamp" || base == "copy" || base == "default" { return true; }
    if base == "div_euclid" || base == "rem" || base == "abort" || base == "panic" || base == "exit" { return true; }
    return false;
}

// The builtins hiss lean --io translates (and plain hiss lean skips):
// print and exit, which need `IO`, and format and str, which render values
// as print does into bytes.
fn is_io_builtin(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "print" || base == "format" || base == "str" || base == "exit";
}

fn io_builtin_needs_io(name: const u8[:]) -> bool {
    let base = strip_ns_prefix(name);
    return base == "print" || base == "exit";
}

// Whether print, format and str render a value as Goose does: a byte string
// as its bytes, an integer or a bool through Lean's toString, which writes
// them as Goose does. Not a value of a type Goose writes otherwise: a float
// (Goose writes the shortest decimal that reads back, `0.1`; toString
// another), an array of another element (`[1, 2]`, not `#[1, 2]`), a
// struct, an enum, an optional; nor one whose type the sema did not infer,
// which toString would write as whatever it is.
fn is_rendered_arg(db: const CompilerDb&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.StringLit || k == AstKind.CharLit || k == AstKind.IntLit || k == AstKind.BoolLit { return true; }
    let tk = db.nodes[node_id].ty_kind;
    return tk == TyKind.ByteSlice || tk == TyKind.ByteBuf || tk == TyKind.Bool || is_int_or_lit(tk);
}

// Why hiss lean --io cannot translate a call of an I/O builtin, or "": an
// argument it does not render, format into something other than a growable
// byte buffer variable or field, exit without one integer.
fn io_builtin_call_problem(db: const CompilerDb&, node_id: i32) -> const u8[:], i32 {
    let base = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
    var a = db.nodes[node_id].first;
    if base == "exit" {
        let ok = a >= 0 && db.nodes[a].next < 0
            && (is_int_ty(db.nodes[a].ty_kind) || db.nodes[a].ty_kind == TyKind.IntLit || db.nodes[a].kind == AstKind.IntLit);
        return if ok { "" } else { "io builtin exit without one integer code" }, node_id;
    }
    if base == "format" {
        var root = a;
        for step in db.nodes.len {
            guard root >= 0 && db.nodes[root].kind == AstKind.FieldExpr else { break; }
            root = db.nodes[root].first;
        }
        let grows = a >= 0 && db.nodes[a].ty_kind == TyKind.ByteBuf
            && (db.nodes[a].array_kind == ArrayKind.Grow || db.nodes[a].array_kind == ArrayKind.GrowShrink);
        guard root >= 0 && db.nodes[root].kind == AstKind.Ident && grows else {
            return "io builtin format into a value that is not a growable byte buffer", node_id;
        }
        a = db.nodes[a].next;
    }
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        if !is_rendered_arg(db, a) {
            let unknown = db.nodes[a].ty_kind == TyKind.Unknown || db.nodes[a].ty_kind == TyKind.Unsupported;
            return if unknown { "io builtin argument of a type hiss does not infer: " } else { "io builtin argument hiss does not render as Goose does: " }, a;
        }
        a = db.nodes[a].next;
    }
    return "", -1;
}

fn check_minmax_builtin(db: const CompilerDb&, node_id: i32) -> bool {
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    guard a0 >= 0 && a1 >= 0 else { return false; }
    let t0 = db.nodes[a0].ty_kind;
    let t1 = db.nodes[a1].ty_kind;
    return (is_int_or_lit(t0) || is_float_ty(t0)) && (is_int_or_lit(t1) || is_float_ty(t1))
        && unify_num_ty(t0, t1) != TyKind.Unknown;
}

fn check_unary_builtin(db: const CompilerDb&, node_id: i32, name: const u8[:], base: const u8[:]) -> bool {
    if base == "copy" { return true; }
    let a0 = db.nodes[node_id].first;
    let t0 = if a0 >= 0 { db.nodes[a0].ty_kind } else { TyKind.Unknown };
    if is_bit_builtin(name) {
        return t0 == TyKind.IntLit || (is_int_ty(t0) && !is_signed_ty(t0));
    }
    if is_ct_barrier_builtin(name) {
        let want = if base == "ct_barrier_u8" { TyKind.U8 } else if base == "ct_barrier_u32" { TyKind.U32 } else { TyKind.U64 };
        return t0 == TyKind.IntLit || t0 == want;
    }
    return false;
}

fn check_binary_builtin(db: const CompilerDb&, node_id: i32, name: const u8[:], base: const u8[:]) -> bool {
    if base == "div_euclid" || base == "rem" { return true; }
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    guard a0 >= 0 && a1 >= 0 else { return false; }
    if is_minmax_builtin(name) { return check_minmax_builtin(db, node_id); }
    if is_mulhi_u64_builtin(name) {
        return is_int_or_lit(db.nodes[a0].ty_kind) && is_int_or_lit(db.nodes[a1].ty_kind);
    }
    if is_read_u64le_builtin(name) {
        let bt = db.nodes[a0].ty_kind;
        return (bt == TyKind.ByteSlice || bt == TyKind.ByteBuf) && is_int_or_lit(db.nodes[a1].ty_kind);
    }
    return false;
}

fn check_scalar_builtin_call(db: const CompilerDb&, node_id: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.CallExpr else { return false; }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let base = strip_ns_prefix(name);
    let argc = count_call_args(db, node_id);
    if (base == "abort" || base == "panic" || base == "exit") && argc <= 1 { return true; }
    if base == "default" && argc == 0 {
        let dt = db.nodes[node_id].ty_kind;
        return dt != TyKind.Unknown && dt != TyKind.Unsupported;
    }
    if argc == 1 { return check_unary_builtin(db, node_id, name, base); }
    if argc == 2 { return check_binary_builtin(db, node_id, name, base); }
    return false;
}

// Calls into Goose's standard library (goose_spec.md §12). hiss reads no
// std module: a call of a function the program does not declare, where it
// reaches std's, is written as a Hiss model of std's function
// (lean/Hiss/Prelude.lean), for the argument types std takes.

// Whether the program declares a function `bare` in namespace `ns` ("" the
// global one), generic, extern or skipped.
fn program_declares_fn(db: const CompilerDb&, st: const AnalysisState&, ns: const u8[:], bare: const u8[:]) -> bool {
    for p in st.plans {
        guard !p.std_decl && trim_ascii_ws(text_of(db, db.nodes[p.fn_node].span)) == bare else { continue; }
        if effective_fn_ns(db, p.fn_node, p.file_id) == ns { return true; }
    }
    return false;
}

// Whether a function nested in `fn_node` is named `bare`: in its scope a
// call of `bare` resolves to it (goose_spec.md §7.5, §11.1).
fn fn_nests_fn_named(db: const CompilerDb&, fn_node: i32, bare: const u8[:]) -> bool {
    var cur = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.FnDecl && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == bare {
            return true;
        }
        cur = advance_preorder(db, fn_node, cur);
    }
    return false;
}

// Whether a call of `bare`, which std declares in namespace `home`, reaches
// std's (goose_spec.md §11.1). hiss read every module the program imports
// (closed_world), so no module it did not read declares the name. The call
// names std's namespace (`binary::u32be`, `::position`), or, unqualified or
// as a method (`s.starts_with(p)`), a global function of std. The program
// declares no function of that name in the namespace called, nor, for an
// unqualified call, in the caller's (an unqualified name resolves there
// first, then in the global namespace, and overload sets never merge),
// where no other std module declares one either; and none is nested in the
// caller.
fn std_call_reaches_std(db: const CompilerDb&, st: const AnalysisState&, plan_idx: i32, node_id: i32, home: const u8[:]) -> bool {
    guard st.closed_world else { return false; }
    let raw = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    var resolved: u8[>..] = [];
    let is_call = db.nodes[node_id].kind == AstKind.CallExpr;
    let name = if is_call && resolve_ns_alias_dyn(db, fid, raw, resolved) { resolved[..] } else { raw };
    let bare = strip_ns_prefix(name);
    let at = slice_find(name, "::");
    let caller = st.plans[plan_idx];
    if at >= 0 {
        let qual = trim_ascii_ws(name[..at]);
        guard qual == home && !program_declares_fn(db, st, qual, bare) else { return false; }
    } else {
        guard home.len == 0 && !program_declares_fn(db, st, "", bare) else { return false; }
        let caller_ns = effective_fn_ns(db, caller.fn_node, caller.file_id);
        if caller_ns.len > 0 {
            guard !std_ns_declares(caller_ns, bare) && !program_declares_fn(db, st, caller_ns, bare) else { return false; }
        }
    }
    return !fn_nests_fn_named(db, caller.fn_node, bare);
}

// The element type of an array or slice argument, Unknown for another.
fn seq_elem_kind(db: const CompilerDb&, node_id: i32) -> TyKind {
    guard node_id >= 0 && node_id < db.nodes.len else { return TyKind.Unknown; }
    let k = db.nodes[node_id].ty_kind;
    if k == TyKind.ByteSlice || k == TyKind.ByteBuf { return TyKind.U8; }
    if k == TyKind.Slice { return db.nodes[node_id].elem_ty; }
    return TyKind.Unknown;
}

// An element type whose `==` the models compare with Lean's: an integer
// or a bool (goose_spec.md §4.5).
fn is_eq_elem_kind(k: TyKind) -> bool {
    return is_int_ty(k) || k == TyKind.Bool;
}

// An argument at exactly the type `want`, with no conversion.
fn arg_has_kind(db: const CompilerDb&, node_id: i32, want: TyKind) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    return db.nodes[node_id].ty_kind == want && db.nodes[node_id].coerce_ty == TyKind.Unknown;
}

// Whether a call's arguments have types at which std's function `bare` is
// what the Hiss model computes (stdlib/std.goose, stdlib/binary.goose):
// `rotl` and `rotr` of a u32 or a u64 by a count of any integer type,
// `byte_swap` of a u16, u32 or u64, `position`, `find`, `rfind`,
// `starts_with` and `ends_with` over arrays or slices of integers or bools,
// `compare` of two byte strings, and binary's readers of a byte string at
// an integer position. No trailing block: `find(xs) { ... }` is another
// function.
fn std_pure_args_fit(db: const CompilerDb&, node_id: i32, bare: const u8[:]) -> bool {
    let a0 = db.nodes[node_id].first;
    let a1 = if a0 >= 0 { db.nodes[a0].next } else { -1 };
    let argc = count_call_args(db, node_id);
    if bare == "byte_swap" {
        guard argc == 1 else { return false; }
        return arg_has_kind(db, a0, TyKind.U16) || arg_has_kind(db, a0, TyKind.U32) || arg_has_kind(db, a0, TyKind.U64);
    }
    guard argc == 2 && a1 >= 0 && db.nodes[a1].kind != AstKind.TrailingBlock else { return false; }
    let t1 = db.nodes[a1].ty_kind;
    if bare == "rotl" || bare == "rotr" {
        guard arg_has_kind(db, a0, TyKind.U32) || arg_has_kind(db, a0, TyKind.U64) else { return false; }
        return is_int_ty(t1) || t1 == TyKind.IntLit;
    }
    let e0 = seq_elem_kind(db, a0);
    if std_pure_model_ns(bare) == "binary" { return e0 == TyKind.U8 && is_int_ty(t1); }
    if bare == "compare" { return e0 == TyKind.U8 && seq_elem_kind(db, a1) == TyKind.U8; }
    guard is_eq_elem_kind(e0) else { return false; }
    if bare == "position" { return arg_has_kind(db, a1, e0); }
    return seq_elem_kind(db, a1) == e0;
}

// A call into std that hiss writes as a Hiss model: the name has one
// (std_pure_model_ns), the arguments fit it, and the call reaches std's.
// binary's readers abort on a position out of bounds.
fn check_std_pure_call(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    guard k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { return false; }
    let bare = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
    let home = std_pure_model_ns(bare);
    guard home != "-" && std_pure_args_fit(db, node_id, bare) else { return false; }
    guard std_call_reaches_std(db, st, plan_idx, node_id, home) else { return false; }
    if home.len > 0 { st.plans[plan_idx].may_abort = true; }
    return true;
}

// The std models' plans (add_std_decls, std_model): their parameters read,
// for the mutable ones a call writes back, and whether they abort; never
// selected, so never declared.
fn prepare_std_models(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        guard st.plans[i].std_model else { continue; }
        st.plans[i].selected = false;
        check_fn_header(db, st.plans[i], st.allow_io);
        st.plans[i].may_abort = std_model_aborts(trim_ascii_ws(text_of(db, db.nodes[st.plans[i].fn_node].span)));
    }
}

// A call of a declaration of std hiss added (add_std_decls): it reaches
// std's (std_call_reaches_std), or it is skipped as a call into std was
// before. Whether the call is checked on as any call: std's own extern fns
// are, declared opaque. A std model's call is done here: its growable
// byte array `out` a variable, which it writes back, not a limited array,
// whose capacity the model does not check; its abort the caller's.
fn check_std_decl_call(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32, callee_idx: i32) -> bool {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let sp = db.nodes[node_id].span;
    let callee = st.plans[callee_idx];
    let ns = effective_fn_ns(db, callee.fn_node, callee.file_id);
    if !std_call_reaches_std(db, st, plan_idx, node_id, ns) || (callee.std_model && callee.skipped) {
        mark_skip_callee(st.plans[plan_idx], "call to unknown or stdlib fn ", name, sp);
        return false;
    }
    guard callee.std_model else { return true; }
    if !check_call_mut_ref_aliasing(db, st, st.plans[plan_idx], node_id, callee_idx) { return false; }
    let out = db.nodes[node_id].first;
    if db.nodes[out].ty_kind != TyKind.ByteBuf || recv_is_bounded_buf(db, st.plans[plan_idx].fn_node, out) {
        mark_skip_callee(st.plans[plan_idx], "call into std writing what is no growable byte array: ", name, sp);
        return false;
    }
    if callee.may_abort { st.plans[plan_idx].may_abort = true; }
    return false;
}

fn is_alias_sensitive_param(td: TypeDesc) -> bool {
    return is_mut_ref_param(td) || td.kind == TyKind.Struct || is_slice_or_buf_ty(td.kind);
}

// Whether a subtree reads or writes `name`: an identifier, or the target of
// an assignment (`c.r = 1`), which the parser keeps as text.
recursive fn subtree_uses_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    let txt = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if k == AstKind.Ident && txt == name { return true; }
    if k == AstKind.AssignStmt && slice_starts_with(txt, name) {
        let rest = txt[name.len..];
        if rest.len == 0 || rest[0] == '.' || rest[0] == '[' || rest[0] == ' ' || rest[0] == ',' { return true; }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_uses_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A match binder (`Circle c =>`) holds a value of the variant type
// (goose_spec.md §8.1), which Lean has no type for: an arm that uses it skips
// the function; the emitter writes one that does not as `Shape.Circle ..`.
fn check_arm_binder(db: const CompilerDb&, plan: FnPlan&, arm: i32) -> bool {
    guard db.nodes[arm].extra_count > 0 else { return true; }
    let pat = db.nodes[arm].extra_start;
    guard pat >= 0 && pat < db.nodes.len && db.nodes[pat].kind == AstKind.PatVariant else { return true; }
    let bsp = db.nodes[pat].aux_span;
    let bname = trim_ascii_ws(text_of(db, bsp));
    guard bname.len > 0 && subtree_uses_name(db, db.nodes[arm].first, bname) else { return true; }
    mark_skip_callee(plan, "variant payload binder ", bname, bsp);
    return false;
}

// Arguments that may share storage (goose_spec.md §2, §9.1): Goose has no
// exclusivity rule, so where a callee writes through one argument, another
// argument viewing the same storage reads what it wrote, while hiss passes
// each argument as a value of its own. A call that hands a callee writing
// one argument (a mutable reference parameter) another that may reach the
// same storage skips the function (check_call_overlaps). What an argument
// reaches is found through the variable it names: a slice or reference
// local, a local holding slices or a struct value holding one, a variable a
// callee stores a slice in, a name bound with others to one call's results,
// a `for` binder. hiss translates each function as if its parameters were
// apart, which the checks of the calls it translates make true.

// A place an argument reaches, as text (append_place_text: `xs`, `p.a`,
// `xs[` for an element), and the argument's position. An empty place may
// be anywhere.
struct ArgPlace {
    place: u8[..128] = [],
    arg:   i32       = 0,
}

// What an argument's places are found through: the locals of the calling
// function that name other storage, those holding slices, its body, the
// plans of the functions it calls, and the call checked.
struct ReachCtx {
    st:      const AnalysisState&,
    locals:  ViewLocal[>..]&,
    holders: SliceHolder[>..]&,
    body:    i32,
    fn_node: i32,
    call:    i32,
}

// How the places found are written: each followed by `suffix` (a field
// path or element of what a local names), or with `whole` as its variable,
// which holds what a slice stored in it views; for argument `arg`. With
// `writing`, the places a callee may write through the argument, which
// reach no slice stored in it that is `const`.
struct ReachOut {
    suffix:  u8[..128] = [],
    whole:   bool      = false,
    arg:     i32       = 0,
    writing: bool      = false,
}

// Appends a place found (an empty one: anywhere), as `how` says; one past
// 128 bytes as its variable, which holds it.
fn push_reached(out: ArgPlace[>..]&, how: const ReachOut&, place: const u8[:]) {
    var p = ArgPlace { arg: how.arg, .. };
    if place.len > 0 {
        let fits = !how.whole && add_i64(place.len, how.suffix.len) <= 128;
        copy_bounded_str(p.place, if fits { place } else { place_root_text(place) });
        if fits {
            for b in how.suffix { p.place.push(b); }
        }
    }
    out.push(p);
}

// Whether a value holds no storage another argument could share: a
// scalar, a bool or a plain enum.
fn node_holds_no_storage(db: const CompilerDb&, node_id: i32) -> bool {
    let tk = db.nodes[node_id].ty_kind;
    return is_scalar_ty_kind(tk) || tk == TyKind.IntLit || tk == TyKind.Enum;
}

// Whether the variable at the root of the place `at` names (or `at` itself,
// for another expression) is a value that may view other storage: a slice,
// or a struct holding one. A copy of a value holding none is its own.
fn root_may_view(db: const CompilerDb&, at: i32) -> bool {
    let r = place_root(db, at);
    let n = if r >= 0 { r } else { at };
    if db.nodes[n].array_kind == ArrayKind.Slice { return true; }
    return db.nodes[n].ty_kind == TyKind.Struct && struct_holds_slice(db, db.nodes[n].ty_sym, 0);
}

// Whether the place an expression names lies past a slice stored in a
// field or an element (`b.data`, `b.data[i]`, `rows[i][j]`): the storage
// is wherever that slice points, which the variable holds.
recursive fn place_through_held_slice(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.FieldExpr || k == AstKind.IndexExpr else { return false; }
    if db.nodes[node_id].array_kind == ArrayKind.Slice { return true; }
    return place_through_held_slice(db, db.nodes[node_id].first);
}

// Whether two places may share storage: one lies in the other
// (places_overlap). An empty place may be anywhere.
fn arg_places_overlap(a: const ArgPlace&, b: const ArgPlace&) -> bool {
    return a.place.len == 0 || b.place.len == 0 || places_overlap(a.place[..], b.place[..]);
}

// The `for` loop over an array around `at` whose binder is `name`, the
// innermost, or -1.
fn enclosing_for_binding(db: const CompilerDb&, at: i32, name: const u8[:]) -> i32 {
    var cur = db.nodes[at].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && db.nodes[cur].kind != AstKind.FnDecl else { return -1; }
        if db.nodes[cur].kind == AstKind.ForStmt && (db.nodes[cur].flags & FOR_FLAG_ELEM) != 0 && db.nodes[cur].extra_count > 0 {
            let b = db.nodes[cur].extra_start;
            if b >= 0 && b < db.nodes.len && trim_ascii_ws(text_of(db, db.nodes[b].span)) == name { return cur; }
        }
        cur = db.nodes[cur].parent;
    }
    return -1;
}

// The places a local naming other storage reaches: what its binding gives,
// and a slice local's assignments (a reference's write through it).
recursive fn reach_of_view_local(db: const CompilerDb&, ctx: const ReachCtx&, v: const ViewLocal&, depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    collect_arg_reach(db, ctx, db.nodes[v.decl].first, depth, seen, how, out);
    guard !v.is_ref else { return; }
    reach_of_assigns(db, ctx, ctx.body, v.name[..], depth, seen, how, out);
}

// The places the values assigned to the whole variable `name` in a subtree
// reach, alone or with other targets (`s, n = f(xs)`).
recursive fn reach_of_assigns(db: const CompilerDb&, ctx: const ReachCtx&, node_id: i32, name: const u8[:], depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let lhs = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    if db.nodes[node_id].kind == AstKind.AssignStmt && db.nodes[node_id].op_tok == TOK_ASSIGN
        && (lhs == name || binds_name_among(lhs, name)) {
        collect_arg_reach(db, ctx, db.nodes[node_id].first, depth, seen, how, out);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        reach_of_assigns(db, ctx, child, name, depth, seen, how, out);
        child = db.nodes[child].next;
    }
}

// Whether values of a struct hold a slice a write through them may reach:
// a field of a slice type that is not `const`, nor in a `const` field
// (goose_spec.md §9.5), or of such a struct.
recursive fn struct_holds_writable_slice(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let is_field = db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_CONST_FIELD) == 0;
        if is_field {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if dest_is_slice(ftd) && !ftd.is_const { return true; }
            if ftd.kind == TyKind.Struct && struct_holds_writable_slice(db, ftd.sym_id, inc_i32(depth)) { return true; }
        }
        f = db.nodes[f].next;
    }
    return false;
}

// Whether a write through the variable `name` of a function may reach a
// slice it holds: its type, as declared or as its `let` takes it, is a
// struct holding a slice that is not `const`, or an array of such structs;
// any other type may.
fn var_holds_writable_slice(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> bool {
    var cur = fn_node;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == name {
            let sp = db.nodes[cur].aux_span;
            let written = trim_ascii_ws(text_of(db, sp)).len > 0;
            let td = if written { parse_type_desc(db, text_of(db, sp), sp.file_id) } else { unknown_ty() };
            let kind = if written { td.kind } else { db.nodes[cur].ty_kind };
            let sym = if written { td.sym_id } else { db.nodes[cur].ty_sym };
            let of_structs = kind == TyKind.Struct || (written && td.kind == TyKind.Slice && td.elem_kind == TyKind.Struct);
            return !of_structs || struct_holds_writable_slice(db, sym, 0);
        }
        cur = advance_preorder(db, fn_node, cur);
    }
    return true;
}

// Whether a write through the variable `name`, declared at `decl` (a
// parameter or a `let`; -1: the first of the name), may reach a slice it
// holds (var_holds_writable_slice).
fn decl_holds_writable_slice(db: const CompilerDb&, fn_node: i32, decl: i32, name: const u8[:]) -> bool {
    guard decl >= 0 && (db.nodes[decl].kind == AstKind.ParamDecl || db.nodes[decl].kind == AstKind.LetDecl) else {
        return var_holds_writable_slice(db, fn_node, name);
    }
    return var_holds_writable_slice(db, decl, name);
}

// The places the slices a local holds reach: what the statement storing
// them stores (collect_slice_holders), a pushed value or a right-hand side.
recursive fn reach_of_holder(db: const CompilerDb&, ctx: const ReachCtx&, h: const SliceHolder&, depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    let stmt = h.stmt;
    let recv = db.nodes[stmt].first;
    let val = if db.nodes[stmt].kind == AstKind.UfcsCallExpr && recv >= 0 { db.nodes[recv].next } else { recv };
    collect_arg_reach(db, ctx, val, depth, seen, how, out);
}

// Whether the names a `let` or an assignment binds together
// (`let s, n = f(xs)`, written as text) include `name`.
fn binds_name_among(lhs: const u8[:], name: const u8[:]) -> bool {
    guard slice_find(lhs, ",") >= 0 else { return false; }
    var rest = lhs;
    for step in inc_i64(lhs.len) {
        let part, tail, more = split_at_str(rest, ",");
        if trim_ascii_ws(part) == name { return true; }
        if !more { break; }
        rest = tail;
    }
    return false;
}

// The places the values bound to `name` together with other names reach,
// by `let` or assignment in a subtree, and whether there was one.
recursive fn reach_of_multi_bound(db: const CompilerDb&, ctx: const ReachCtx&, node_id: i32, name: const u8[:], depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    var found = false;
    if (k == AstKind.LetDecl || k == AstKind.AssignStmt) && binds_name_among(trim_ascii_ws(text_of(db, db.nodes[node_id].span)), name) {
        found = true;
        collect_arg_reach(db, ctx, db.nodes[node_id].first, depth, seen, how, out);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if reach_of_multi_bound(db, ctx, child, name, depth, seen, how, out) { found = true; }
        child = db.nodes[child].next;
    }
    return found;
}

// Whether a value of the type `td` (written `ty_text`) holds a slice: a
// struct holding one, an array of slices or of such structs.
fn type_holds_slices(db: const CompilerDb&, td: TypeDesc, ty_text: const u8[:]) -> bool {
    if td.array_kind != ArrayKind.Slice && slice_find(ty_text, "[:]") >= 0 { return true; }
    let of_structs = td.kind == TyKind.Struct || (td.kind == TyKind.Slice && td.elem_kind == TyKind.Struct);
    return of_structs && struct_holds_slice(db, td.sym_id, 0);
}

// Whether the variable `name`, declared at `decl` (a parameter or a `let`;
// -1: the first of the name in the function `fn_node`), holds slices
// (type_holds_slices), as declared or as its `let` takes it.
fn decl_holds_slices(db: const CompilerDb&, fn_node: i32, decl: i32, name: const u8[:]) -> bool {
    var d = decl;
    if d < 0 || (db.nodes[d].kind != AstKind.ParamDecl && db.nodes[d].kind != AstKind.LetDecl) {
        d = -1;
        var cur = fn_node;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len && d < 0 else { break; }
            let k = db.nodes[cur].kind;
            if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == name { d = cur; }
            cur = advance_preorder(db, fn_node, cur);
        }
    }
    guard d >= 0 else { return false; }
    let sp = db.nodes[d].aux_span;
    let t = trim_ascii_ws(text_of(db, sp));
    guard t.len == 0 else { return type_holds_slices(db, parse_type_desc(db, t, sp.file_id), t); }
    return db.nodes[d].ty_kind == TyKind.Struct && struct_holds_slice(db, db.nodes[d].ty_sym, 0);
}

// Whether a parameter's type holds a slice a callee may store in it: a
// mutable reference whose referent holds slices (type_holds_slices).
fn param_may_take_slice(db: const CompilerDb&, p: i32) -> bool {
    let sp = db.nodes[p].aux_span;
    let t = text_of(db, sp);
    let td = parse_type_desc(db, t, sp.file_id);
    return is_mut_ref_param(td) && !dest_is_slice(td) && type_holds_slices(db, td, t);
}

// The places of the other arguments of the calls in a subtree that give the
// variable `name` (a place in it) to a parameter a callee may store a slice
// in (param_may_take_slice): the slices it may store there view them. The
// call checked is not one: what its callee stores, its own translation
// follows.
recursive fn reach_of_callee_stores(db: const CompilerDb&, ctx: const ReachCtx&, node_id: i32, name: const u8[:], depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    let is_call = (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && node_id != ctx.call;
    let pidx = if is_call { find_plan_by_node(db, ctx.st, node_id) } else { -1 };
    if pidx >= 0 && pidx < ctx.st.plans.len && call_stores_into(db, ctx.st, pidx, node_id, name) {
        var a = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard a >= 0 && a < db.nodes.len else { break; }
            let r = mut_arg_root(db, a);
            let own = r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name;
            if !own { collect_arg_reach(db, ctx, a, depth, seen, how, out); }
            a = db.nodes[a].next;
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        reach_of_callee_stores(db, ctx, child, name, depth, seen, how, out);
        child = db.nodes[child].next;
    }
}

// Whether a call gives a place rooted at the variable `name` to a parameter
// that a slice may be stored in (param_may_take_slice), and its callee (the
// plan `pidx`) may store one there (callee_stores_slice).
fn call_stores_into(db: const CompilerDb&, st: const AnalysisState&, pidx: i32, call: i32, name: const u8[:]) -> bool {
    var p = db.nodes[st.plans[pidx].fn_node].first;
    var a = db.nodes[call].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let r = mut_arg_root(db, a);
        if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name && param_may_take_slice(db, p) {
            var seen: i32[..8] = [];
            if callee_stores_slice(db, st, pidx, trim_ascii_ws(text_of(db, db.nodes[p].span)), seen) { return true; }
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return false;
}

// Whether the function of the plan `pidx` may store in its parameter
// `pname` a slice of other storage than the parameter's own: a statement
// storing one there (slice_store_of, a view of `pname` itself aside), or a
// call giving `pname` on to a parameter its callee may store one in. A
// function hiss does not see may, and so does one more than 8 calls down;
// one being looked into (`seen`) adds nothing of its own.
recursive fn callee_stores_slice(db: const CompilerDb&, st: const AnalysisState&, pidx: i32, pname: const u8[:], seen: i32[..8]&) -> bool {
    guard pidx >= 0 && pidx < st.plans.len && st.plans[pidx].body_node >= 0 else { return true; }
    for q in seen {
        if q == pidx { return false; }
    }
    guard seen.len < seen.cap else { return true; }
    seen.push(pidx);
    let fn_node = st.plans[pidx].fn_node;
    let body = st.plans[pidx].body_node;
    var found = false;
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && !found else { break; }
        if stmt_stores_slice_into(db, fn_node, cur, pname) { found = true; }
        let k = db.nodes[cur].kind;
        let callee = if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { find_plan_by_node(db, st, cur) } else { -1 };
        if !found && callee >= 0 && callee < st.plans.len {
            var p = db.nodes[st.plans[callee].fn_node].first;
            var a = db.nodes[cur].first;
            for s2 in db.nodes.len {
                guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl && !found else { break; }
                let r = mut_arg_root(db, a);
                let passes = r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == pname && param_may_take_slice(db, p);
                if passes && callee_stores_slice(db, st, callee, trim_ascii_ws(text_of(db, db.nodes[p].span)), seen) { found = true; }
                p = db.nodes[p].next;
                a = db.nodes[a].next;
            }
        }
        cur = advance_preorder(db, body, cur);
    }
    let _ = seen.pop();
    return found;
}

// Whether a statement of the function `fn_node` stores in the variable
// `pname` a slice of other storage than its own: one whose place
// slice_store_of names, as the holders of a function are found.
fn stmt_stores_slice_into(db: const CompilerDb&, fn_node: i32, stmt: i32, pname: const u8[:]) -> bool {
    var bases: u8[..128][>..] = [];
    let none: ViewLocal[>..] = [];
    guard slice_store_of(db, fn_node, none[..], stmt, bases) == pname else { return false; }
    for b in bases {
        if place_root_text(b[..]) != pname { return true; }
    }
    return false;
}

// The `let` or `var` of a function body binding `name` to a struct value
// that holds a slice, or -1.
fn slice_value_local(db: const CompilerDb&, body: i32, name: const u8[:]) -> i32 {
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let is_let = db.nodes[cur].kind == AstKind.LetDecl && db.nodes[cur].first >= 0;
        if is_let && db.nodes[cur].ty_kind == TyKind.Struct && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == name
            && struct_holds_slice(db, db.nodes[cur].ty_sym, 0) {
            return cur;
        }
        cur = advance_preorder(db, body, cur);
    }
    return -1;
}

// The declaration of `name` in scope at the node `at`: the nearest `let`
// or `var` before it in an enclosing block, a loop or a match arm binding
// it, or a parameter of the function; -1 for none (a global, or a node of
// no function).
fn decl_in_scope(db: const CompilerDb&, at: i32, name: const u8[:]) -> i32 {
    var cur = at;
    for step in db.nodes.len {
        let parent = db.nodes[cur].parent;
        guard parent >= 0 && parent < db.nodes.len else { return -1; }
        let pk = db.nodes[parent].kind;
        if pk == AstKind.FnDecl {
            var p = db.nodes[parent].first;
            for s2 in db.nodes.len {
                guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
                if trim_ascii_ws(text_of(db, db.nodes[p].span)) == name { return p; }
                p = db.nodes[p].next;
            }
            return -1;
        }
        if (pk == AstKind.ForStmt || pk == AstKind.MatchArm) && node_declares_name(db, parent, name) { return parent; }
        var sib = db.nodes[cur].prev;
        for s3 in db.nodes.len {
            guard sib >= 0 && sib < db.nodes.len else { break; }
            if db.nodes[sib].kind == AstKind.LetDecl && node_declares_name(db, sib, name) { return sib; }
            sib = db.nodes[sib].prev;
        }
        cur = parent;
    }
    return -1;
}

// What `seen` holds for a variable being looked into: `#` and its
// declaration's node, or its name where there is none in scope.
fn seen_key(decl: i32, name: const u8[:]) -> u8[..64] {
    var k: u8[..64] = [];
    guard decl >= 0 else {
        copy_bounded_str(k, name);
        return k;
    }
    var digits: u8[..16] = [];
    var n = decl;
    for step in 16 {
        digits.push((48 + n % 10) as! u8);
        n = n / 10;
        if n == 0 { break; }
    }
    k.push('#');
    for i in digits.len { k.push(digits[dec_i64(sub_i64(digits.len, i))]); }
    return k;
}

// Whether a `let` binds a struct value that holds a slice.
fn is_slice_value_let(db: const CompilerDb&, decl: i32) -> bool {
    guard decl >= 0 && db.nodes[decl].kind == AstKind.LetDecl && db.nodes[decl].first >= 0 else { return false; }
    return db.nodes[decl].ty_kind == TyKind.Struct && struct_holds_slice(db, db.nodes[decl].ty_sym, 0);
}

// The places a place reaches, given as text (`text`, named at the node
// `at`): through the variable it names, declared where `at` sees it, where
// that is a local naming other storage, a local holding slices or a struct
// value holding one, a name bound with others to one call's results, or a
// `for` binder; else the place itself. `seen` holds the variables being
// looked into: one met again adds nothing.
recursive fn reach_of_text(db: const CompilerDb&, ctx: const ReachCtx&, at: i32, text: const u8[:], depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    let root = place_root_text(text);
    let rest = text[root.len..];
    guard depth < 16 && root.len <= 64 else {
        push_reached(out, how, "");
        return;
    }
    let decl = decl_in_scope(db, at, root);
    let key = seen_key(decl, root);
    guard !str_in_list(seen, key[..]) else { return; }
    // What the variable names, followed by the rest of this place.
    var sub = ReachOut { whole: how.whole, arg: how.arg, writing: how.writing, .. };
    if !how.whole && add_i64(rest.len, how.suffix.len) <= 128 {
        for b in rest { sub.suffix.push(b); }
        for b in how.suffix { sub.suffix.push(b); }
    } else {
        sub.whole = true;
    }
    seen.push(key);
    var found = false;
    for v in ctx.locals {
        guard v.name[..] == root && (decl < 0 || v.decl == decl) else { continue; }
        found = true;
        reach_of_view_local(db, ctx, v, inc_i32(depth), seen, sub, out);
    }
    var held = sub;
    held.whole = true;
    let through = !how.writing || decl_holds_writable_slice(db, ctx.fn_node, decl, root);
    let is_view = found;
    for h in ctx.holders {
        let other_let = decl >= 0 && db.nodes[h.stmt].kind == AstKind.LetDecl && h.stmt != decl;
        guard h.name[..] == root && !other_let else { continue; }
        if !found { push_reached(out, how, text); }
        found = true;
        if through { reach_of_holder(db, ctx, h, inc_i32(depth), seen, held, out); }
    }
    // A variable holding slices given to a callee that may store in it a
    // slice of another argument: what those arguments reach.
    if through && decl_holds_slices(db, ctx.fn_node, decl, root) {
        reach_of_callee_stores(db, ctx, ctx.body, root, inc_i32(depth), seen, held, out);
    }
    // A struct value holding a slice, a copy of another one too: what its
    // binding and its assignments hold.
    let vd = if is_view { -1 } else if decl >= 0 { if is_slice_value_let(db, decl) { decl } else { -1 } } else { slice_value_local(db, ctx.body, root) };
    if vd >= 0 {
        if !found { push_reached(out, how, text); }
        found = true;
        if through {
            collect_arg_reach(db, ctx, db.nodes[vd].first, inc_i32(depth), seen, held, out);
            reach_of_assigns(db, ctx, ctx.body, root, inc_i32(depth), seen, held, out);
        }
    }
    // A name a `let` binds with others to the results of one call: what any
    // of them may view, and what assignments give it.
    let multi = decl >= 0 && db.nodes[decl].kind == AstKind.LetDecl && binds_name_among(trim_ascii_ws(text_of(db, db.nodes[decl].span)), root);
    if !found && root_may_view(db, at) && (multi || decl < 0) {
        found = true;
        if multi {
            collect_arg_reach(db, ctx, db.nodes[decl].first, inc_i32(depth), seen, sub, out);
            reach_of_assigns(db, ctx, ctx.body, root, inc_i32(depth), seen, sub, out);
        } else {
            found = reach_of_multi_bound(db, ctx, ctx.body, root, inc_i32(depth), seen, sub, out);
        }
    }
    let loop_n = if found { -1 } else if decl >= 0 { if db.nodes[decl].kind == AstKind.ForStmt { decl } else { -1 } } else { enclosing_for_binding(db, at, root) };
    if loop_n >= 0 && (db.nodes[loop_n].flags & FOR_FLAG_ELEM) != 0 {
        found = true;
        // A `for &x` binder is an element; a binder by value is a copy of
        // one, reaching what a slice it is, or holds, views.
        var elem = ReachOut { arg: how.arg, writing: how.writing, .. };
        elem.suffix.push('[');
        let by_ref = (db.nodes[loop_n].flags & FOR_FLAG_REF) != 0;
        if by_ref || root_may_view(db, at) {
            collect_arg_reach(db, ctx, db.nodes[loop_n].first, inc_i32(depth), seen, if by_ref { elem } else { held }, out);
        }
    }
    let _ = seen.pop();
    if !found { push_reached(out, how, text); }
}

// The places an argument may reach: a variable, field path or element
// (through the locals naming others, reach_of_text), `&x`, a slice
// expression's array, the values a literal holds, the branches of a
// construct choosing between values, a call's arguments (its result may
// view any of them); none for a value holding no storage.
recursive fn collect_arg_reach(db: const CompilerDb&, ctx: const ReachCtx&, node_id: i32, depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident || k == AstKind.FieldExpr || k == AstKind.IndexExpr {
        guard !node_holds_no_storage(db, node_id) else { return; }
        var tb: u8[..128] = [];
        var ok = false;
        {
            var t: u8[>..] = [];
            ok = append_place_text(db, node_id, t);
            let p = if place_through_held_slice(db, node_id) || t.len > 128 { place_root_text(t[..]) } else { t[..] };
            copy_bounded_str(tb, p);
        }
        if ok && tb.len > 0 {
            reach_of_text(db, ctx, node_id, tb[..], depth, seen, how, out);
        } else {
            push_reached(out, how, "");
        }
        return;
    }
    if k == AstKind.UnaryExpr && db.nodes[node_id].op_tok == TOK_AMP {
        collect_arg_reach(db, ctx, db.nodes[node_id].first, depth, seen, how, out);
        return;
    }
    if k == AstKind.SliceExpr {
        collect_arg_reach(db, ctx, db.nodes[node_id].first, depth, seen, how, out);
        return;
    }
    let is_call = k == AstKind.CallExpr || k == AstKind.UfcsCallExpr;
    guard is_call || !node_holds_no_storage(db, node_id) else { return; }
    if k == AstKind.CallExpr && strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) == "copy" { return; }
    if is_call && callee_slice_result(db, ctx.st, node_id) {
        reach_of_slice_result(db, ctx, node_id, depth, seen, how, out);
        return;
    }
    let composite = is_call || k == AstKind.StructLit || k == AstKind.ArrayLit || k == AstKind.IfExpr
        || k == AstKind.MatchStmt || k == AstKind.MatchArm || k == AstKind.BlockExpr || k == AstKind.Block
        || k == AstKind.FieldDecl;
    guard composite else { return; }
    // An `if`'s condition and a `match`'s scrutinee choose; the rest give.
    var child = db.nodes[node_id].first;
    if k == AstKind.IfExpr || k == AstKind.MatchStmt { child = if child >= 0 { db.nodes[child].next } else { -1 }; }
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_arg_reach(db, ctx, child, depth, seen, how, out);
        child = db.nodes[child].next;
    }
}

// The places an argument reaches (collect_arg_reach); a scalar or an enum
// is passed by reference here, naming its variable.
fn collect_top_reach(db: const CompilerDb&, ctx: const ReachCtx&, arg: i32, how: const ReachOut&, out: ArgPlace[>..]&) {
    var seen: u8[..64][>..] = [];
    let k = db.nodes[arg].kind;
    let is_place = k == AstKind.Ident || k == AstKind.FieldExpr || k == AstKind.IndexExpr;
    guard is_place && node_holds_no_storage(db, arg) else {
        collect_arg_reach(db, ctx, arg, 0, seen, how, out);
        return;
    }
    var t: u8[>..] = [];
    guard append_place_text(db, arg, t) && t.len <= 128 else {
        push_reached(out, how, if t.len > 0 { place_root_text(t[..]) } else { "" });
        return;
    }
    reach_of_text(db, ctx, arg, t[..], 0, seen, how, out);
}

// Whether a call is to a function hiss translates whose first result is a
// slice and whose other results hold none: the one result
// slice_ret_avoids_mut_bufs checks.
fn callee_slice_result(db: const CompilerDb&, st: const AnalysisState&, call: i32) -> bool {
    let pidx = find_plan_by_node(db, st, call);
    guard pidx >= 0 && pidx < st.plans.len && st.plans[pidx].ret_count >= 1 else { return false; }
    let sp = db.nodes[st.plans[pidx].fn_node].aux_span;
    var rest = trim_ascii_ws(text_of(db, sp));
    var first = true;
    for step in inc_i64(rest.len) {
        let part, tail, has_comma = split_top_type_comma(rest);
        let td = parse_type_desc(db, part, sp.file_id);
        let holds = dest_is_slice(td) || td.is_ref || (td.kind == TyKind.Struct && struct_holds_slice(db, td.sym_id, 0));
        if first && !dest_is_slice(td) { return false; }
        if !first && holds { return false; }
        first = false;
        if !has_comma { break; }
        rest = tail;
    }
    return true;
}

// The places the slice a call returns (callee_slice_result) may view: its
// arguments', but for those given a growable buffer parameter, which a
// slice result of a function hiss translates does not view
// (slice_ret_avoids_mut_bufs).
recursive fn reach_of_slice_result(db: const CompilerDb&, ctx: const ReachCtx&, call: i32, depth: i32, seen: u8[..64][>..]&, how: const ReachOut&, out: ArgPlace[>..]&) {
    let pidx = find_plan_by_node(db, ctx.st, call);
    var p = db.nodes[ctx.st.plans[pidx].fn_node].first;
    var a = db.nodes[call].first;
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        let is_param = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl;
        let td = if is_param { parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id) } else { unknown_ty() };
        let mut_buf = td.kind == TyKind.ByteBuf && td.is_ref && !td.is_const;
        if !mut_buf { collect_arg_reach(db, ctx, a, depth, seen, how, out); }
        p = if is_param { db.nodes[p].next } else { -1 };
        a = db.nodes[a].next;
    }
}

// Whether the places argument `i` has in `a` meet those argument `j` has
// in `b`.
fn reaches_meet(a: const ArgPlace[:], i: i32, b: const ArgPlace[:], j: i32) -> bool {
    for x in a {
        guard x.arg == i else { continue; }
        for y in b {
            if y.arg == j && arg_places_overlap(x, y) { return true; }
        }
    }
    return false;
}

// Appends an argument's source text, cut at 48 bytes.
fn push_arg_text(db: const CompilerDb&, arg: i32, out: u8[>..]&) {
    let t = trim_ascii_ws(text_of(db, db.nodes[arg].span));
    if t.len <= 48 {
        out.append(t);
        return;
    }
    out.append(t[..45]);
    out.append("...");
}

// Whether a parameter's type holds a reference or a slice, storage that
// `distinct` tells apart (goose_spec.md §7.1): a reference, a slice, a
// struct holding one, an array of slices.
fn param_holds_storage(db: const CompilerDb&, td: TypeDesc, ty_text: const u8[:]) -> bool {
    if td.is_ref || td.array_kind == ArrayKind.Slice { return true; }
    if slice_find(ty_text, "&") >= 0 || slice_find(ty_text, "[:]") >= 0 { return true; }
    return td.kind == TyKind.Struct && struct_holds_slice(db, td.sym_id, 0);
}

// A parameter's part in the checks of a call: its argument, whether the
// callee writes through it (a mutable reference parameter), whether its
// value may share storage with another argument (is_alias_sensitive_param),
// whether its type holds a reference or slice, and whether it is
// `distinct`.
struct CallParam {
    arg:      i32  = -1,
    writes:   bool = false,
    shares:   bool = false,
    holds:    bool = false,
    distinct: bool = false,
}

// The parameters of the callee `fn_n` paired with the arguments of `call`.
fn call_params(db: const CompilerDb&, call: i32, fn_n: i32, out: CallParam[>..]&) {
    var p = db.nodes[fn_n].first;
    var a = db.nodes[call].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let ty_text = text_of(db, db.nodes[p].aux_span);
        let td = parse_type_desc(db, ty_text, db.nodes[p].aux_span.file_id);
        out.push(CallParam {
            arg:      a,
            writes:   is_mut_ref_param(td),
            shares:   is_alias_sensitive_param(td),
            holds:    param_holds_storage(db, td, ty_text),
            distinct: (db.nodes[p].extra_flags & PARAM_FLAG_DISTINCT) != 0,
        });
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
}

// Whether two arguments' places (their positions in `reach`) lie in one
// variable, or may lie anywhere: how goose tells a `distinct` argument
// from another (goose_spec.md §7.1), whatever the fields or ranges.
fn roots_meet(reach: const ArgPlace[:], i: i32, j: i32) -> bool {
    for x in reach {
        guard x.arg == i else { continue; }
        for y in reach {
            guard y.arg == j else { continue; }
            if x.place.len == 0 || y.place.len == 0 { return true; }
            if place_root_text(x.place[..]) == place_root_text(y.place[..]) { return true; }
        }
    }
    return false;
}

// Whether `name` is a parameter of the function `fn_node` not marked
// `distinct`.
fn is_unmarked_param(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> bool {
    var p = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[p].span)) == name {
            return (db.nodes[p].extra_flags & PARAM_FLAG_DISTINCT) == 0;
        }
        p = db.nodes[p].next;
    }
    return false;
}

// Whether two arguments reach two parameters of the calling function, of
// which neither is `distinct`: they may be one storage at some call of it.
fn reach_unmarked_params(db: const CompilerDb&, fn_node: i32, reach: const ArgPlace[:], i: i32, j: i32) -> bool {
    for x in reach {
        guard x.arg == i && x.place.len > 0 && is_unmarked_param(db, fn_node, place_root_text(x.place[..])) else { continue; }
        for y in reach {
            guard y.arg == j && y.place.len > 0 else { continue; }
            let ry = place_root_text(y.place[..]);
            if ry != place_root_text(x.place[..]) && is_unmarked_param(db, fn_node, ry) { return true; }
        }
    }
    return false;
}

// Skips the function for a call naming two arguments, false.
fn skip_for_args(db: const CompilerDb&, plan: FnPlan&, why: const u8[:], a: i32, b: i32) -> bool {
    var names: u8[>..] = [];
    push_arg_text(db, a, names);
    names.append(" and ");
    push_arg_text(db, b, names);
    mark_skip_callee(plan, why, names[..], db.nodes[b].span);
    return false;
}

// What goose checks of a `distinct` parameter at every call (goose_spec.md
// §7.1, goose v2026.7): no other argument whose type holds a reference or
// slice reaches the storage its argument reaches, which goose judges by
// variable, so two fields or two ranges of one variable are refused too;
// and two parameters of the calling function, one of them marked
// `distinct` there, which moves the promise to the caller's calls. A call
// goose refuses skips the function.
fn check_distinct_args(db: const CompilerDb&, plan: FnPlan&, params: const CallParam[:], reach: const ArgPlace[:]) -> bool {
    for i in params.len {
        guard params[i].distinct && params[i].holds else { continue; }
        for j in params.len {
            guard j != i && params[j].holds && !(params[j].distinct && j < i) else { continue; }
            if roots_meet(reach, i as i32, j as i32) {
                return skip_for_args(db, plan, "distinct parameter given storage another argument reaches: ", params[i].arg, params[j].arg);
            }
            if reach_unmarked_params(db, plan.fn_node, reach, i as i32, j as i32) {
                return skip_for_args(db, plan, "distinct parameter given two parameters of the caller, neither distinct: ", params[i].arg, params[j].arg);
            }
        }
    }
    return true;
}

// A call handing a callee that writes an argument (a mutable reference
// parameter) another argument, for a parameter whose value may share its
// storage (is_alias_sensitive_param), that may reach the same storage: skips
// the function, naming the two, and false then. A pair with a `distinct`
// parameter is goose's to check (check_distinct_args): what that leaves is
// apart, or a value the callee is given a copy of.
fn check_call_overlaps(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32, fn_n: i32) -> bool {
    var params: CallParam[>..] = [];
    call_params(db, node_id, fn_n, params);
    var sharing: i32 = 0;
    var distinct = false;
    for cp in params {
        if cp.shares { sharing = inc_i32(sharing); }
        if cp.distinct && cp.holds { distinct = true; }
    }
    guard sharing > 1 || distinct else { return true; }
    var locals:  ViewLocal[>..]   = [];
    var holders: SliceHolder[>..] = [];
    collect_view_locals(db, plan.body_node, locals);
    collect_slice_holders(db, plan.fn_node, locals[..], plan.body_node, holders);
    let ctx = ReachCtx { st: st, locals: locals, holders: holders, body: plan.body_node, fn_node: plan.fn_node, call: node_id };
    // What each argument may reach, and what the callee may write through
    // each argument it writes, which is no `const` slice a holder holds.
    var reads:  ArgPlace[>..] = [];
    var writes: ArgPlace[>..] = [];
    for cp, i in params {
        guard cp.shares || cp.holds else { continue; }
        let rd = ReachOut { arg: i as i32, .. };
        collect_top_reach(db, ctx, cp.arg, rd, reads);
        if cp.writes && !cp.distinct {
            let wr = ReachOut { arg: i as i32, writing: true, .. };
            collect_top_reach(db, ctx, cp.arg, wr, writes);
        }
    }
    guard !distinct || check_distinct_args(db, plan, params[..], reads[..]) else { return false; }
    for i in params.len {
        guard params[i].writes && !params[i].distinct else { continue; }
        for j in params.len {
            guard j != i && params[j].shares && !params[j].distinct else { continue; }
            if reaches_meet(writes[..], i as i32, reads[..], j as i32) {
                return skip_for_args(db, plan, "arguments that may overlap, one written by the callee: ", params[i].arg, params[j].arg);
            }
        }
    }
    return true;
}

// Whether a function has a `distinct` parameter (goose_spec.md §7.1).
fn fn_has_distinct_param(db: const CompilerDb&, fn_node: i32) -> bool {
    var p = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if (db.nodes[p].extra_flags & PARAM_FLAG_DISTINCT) != 0 { return true; }
        p = db.nodes[p].next;
    }
    return false;
}

// A field, an element or a sub-slice of a variable given to a mutable
// parameter (`f(s.x)`, `f(a[i])`, `f(buf[lo..hi])`): written back into the
// place after the call (emit/lean.goose, emit_place_arg). Why hiss does
// not write one, or "": a place rooted at no variable (a call's result),
// one no write may reach (PLACE_FLAG_IMMUT), a struct hiss leaves out on
// the way, a sub-slice given to a parameter that is no slice; and any place
// given to an extern with effects, which C may write past (only a whole
// variable reaches one, as for a reference parameter or `for &x` binder).
fn place_arg_problem(db: const CompilerDb&, st: const AnalysisState&, callee_idx: i32, arg: i32, ptd: TypeDesc) -> const u8[:] {
    let k = db.nodes[arg].kind;
    guard k == AstKind.FieldExpr || k == AstKind.IndexExpr || k == AstKind.SliceExpr else { return "non-identifier mutable ref argument"; }
    let fn_n = st.plans[callee_idx].fn_node;
    if is_extern_fn(db, fn_n) && !is_pure_extern_fn(db, fn_n) { return "element, field or slice passed to extern fn "; }
    let place = if k == AstKind.SliceExpr { db.nodes[arg].first } else { arg };
    guard place_root(db, place) >= 0 else { return "non-identifier mutable ref argument"; }
    if k == AstKind.SliceExpr && (!dest_is_slice(ptd) || (db.nodes[arg].flags & SLICE_FLAG_COLON) != 0) {
        return "non-identifier mutable ref argument";
    }
    guard (db.nodes[arg].extra_flags & PLACE_FLAG_IMMUT) == 0 else { return "immutable mutable ref argument"; }
    guard place_structs_supported(db, place) else { return "non-identifier mutable ref argument"; }
    guard !place_arg_lowers(db, st, arg) else { return "mutable ref argument with an index that needs statements"; }
    return "";
}

// Whether an index or a bound of a place argument may need statements
// before the call (expr_lowers), which hiss writes inline
// (emit/lean_ctrl.goose, emit_place_arg).
recursive fn place_arg_lowers(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.FieldExpr || k == AstKind.IndexExpr || k == AstKind.SliceExpr else { return false; }
    let base = db.nodes[node_id].first;
    var c = if base >= 0 && k != AstKind.FieldExpr { db.nodes[base].next } else { -1 };
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        if expr_lowers(db, st, c) { return true; }
        c = db.nodes[c].next;
    }
    return place_arg_lowers(db, st, base);
}

// Whether an expression may need statements of its own where it is
// evaluated (emit/lean.goose, needs_sc_lower, conservatively): a call that
// writes a variable, `pop`, `&&` or `||`, an `if` or `match` expression, a
// block, a slice.
recursive fn expr_lowers(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    let op = db.nodes[node_id].op_tok;
    if k == AstKind.BinaryExpr && (op == TOK_ANDAND || op == TOK_OROR) { return true; }
    if k == AstKind.IfExpr || k == AstKind.MatchStmt || k == AstKind.BlockExpr || k == AstKind.Block || k == AstKind.SliceExpr { return true; }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        if mut_ref_call_params(db, st, node_id) >= 0 || trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == "pop" { return true; }
        let gc = global_callee(db, st, node_id);
        if gc >= 0 && plan_global_out_count(st, gc) > 0 { return true; }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if expr_lowers(db, st, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn check_call_mut_ref_aliasing(
    db:         const CompilerDb&,
    st:         const AnalysisState&,
    plan:       FnPlan&,
    node_id:    i32,
    callee_idx: i32,
) -> bool {
    let fn_n = st.plans[callee_idx].fn_node;
    var pnode = db.nodes[fn_n].first;
    var anode = db.nodes[node_id].first;
    for i in db.nodes.len {
        guard pnode >= 0 && anode >= 0 && db.nodes[pnode].kind == AstKind.ParamDecl else { break; }
        let ptd = parse_type_desc(db, text_of(db, db.nodes[pnode].aux_span), db.nodes[pnode].aux_span.file_id);
        if is_mut_ref_param(ptd) {
            if db.nodes[anode].kind != AstKind.Ident {
                let why = place_arg_problem(db, st, callee_idx, anode, ptd);
                if why.len > 0 {
                    mark_skip_callee(plan, why, if slice_ends_with(why, " ") { trim_ascii_ws(text_of(db, db.nodes[node_id].span)) } else { "" }, db.nodes[anode].span);
                    return false;
                }
            } else if (db.nodes[anode].flags & IDENT_FLAG_IMMUT) != 0 {
                mark_skip(plan, "immutable mutable ref argument", db.nodes[anode].span);
                return false;
            }
        }
        pnode = db.nodes[pnode].next;
        anode = db.nodes[anode].next;
    }
    return check_call_overlaps(db, st, plan, node_id, fn_n);
}

fn recv_is_bounded_buf(db: const CompilerDb&, plan_fn: i32, recv: i32) -> bool {
    guard recv >= 0 && recv < db.nodes.len else { return false; }
    // A field or element: the type the type checker recorded on it.
    guard db.nodes[recv].kind == AstKind.Ident else { return is_bounded_arr_kind(db.nodes[recv].array_kind); }
    let rname = trim_ascii_ws(text_of(db, db.nodes[recv].span));
    var cur = plan_fn;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == rname {
            let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
            return is_bounded_arr_kind(td.array_kind);
        }
        cur = advance_preorder(db, plan_fn, cur);
    }
    return false;
}

// The capacity of a bounded buffer the receiver names, `T[..N]`: N; -1
// for `T[..]`, whose capacity the type does not give, and for a receiver
// that is not a bounded buffer (recv_is_bounded_buf tells which).
fn bounded_buf_cap(db: const CompilerDb&, plan_fn: i32, recv: i32) -> i32 {
    guard recv >= 0 && recv < db.nodes.len else { return -1; }
    guard db.nodes[recv].kind == AstKind.Ident else {
        return if db.nodes[recv].array_kind == ArrayKind.StaticCap { db.nodes[recv].arr_len } else { -1 };
    }
    let rname = trim_ascii_ws(text_of(db, db.nodes[recv].span));
    var cur = plan_fn;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == rname {
            let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
            return if td.array_kind == ArrayKind.StaticCap { td.static_len } else { -1 };
        }
        cur = advance_preorder(db, plan_fn, cur);
    }
    return -1;
}

fn recv_is_const_buf(db: const CompilerDb&, plan_fn: i32, recv: i32) -> bool {
    guard recv >= 0 && recv < db.nodes.len && db.nodes[recv].kind == AstKind.Ident else { return false; }
    let rname = trim_ascii_ws(text_of(db, db.nodes[recv].span));
    var cur = plan_fn;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == rname {
            let td = parse_type_desc(db, text_of(db, db.nodes[cur].aux_span), db.nodes[cur].aux_span.file_id);
            return td.is_const;
        }
        cur = advance_preorder(db, plan_fn, cur);
    }
    return false;
}

fn check_buf_ufcs_node(db: const CompilerDb&, plan: FnPlan&, node_id: i32, name: const u8[:]) -> bool {
    let recv = db.nodes[node_id].first;
    let is_buf_recv = recv >= 0
        && (db.nodes[recv].ty_kind == TyKind.ByteBuf || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0);
    let is_move = name == "move_from" && recv >= 0 && is_slice_or_buf_ty(db.nodes[recv].ty_kind);
    guard is_buf_recv || is_move else { return false; }
    let sp = db.nodes[node_id].span;
    // Into a slice (`a[..].move_from(b)`, a `u8[:]` parameter) the copy
    // would have to reach the array the slice views, which hiss does not
    // model; the emitter writes `move_from` into a buffer variable only.
    if is_move && !is_buf_recv {
        mark_skip(plan, "move_from into a slice", sp);
        return true;
    }
    if recv_is_const_buf(db, plan.fn_node, recv) {
        mark_skip(plan, "mutating method on const buffer", sp);
        return true;
    }
    let arg0 = db.nodes[recv].next;
    let arg1 = if arg0 >= 0 { db.nodes[arg0].next } else { -1 };
    let argc = sub_i32(count_call_args(db, node_id), 1);
    if (name == "push" || name == "append" || name == "pop_n" || name == "move_from") && argc != 1 {
        mark_skip(plan, "invalid buffer method arity", sp);
        return true;
    }
    if (name == "pop" || name == "clear") && argc != 0 {
        mark_skip(plan, "invalid buffer method arity", sp);
        return true;
    }
    if name == "resize" && (argc != 1 && argc != 2) {
        mark_skip(plan, "invalid buffer method arity", sp);
        return true;
    }
    if name == "append" && arg0 >= 0 && db.nodes[recv].kind == AstKind.Ident && db.nodes[arg0].kind == AstKind.Ident {
        if trim_ascii_ws(text_of(db, db.nodes[recv].span)) == trim_ascii_ws(text_of(db, db.nodes[arg0].span)) {
            mark_skip(plan, "self-aliasing append", sp);
            return true;
        }
    }
    if name == "pop" || name == "pop_n" || name == "resize" || name == "move_from" {
        plan.may_abort = true;
    }
    if (name == "push" || name == "append" || (name == "resize" && arg1 >= 0)) && recv_is_bounded_buf(db, plan.fn_node, recv) {
        // Growth past the capacity aborts: checked against it, which a
        // `T[..]` receiver does not give.
        if bounded_buf_cap(db, plan.fn_node, recv) < 0 {
            mark_skip(plan, "growing a bounded buffer of unknown capacity", sp);
            return true;
        }
        plan.may_abort = true;
    }
    if arg1 >= 0 && name == "resize" {
        plan.may_abort = true;
    }
    return true;
}

// How many results a function declares: `-> A, B` is 2.
fn decl_result_count(db: const CompilerDb&, fn_node: i32) -> i32 {
    if db.nodes[fn_node].ret_count > 0 { return db.nodes[fn_node].ret_count; }
    let raw = trim_ascii_ws(text_of(db, db.nodes[fn_node].aux_span));
    if raw.len == 0 || raw == "void" { return 0; }
    var rest = raw;
    var n: i32 = 0;
    for step in inc_i64(raw.len) {
        let _, tail, has_comma = split_top_type_comma(rest);
        n = inc_i32(n);
        if !has_comma { break; }
        rest = tail;
    }
    return n;
}

// Whether an expression's value is used, followed up through what passes
// it on: a block it ends, an `if` or `match` branch, a `{ }` block. A
// statement before another drops it, as do a loop's or a `defer`'s body,
// and `let _ =`; a function body passes it to the function's result (the
// emitter returns the last statement of a function with results).
// Anything else uses it: an operand, an argument, a binding, a condition.
fn value_is_used(db: const CompilerDb&, node_id: i32) -> bool {
    var cur = node_id;
    for step in db.nodes.len {
        let p = db.nodes[cur].parent;
        guard p >= 0 && p < db.nodes.len else { return false; }
        let pk = db.nodes[p].kind;
        let is_block = db.nodes[cur].kind == AstKind.Block;
        if pk == AstKind.FnDecl { return decl_result_count(db, p) > 0; }
        if pk == AstKind.Block {
            guard db.nodes[cur].next < 0 else { return false; }
        } else if pk == AstKind.ForStmt || pk == AstKind.WhileStmt || pk == AstKind.LoopStmt || pk == AstKind.DeferStmt
            || pk == AstKind.GuardStmt {
            return !is_block;
        } else if pk == AstKind.LetDecl {
            return trim_ascii_ws(text_of(db, db.nodes[p].span)) != "_";
        } else if pk == AstKind.IfStmt || pk == AstKind.IfExpr || pk == AstKind.MatchStmt {
            guard db.nodes[p].first != cur else { return true; }
        } else if pk != AstKind.MatchArm && pk != AstKind.BlockExpr {
            return true;
        }
        cur = p;
    }
    return false;
}

// Whether a call gives all its results: to `let a, b = f()` or `a, b =
// f()`, to `return f()`, or to nothing (goose_spec.md §7.1). Anywhere else
// its value is used, it is the first.
fn call_gives_all_results(db: const CompilerDb&, node_id: i32) -> bool {
    let p = db.nodes[node_id].parent;
    guard p >= 0 && p < db.nodes.len else { return false; }
    let pk = db.nodes[p].kind;
    let lhs = trim_ascii_ws(text_of(db, db.nodes[p].span));
    if pk == AstKind.ReturnStmt && db.nodes[p].first == node_id && db.nodes[node_id].next < 0 { return true; }
    if pk == AstKind.LetDecl && ((db.nodes[p].extra_flags & LET_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0) { return true; }
    if pk == AstKind.AssignStmt && ((db.nodes[p].flags & ASSIGN_FLAG_MULTI) != 0 || slice_find(lhs, ",") >= 0) { return true; }
    return !value_is_used(db, node_id);
}

fn check_call_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let sp = db.nodes[node_id].span;
    if name == "assert" && db.nodes[node_id].kind == AstKind.CallExpr {
        st.plans[plan_idx].may_abort = true;
        return;
    }
    if db.nodes[node_id].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(name) {
        if check_buf_ufcs_node(db, st.plans[plan_idx], node_id, name) {
            return;
        }
    }
    let callee_idx = find_plan_by_node(db, st, node_id);
    if callee_idx < 0 && calls_type_overload(db, st, node_id) {
        mark_skip_callee(st.plans[plan_idx], "overload the argument types do not pick: ", name, sp);
        return;
    }
    // A call of a generic function that no instance took (sema/generics.goose
    // says why): written as a call of the template, which is no definition.
    if callee_idx >= 0 && is_generic_template(db, st.plans[callee_idx].fn_node) {
        var why: u8[..256] = [];
        generic_call_problem(db, node_id, st.plans[plan_idx].fn_node, why);
        mark_skip(st.plans[plan_idx], why[..], sp);
        return;
    }
    if is_builtin_extern_callee(db, st, node_id, callee_idx) && check_scalar_builtin_call(db, node_id) {
        return;
    }
    if callee_idx < 0 {
        if is_io_builtin(name) && db.nodes[node_id].kind == AstKind.CallExpr {
            guard st.allow_io else {
                mark_skip_callee(st.plans[plan_idx], "io builtin (use --io) ", name, sp);
                return;
            }
            let problem, at = io_builtin_call_problem(db, node_id);
            if problem.len > 0 {
                let quote = if at != node_id { trim_ascii_ws(text_of(db, db.nodes[at].span)) } else { "" };
                mark_skip_callee(st.plans[plan_idx], problem, quote, db.nodes[at].span);
                return;
            }
            if io_builtin_needs_io(name) {
                st.plans[plan_idx].may_abort = true;
                st.plans[plan_idx].uses_io = true;
            }
            return;
        }
        if check_scalar_builtin_call(db, node_id) {
            let base = strip_ns_prefix(name);
            if base == "div_euclid" || base == "rem" || base == "abort" || base == "panic" || base == "exit" {
                st.plans[plan_idx].may_abort = true;
            }
            return;
        }
        if check_std_pure_call(db, st, plan_idx, node_id) { return; }
        // abs and clamp, which Hiss does not define, were written as calls
        // to unknown Lean functions.
        let base = strip_ns_prefix(name);
        let unwritten = base == "abs" || base == "clamp";
        let what = if unwritten { "builtin hiss does not translate: " } else if is_name_text(name) { "call to unknown or stdlib fn " } else { "construct hiss does not parse: " };
        mark_skip_callee(st.plans[plan_idx], what, name, sp);
        return;
    }
    if st.plans[callee_idx].std_decl && !check_std_decl_call(db, st, plan_idx, node_id, callee_idx) { return; }
    // Where one value goes, Goose takes the call's first result; hiss would
    // write the call as all of them.
    if decl_result_count(db, st.plans[callee_idx].fn_node) > 1 && !call_gives_all_results(db, node_id) {
        mark_skip_callee(st.plans[plan_idx], "call with several results as a value: ", name, sp);
        return;
    }
    if st.plans[callee_idx].mut_ref_count > 0 || fn_has_distinct_param(db, st.plans[callee_idx].fn_node) {
        if !check_call_mut_ref_aliasing(db, st, st.plans[plan_idx], node_id, callee_idx) {
            return;
        }
        if !check_extern_ref_args(db, st, plan_idx, node_id, callee_idx) {
            return;
        }
    }
    if plan_global_count(st, callee_idx) > 0 && !is_buf_method_call(db, node_id) && !check_global_alias_args(db, st, st.plans[plan_idx], node_id, callee_idx) {
        return;
    }
    if call_needs_fit(db, st, node_id) { st.plans[plan_idx].may_abort = true; }
    if st.record_callees {
        st.callees.push(callee_idx);
        st.callee_via.push(-1);
    }
}

// A call of an extern fn whose calls hiss writes as a Hiss builtin
// (check_extern_header does not declare it). Any other extern is called as
// the opaque declaration it is.
fn is_builtin_extern_callee(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, pidx: i32) -> bool {
    guard pidx >= 0 && pidx < st.plans.len && is_extern_fn(db, st.plans[pidx].fn_node) else { return false; }
    return db.nodes[node_id].kind == AstKind.CallExpr && is_scalar_builtin_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
}

// An identifier that may name an element or a field of something larger:
// a reference parameter of the caller, or a `for &x` binder (an element of
// what the loop iterates).
fn arg_may_be_inner_ref(db: const CompilerDb&, arg: i32) -> bool {
    guard db.nodes[arg].kind == AstKind.Ident else { return false; }
    let sym = db.nodes[arg].ref_sym;
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ParamSym {
        let pd = db.symbols[sym].decl_node;
        guard pd >= 0 && pd < db.nodes.len else { return true; }
        return parse_type_desc(db, text_of(db, db.nodes[pd].aux_span), db.nodes[pd].aux_span.file_id).is_ref;
    }
    let name = trim_ascii_ws(text_of(db, db.nodes[arg].span));
    var cur = db.nodes[arg].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { return false; }
        if db.nodes[cur].kind == AstKind.ForStmt && for_ref_binder(db, cur) == name { return true; }
        cur = db.nodes[cur].parent;
    }
    return false;
}

// The C of an extern fn without `pure` may write past a reference into the
// array or struct around its referent (it has the pointer: goose-crypto's
// shim writes a block through a `u64&` to its first word), and hiss writes
// back the referent only. An element or a field is refused as a mutable
// argument already (check_call_mut_ref_aliasing), and a reference
// parameter or a `for &x` binder may be one, so neither is passed to such
// an extern's reference parameter. `extern pure fn` writes nothing through
// its parameters (goose_spec.md §7.10).
fn check_extern_ref_args(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32, callee_idx: i32) -> bool {
    let fn_n = st.plans[callee_idx].fn_node;
    guard is_extern_fn(db, fn_n) && !is_pure_extern_fn(db, fn_n) else { return true; }
    var p = db.nodes[fn_n].first;
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let ptd = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
        let is_ref_param = ptd.is_ref && !ptd.is_const && !ptd.is_buf && ptd.kind != TyKind.ByteBuf;
        if is_ref_param && arg_may_be_inner_ref(db, a) {
            let what = "reference parameter or for &x binder passed to extern fn ";
            mark_skip_callee(st.plans[plan_idx], what, trim_ascii_ws(text_of(db, db.nodes[node_id].span)), db.nodes[a].span);
            return false;
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return true;
}

recursive fn block_has_defer_hazard(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.ReturnStmt || k == AstKind.BreakStmt || k == AstKind.ContinueStmt || k == AstKind.UnresolvedHazard {
        return true;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if block_has_defer_hazard(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

fn is_supported_defer(db: const CompilerDb&, node_id: i32) -> bool {
    let p = db.nodes[node_id].parent;
    guard p >= 0 && p < db.nodes.len && (db.nodes[p].kind == AstKind.Block || db.nodes[p].kind == AstKind.BlockExpr) else {
        return false;
    }
    let inner = db.nodes[node_id].first;
    guard inner >= 0 && inner < db.nodes.len && db.nodes[inner].kind == AstKind.Block else { return false; }
    return !block_has_defer_hazard(db, inner);
}

// A `{ ... }` block the emitter writes: one that is a statement of a block,
// or a value with nothing in it but its value, written as that value. A
// block used as a value with statements before it (`a[{ n++; 1 }]`, `let y
// = { let t = k; t * 3 };`) is not translated.
fn block_expr_is_written(db: const CompilerDb&, node_id: i32) -> bool {
    let p = db.nodes[node_id].parent;
    if p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Block { return true; }
    let blk = db.nodes[node_id].first;
    guard blk >= 0 && blk < db.nodes.len && db.nodes[blk].kind == AstKind.Block else { return false; }
    let inner = db.nodes[blk].first;
    return inner >= 0 && inner < db.nodes.len && db.nodes[inner].next < 0 && !is_stmt_only_kind(db.nodes[inner].kind);
}

fn match_has_arm(db: const CompilerDb&, match_id: i32) -> bool {
    var c = db.nodes[match_id].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        if db.nodes[c].kind == AstKind.MatchArm { return true; }
        c = db.nodes[c].next;
    }
    return false;
}

// Whether no path through a block reaches its end: a statement of it
// leaves (stmt_leaves), with only guards whose else leaves before it. A
// guard without an else, or with one that reaches its end, skips the
// rest of the block where its condition is false (goose_spec.md §6.4),
// and the block then ends.
recursive fn block_leaves(db: const CompilerDb&, blk: i32) -> bool {
    guard blk >= 0 && blk < db.nodes.len else { return false; }
    if db.nodes[blk].kind != AstKind.Block { return stmt_leaves(db, blk); }
    var cur = db.nodes[blk].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.GuardStmt && !guard_else_leaves(db, cur) { return false; }
        if stmt_leaves(db, cur) { return true; }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Whether a `break`'s innermost construct it leaves is a `block { ... }`
// expression (goose_spec.md §6.4), not a loop.
fn breaks_out_of_block_expr(db: const CompilerDb&, node_id: i32) -> bool {
    var p = db.nodes[node_id].parent;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { return false; }
        let k = db.nodes[p].kind;
        if k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt || k == AstKind.FnDecl { return false; }
        if k == AstKind.BlockExpr && slice_starts_with(trim_ascii_ws(text_of(db, db.nodes[p].span)), "block") { return true; }
        p = db.nodes[p].parent;
    }
    return false;
}

// A match arm whose pattern is a `const for` or `const if` (goose_spec.md
// §8.1), which the emitter would paste into Lean as Goose source.
recursive fn pattern_is_const_construct(db: const CompilerDb&, pat: i32, depth: i32) -> const u8[:] {
    guard pat >= 0 && pat < db.nodes.len && depth < 32 else { return ""; }
    let t = trim_ascii_ws(text_of(db, db.nodes[pat].span));
    if slice_starts_with(t, "const for") { return "const for arm"; }
    if slice_starts_with(t, "const if") { return "const if arm"; }
    var c = db.nodes[pat].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        let w = pattern_is_const_construct(db, c, inc_i32(depth));
        if w.len > 0 { return w; }
        c = db.nodes[c].next;
    }
    return "";
}

fn check_arm_const_construct(db: const CompilerDb&, plan: FnPlan&, arm: i32) -> bool {
    var pat = db.nodes[arm].extra_start;
    for step in db.nodes[arm].extra_count {
        guard pat >= 0 && pat < db.nodes.len else { break; }
        let w = pattern_is_const_construct(db, pat, 0);
        if w.len > 0 {
            mark_skip(plan, w, db.nodes[pat].span);
            return false;
        }
        pat = db.nodes[pat].next;
    }
    return true;
}

// Whether a statement never reaches its end: a `return`, `break` or
// `continue`, `abort()` or `panic()`, an `if` whose branches all leave,
// a block that does, a `loop` no `break` leaves (loop_falls). A `break`
// in a loop leaves the loop, not the block holding it.
recursive fn stmt_leaves(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.ReturnStmt || k == AstKind.BreakStmt || k == AstKind.ContinueStmt { return true; }
    if k == AstKind.Block { return block_leaves(db, node_id); }
    if k == AstKind.LoopStmt { return !loop_falls(db, node_id); }
    if k == AstKind.CallExpr {
        let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        return name == "abort" || name == "panic";
    }
    guard k == AstKind.IfStmt else { return false; }
    let c = db.nodes[node_id].first;
    let t = if c >= 0 { db.nodes[c].next } else { -1 };
    let e = if t >= 0 { db.nodes[t].next } else { -1 };
    return e >= 0 && block_leaves(db, t) && block_leaves(db, e);
}

// Whether a guard's else block leaves (block_leaves), as in `guard c
// else { return; }`.
recursive fn guard_else_leaves(db: const CompilerDb&, node_id: i32) -> bool {
    let cond_n = db.nodes[node_id].first;
    let else_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    return else_n >= 0 && block_leaves(db, else_n);
}

// Whether a statement is a guard that skips statements after it in its
// block: `guard c; rest` is `if c { rest }`, and `guard c else { s }
// rest` is `if c { rest } else { s }` (goose_spec.md §6.4). Where `s`
// leaves, that is `if !c { s }` followed by `rest`.
fn guard_skips_rest(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.GuardStmt else {
        return false;
    }
    return db.nodes[node_id].next >= 0 && !guard_else_leaves(db, node_id);
}

// What a `break` leaves: the innermost loop or `block { }` around it
// (goose_spec.md §6.4); -1 where there is none in its function.
fn break_target(db: const CompilerDb&, node_id: i32) -> i32 {
    var p = db.nodes[node_id].parent;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { return -1; }
        let k = db.nodes[p].kind;
        if k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt { return p; }
        if k == AstKind.FnDecl { return -1; }
        if k == AstKind.BlockExpr && slice_starts_with(trim_ascii_ws(text_of(db, db.nodes[p].span)), "block") {
            return p;
        }
        p = db.nodes[p].parent;
    }
    return -1;
}

// Whether a loop can reach its end: a `break` in it leaves it, not a loop
// or `block` inside it. A `loop` with none runs until a `return` or an
// abort, or forever.
fn loop_falls(db: const CompilerDb&, loop_id: i32) -> bool {
    var cur = loop_id;
    for step in db.nodes.len {
        cur = advance_preorder(db, loop_id, cur);
        guard cur >= 0 else { return false; }
        if db.nodes[cur].kind == AstKind.BreakStmt && break_target(db, cur) == loop_id { return true; }
    }
    return true;
}

// An index or a slice of a value hiss does not take for an array: "index
// of a value that is no array or slice: p", "... of a type hiss does not
// infer: x".
fn mark_skip_not_array(db: const CompilerDb&, plan: FnPlan&, what: const u8[:], base: i32, sp: Span) {
    var why: u8[..256] = [];
    reason_push(why, what);
    let unknown = base < 0 || db.nodes[base].ty_kind == TyKind.Unknown;
    reason_push(why, if unknown { "of a value of a type hiss does not infer: " } else { "of a value that is no array or slice: " });
    if base >= 0 { push_quote(why, text_of(db, db.nodes[base].span)); }
    mark_skip(plan, why[..], sp);
}

fn check_unsupported_kind(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.BlockExpr && !block_expr_is_written(db, node_id) {
        mark_skip(plan, "block with statements as a value", sp);
        return true;
    }
    if k == AstKind.SliceExpr {
        let base = db.nodes[node_id].first;
        if base < 0 || !is_slice_or_buf_ty(db.nodes[base].ty_kind) {
            mark_skip_not_array(db, plan, "slice ", base, sp);
            return true;
        }
        return false;
    }
    if k == AstKind.DeferStmt {
        if !is_supported_defer(db, node_id) {
            mark_skip(plan, "defer statement", sp);
            return true;
        }
        return false;
    }
    // A break with a value lost it (`break 1`); one out of a `block`
    // expression, which Lean has not, breaks the loop around it or none.
    if k == AstKind.BreakStmt && (db.nodes[node_id].first >= 0 || breaks_out_of_block_expr(db, node_id)) {
        mark_skip(plan, if db.nodes[node_id].first >= 0 { "break with a value" } else { "break out of a block expression" }, sp);
        return true;
    }
    // A match whose arms the parser took none of (a `const for` around them
    // all) was written as its scrutinee alone.
    if k == AstKind.MatchStmt && !match_has_arm(db, node_id) {
        mark_skip(plan, "match whose arms hiss does not parse", sp);
        return true;
    }
    // Statements write_stmt has no translation for, which it would drop.
    if k == AstKind.YieldExpr || k == AstKind.ConstIf || k == AstKind.TrailingBlock {
        mark_skip(plan, if k == AstKind.YieldExpr { "yield" } else if k == AstKind.ConstIf { "const if" } else { "block argument" }, sp);
        return true;
    }
    if k == AstKind.UnresolvedHazard {
        var why: u8[..256] = [];
        reason_push(why, "construct hiss does not parse: ");
        push_quote(why, text_of(db, sp));
        mark_skip(plan, why[..], sp);
        return true;
    }
    if k == AstKind.ForStmt {
        let flags = db.nodes[node_id].flags;
        if (flags & FOR_FLAG_CONST) != 0 {
            mark_skip(plan, "const for loop", sp);
            return true;
        }
        let vraw = trim_ascii_ws(text_of(db, sp));
        if slice_find(vraw, ",") >= 0 && (flags & FOR_FLAG_ELEM_IDX) == 0 {
            mark_skip(plan, "multi-binder for loop", sp);
            return true;
        }
        if (flags & FOR_FLAG_RANGE) == 0 && (flags & FOR_FLAG_ELEM) == 0 {
            mark_skip(plan, "for loop target", sp);
            return true;
        }
    }
    return false;
}

// Why hiss does not write a compound assignment (`v *= 2`, `n++`), or "":
// as binary_problem, on the target: one that is no number (elementwise on
// an array), or of a type the sema did not infer where the translation
// depends on it (`/=`, `%=`, shifts, checked arithmetic under --mode debug).
fn compound_problem(db: const CompilerDb&, node_id: i32, debug: bool) -> const u8[:] {
    let op = db.nodes[node_id].op_tok;
    guard op != TOK_ASSIGN && op != TOK_REBIND else { return ""; }
    let t = db.nodes[node_id].ty_kind;
    let bitwise = op == TOK_ANDEQ || op == TOK_OREQ || op == TOK_XOREQ;
    if t == TyKind.Unknown {
        let by_type = op == TOK_DIVEQ || op == TOK_MODEQ || op == TOK_SHLEQ || op == TOK_SHREQ;
        let checked = debug && (op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC);
        return if by_type || checked { "compound assignment to a value of a type hiss does not infer: " } else { "" };
    }
    let ok = is_number_ty(t) || (bitwise && t == TyKind.Bool);
    return if ok { "" } else { "compound assignment to a value hiss does not take for a number: " };
}

fn check_assign_stmt(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let op = db.nodes[node_id].op_tok;
    let sp = db.nodes[node_id].span;
    if op == TOK_REBIND { mark_skip(plan, "reference rebind .=", sp); return false; }
    let lhs = trim_ascii_ws(text_of(db, sp));
    if (db.nodes[node_id].flags & ASSIGN_FLAG_GLOBAL) != 0 && !check_global_assign(db, st, plan, node_id) {
        return false;
    }
    if (db.nodes[node_id].flags & ASSIGN_FLAG_IMMUT) != 0 {
        mark_skip(plan, "assignment to immutable or loop binding", sp);
        return false;
    }
    if db.nodes[node_id].ty_kind == TyKind.Unsupported {
        mark_skip(plan, "field or index assignment", sp);
        return false;
    }
    let place = assign_path_place(db, node_id);
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        let rhs = assign_rhs(db, node_id);
        let base = if rhs >= 0 { db.nodes[rhs].next } else { db.nodes[node_id].first };
        // A place hiss writes as one (write_place_assign_stmt) starts at a
        // variable.
        let as_place = op != TOK_ASSIGN || place_has_index(db, base);
        if db.nodes[node_id].ty_kind == TyKind.Unknown || (as_place && place_root(db, base) < 0) {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
        plan.may_abort = true;
        if op == TOK_ASSIGN { return true; }
    } else if place >= 0 {
        if !place_structs_supported(db, place) {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
        if place_has_index(db, place) { plan.may_abort = true; }
    } else if slice_find(lhs, "[") >= 0 && (db.nodes[node_id].flags & ASSIGN_FLAG_MULTI) == 0 {
        mark_skip(plan, "field or index assignment", sp);
        return false;
    } else if slice_find(lhs, ".") >= 0 && (db.nodes[node_id].flags & ASSIGN_FLAG_MULTI) == 0 {
        if (db.nodes[node_id].flags & ASSIGN_FLAG_FIELD) == 0 || slice_find(lhs, ",") >= 0 {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
        let ssym = db.nodes[node_id].ty_sym;
        if ssym < 0 || !struct_is_supported(db, ssym, 0) {
            mark_skip(plan, "field or index assignment", sp);
            return false;
        }
    }
    let problem = compound_problem(db, node_id, st.debug_mode);
    if problem.len > 0 {
        mark_skip_callee(plan, problem, lhs, sp);
        return false;
    }
    if (op == TOK_DIVEQ || op == TOK_MODEQ) && !is_float_ty(db.nodes[node_id].ty_kind) { plan.may_abort = true; }
    if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        if op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC {
            plan.may_abort = true;
        }
    }
    if !check_limited_assign(db, plan, node_id) { return false; }
    if assign_fit_cap(db, node_id) >= 0 { plan.may_abort = true; }
    return true;
}

// Appends `s` with each run of whitespace one space, cut to 48 bytes with
// "...": an expression a reason quotes, which may be long (an array).
fn push_quote(buf: u8[..256]&, s: const u8[:]) {
    var short: u8[..256] = [];
    let _ = push_one_line(short, trim_ascii_ws(s));
    if short.len <= 48 {
        reason_push(buf, short[..]);
        return;
    }
    reason_push(buf, short[..45]);
    reason_push(buf, "...");
}

// "initializer: " `what` and a quote of the node: why a constant's
// initializer cannot be written in a `def`; returns the node.
fn init_reason(db: const CompilerDb&, why: u8[..256]&, what: const u8[:], node: i32, tail: const u8[:]) -> i32 {
    why.clear();
    reason_push(why, "initializer: ");
    reason_push(why, what);
    push_quote(why, text_of(db, db.nodes[node].span));
    reason_push(why, tail);
    return node;
}

// A name in a constant's initializer: a string, `default<T>()` of a type
// whose default value Lean gets right, or a constant hiss declares; -1, or
// the node, with why not.
recursive fn const_ident_problem(db: const CompilerDb&, node: i32, debug: bool, stack: i32[..32]&, why: u8[..256]&) -> i32 {
    let sp = db.nodes[node].span;
    let txt = trim_ascii_ws(text_of(db, sp));
    guard txt.len > 0 && txt[0] != '"' else { return -1; }
    if slice_starts_with(txt, "default<") {
        let tsp = db.nodes[node].aux_span;
        let td = parse_type_desc(db, text_of(db, tsp), tsp.file_id);
        if td.kind == TyKind.Unknown || td.kind == TyKind.Unsupported {
            return init_reason(db, why, "default<T>() type ", node, "");
        }
        return if default_value_is_exact(db, td, 0) { -1 } else { init_reason(db, why, "default value of ", node, "") };
    }
    let sym = find_symbol_in_file(db, sp.file_id, txt);
    guard sym >= 0 && sym < db.symbols.len else {
        return init_reason(db, why, if slice_find(txt, "::") >= 0 { "unresolved qualified symbol " } else { "unknown identifier " }, node, "");
    }
    let sk = db.symbols[sym].kind;
    guard sk == SymKind.ConstSym else {
        return init_reason(db, why, if sk == SymKind.FnSym { "function value " } else { "name of no value " }, node, "");
    }
    if db.symbols[sym].is_var { return init_reason(db, why, "global mutable variable ", node, ""); }
    for s in stack {
        if s == sym { return init_reason(db, why, "cyclic dependency on constant ", node, ""); }
    }
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DONE) != 0 && (fl & SYM_FLAG_CONST_LEFT) == 0 { return -1; }
    var inner: u8[..256] = [];
    let bad, _ = const_problem(db, sym, debug, stack, inner);
    guard bad else { return -1; }
    let _ = init_reason(db, why, "constant ", node, ": ");
    reason_push(why, inner[..]);
    return node;
}

// Why a literal leaves Lean a field to fill wrongly (lit_left_out_field):
// "field default Drop.first", a default the structure does not declare, or
// "default value of Shape", one Lean's `default` gets wrong.
fn push_left_out_field(db: const CompilerDb&, lit: i32, lf: i32, buf: u8[..256]&) {
    if db.nodes[lf].first >= 0 {
        reason_push(buf, "field default ");
        reason_push(buf, strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[lit].span))));
        reason_push(buf, ".");
        reason_push(buf, trim_ascii_ws(text_of(db, db.nodes[lf].span)));
        return;
    }
    reason_push(buf, "default value of ");
    let _ = push_one_line(buf, trim_ascii_ws(text_of(db, db.nodes[lf].aux_span)));
}

// Why hiss does not write a struct or variant literal, in `why`: a struct
// it does not translate ("struct literal Opt: field Opt.a: i64?"), a
// variant of an enum it does not ("struct literal E.V: variant E.W: field
// w: i64?"), a type alias of a struct, a name of no struct. False if it
// writes it (lit_left_out_field aside).
fn struct_lit_problem(db: const CompilerDb&, lit: i32, why: u8[..256]&) -> bool {
    let sp = db.nodes[lit].span;
    let name = trim_ascii_ws(text_of(db, sp));
    let sym = find_symbol_in_file(db, sp.file_id, name);
    let vsym = variant_lit_sym(db, lit);
    let esym = if vsym >= 0 { db.symbols[vsym].ty_sym } else { -1 };
    let enum_ok = vsym < 0 || enum_is_supported(db, esym, 0);
    guard sym < 0 || !struct_is_supported(db, sym, 0) || !enum_ok else { return false; }
    reason_push(why, "struct literal ");
    let _ = push_one_line(why, name);
    if sym < 0 {
        reason_push(why, ": unknown type");
    } else if db.symbols[sym].kind == SymKind.TypeAliasSym {
        reason_push(why, ": type alias of ");
        let _ = push_one_line(why, trim_ascii_ws(text_of(db, db.symbols[sym].type_span)));
    } else if db.symbols[sym].kind == SymKind.StructSym || (vsym >= 0 && !struct_is_supported(db, sym, 0)) {
        push_struct_drop(db, sym, why);
    } else if esym >= 0 {
        let v, f = unsupported_enum_payload(db, esym);
        if v >= 0 {
            reason_push(why, ": ");
            push_variant_reason(db, esym, v, f, why);
        }
    }
    return true;
}

// A struct or variant literal in a constant's initializer: of a struct or
// enum hiss declares, leaving Lean no field to fill wrongly
// (lit_left_out_field); -1, or the node, with why not.
fn const_lit_problem(db: const CompilerDb&, node: i32, why: u8[..256]&) -> i32 {
    var lit_why: u8[..256] = [];
    if struct_lit_problem(db, node, lit_why) {
        why.clear();
        reason_push(why, "initializer: ");
        reason_push(why, lit_why[..]);
        return node;
    }
    let lf = lit_left_out_field(db, node);
    guard lf >= 0 else { return -1; }
    why.clear();
    reason_push(why, "initializer: ");
    push_left_out_field(db, node, lf, why);
    return node;
}

// What hiss cannot write of a constant's initializer in a `def`, which Lean
// evaluates outside `do`: an operation that may abort (an integer `/` or
// `%`, an index, a debug-checked operation), a name hiss does not declare,
// a construct that needs a function's body, and a call unless `calls_ok`
// (a call constant, which call_const_problem decides once the functions
// are analyzed). -1 if nothing, else the node, with why in `why`.
recursive fn const_init_problem(db: const CompilerDb&, node: i32, debug: bool, stack: i32[..32]&, why: u8[..256]&, depth: i32, calls_ok: bool) -> i32 {
    guard node >= 0 && node < db.nodes.len else { return -1; }
    guard depth < 64 else { return init_reason(db, why, "expression nested too deep: ", node, ""); }
    let k = db.nodes[node].kind;
    let tk = db.nodes[node].ty_kind;
    let op = db.nodes[node].op_tok;
    if is_literal_kind(k) || k == AstKind.NullLit { return -1; }
    if k == AstKind.Ident { return const_ident_problem(db, node, debug, stack, why); }
    if k == AstKind.StructLit {
        let bad = const_lit_problem(db, node, why);
        if bad >= 0 { return bad; }
    } else if k == AstKind.FieldExpr {
        if is_enum_variant_expr(db, node) { return -1; }
        if tk == TyKind.Unknown || tk == TyKind.Unsupported { return init_reason(db, why, "field of a value of a type hiss does not infer: ", node, ""); }
    } else if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        guard calls_ok else { return init_reason(db, why, "call to ", node, ""); }
    } else if k == AstKind.IndexExpr {
        return init_reason(db, why, "", node, ", which may abort");
    } else if k == AstKind.BinaryExpr {
        if !is_supported_bin_op(op) || tk == TyKind.Unsupported { return init_reason(db, why, "operator hiss does not translate: ", node, ""); }
        let problem = binary_problem(db, node, debug);
        if problem.len > 0 { return init_reason(db, why, problem, node, ""); }
        if (op == TOK_DIV || op == TOK_MOD) && !is_float_ty(tk) { return init_reason(db, why, "", node, ", which may abort"); }
        if debug && is_debug_checked_bin(op, tk) { return init_reason(db, why, "", node, ", which may abort (--mode debug)"); }
    } else if k == AstKind.UnaryExpr {
        let a = db.nodes[node].first;
        let lit = a >= 0 && db.nodes[a].kind == AstKind.IntLit;
        if op == TOK_AMP || tk == TyKind.Unsupported { return init_reason(db, why, "operator hiss does not translate: ", node, ""); }
        let problem = unary_problem(db, node, debug);
        if problem.len > 0 { return init_reason(db, why, problem, node, ""); }
        if debug && op == TOK_MINUS && is_signed_ty(tk) && !lit { return init_reason(db, why, "", node, ", which may abort (--mode debug)"); }
    } else if k == AstKind.CastExpr {
        if !is_scalar_ty_kind(tk) { return init_reason(db, why, "cast target: ", node, ""); }
        let problem = cast_problem(db, node);
        if problem.len > 0 { return init_reason(db, why, problem, node, ""); }
        let checked = debug && db.nodes[node].cast_mode == CastMode.CheckedAs && !is_float_ty(tk);
        if checked { return init_reason(db, why, "", node, ", which may abort (--mode debug)"); }
    } else if k != AstKind.ArrayLit && k != AstKind.FieldDecl {
        return init_reason(db, why, "construct hiss writes only in a function: ", node, "");
    }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let bad = const_init_problem(db, child, debug, stack, why, inc_i32(depth), calls_ok);
        if bad >= 0 { return bad; }
        child = db.nodes[child].next;
    }
    return -1;
}

// Why hiss does not declare a `let` or `const` global, in `why`, and the
// node that is about: a global variable, a type it does not translate, an
// initializer it cannot write in a `def` (const_init_problem). False if it
// declares it.
recursive fn const_problem(db: const CompilerDb&, sym: i32, debug: bool, stack: i32[..32]&, why: u8[..256]&) -> bool, i32 {
    why.clear();
    let decl = db.symbols[sym].decl_node;
    guard decl >= 0 && decl < db.nodes.len else { reason_push(why, "declaration hiss does not parse"); return true, -1; }
    if db.symbols[sym].is_var { reason_push(why, "global mutable variable"); return true, decl; }
    if db.nodes[decl].op_tok == TOK_REBIND { reason_push(why, "reference binding .="); return true, decl; }
    let rhs = db.nodes[decl].first;
    guard rhs >= 0 && rhs < db.nodes.len else { reason_push(why, "declaration without a value"); return true, decl; }
    let tsp = db.symbols[sym].type_span;
    let raw = trim_ascii_ws(text_of(db, tsp));
    let td = const_value_desc(db, sym);
    if raw.len > 0 && (td.is_ref || !is_supported_value_ty(db, td, 0)) {
        type_reason(db, "type", raw, tsp.file_id, td, why);
        return true, decl;
    }
    if raw.len == 0 && td.kind != TyKind.IntLit && !is_supported_value_ty(db, td, 0) {
        return true, init_reason(db, why, "value of a type hiss does not translate: ", rhs, "");
    }
    guard stack.len < stack.cap else { reason_push(why, "constants nested too deep"); return true, decl; }
    // A call constant settle_call_consts left out: its call, as any other.
    let fl = db.symbols[sym].sym_flags;
    let calls_ok = (fl & SYM_FLAG_CONST_CALL) == 0 || (fl & SYM_FLAG_CONST_LEFT) == 0;
    stack.push(sym);
    let bad = const_init_problem(db, rhs, debug, stack, why, 0, calls_ok);
    stack.pop();
    return bad >= 0, bad;
}

// Whether a constant's initializer names no type and only constants
// declared before the module's types: literals, strings, operators and
// casts over them, `.len` of a string, `default<T>()` of a scalar.
recursive fn init_is_early(db: const CompilerDb&, node: i32, depth: i32) -> bool {
    guard node >= 0 && node < db.nodes.len else { return true; }
    guard depth < 64 else { return false; }
    let k = db.nodes[node].kind;
    if is_literal_kind(k) { return true; }
    if k == AstKind.Ident {
        let sp = db.nodes[node].span;
        let txt = trim_ascii_ws(text_of(db, sp));
        if txt.len > 0 && txt[0] == '"' { return true; }
        if slice_starts_with(txt, "default<") { return is_scalar_ty_kind(db.nodes[node].ty_kind); }
        let sym = find_symbol_in_file(db, sp.file_id, txt);
        return sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && const_is_early(db, sym, inc_i32(depth));
    }
    if k == AstKind.FieldExpr {
        guard trim_ascii_ws(text_of(db, db.nodes[node].aux_span)) == "len" else { return false; }
    } else if k != AstKind.UnaryExpr && k != AstKind.BinaryExpr && k != AstKind.CastExpr {
        return false;
    }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if !init_is_early(db, child, inc_i32(depth)) { return false; }
        child = db.nodes[child].next;
    }
    return true;
}

// Whether a constant may come before the module's types, as a struct
// field default naming it needs (ident_default_in_structure): a scalar or a
// string, whose initializer is init_is_early. Any other is declared after
// them: a struct, an enum, an array.
recursive fn const_is_early(db: const CompilerDb&, sym: i32, depth: i32) -> bool {
    guard depth < 32 else { return false; }
    let td = const_value_desc(db, sym);
    let string = td.kind == TyKind.ByteSlice && td.array_kind == ArrayKind.Slice;
    guard td.kind == TyKind.IntLit || is_scalar_ty_kind(td.kind) || string else { return false; }
    let decl = db.symbols[sym].decl_node;
    let rhs = if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
    return init_is_early(db, rhs, depth);
}

// Classifies every `let` and `const` global once, before any function is
// analyzed (SYM_FLAG_CONST_*): whether hiss declares it, and whether before
// or after the module's types. A call constant (SYM_FLAG_CONST_CALL), whose
// initializer calls a function, is declared until settle_call_consts finds
// a call call_const_problem refuses; it and the constants that name one
// (SYM_FLAG_CONST_DEFER) are declared among the functions.
fn classify_consts(db: CompilerDb&, debug: bool) {
    var stack: i32[..32] = [];
    var why:   u8[..256] = [];
    for i in db.symbols.len {
        guard db.symbols[i].kind == SymKind.ConstSym else { continue; }
        stack.clear();
        let bad, _ = const_problem(db, i as i32, debug, stack, why);
        var fl = db.symbols[i].sym_flags | SYM_FLAG_CONST_DONE;
        if bad {
            fl = fl | SYM_FLAG_CONST_LEFT;
        } else if !const_is_early(db, i as i32, 0) {
            fl = fl | SYM_FLAG_CONST_LATE;
        }
        if !bad && init_has_call(db, const_rhs(db, i as i32), 0) { fl = fl | SYM_FLAG_CONST_CALL | SYM_FLAG_CONST_DEFER; }
        db.symbols[i].sym_flags = fl;
    }
    mark_deferred_consts(db);
}

// A constant's initializer; -1 if it has none.
fn const_rhs(db: const CompilerDb&, sym: i32) -> i32 {
    let decl = db.symbols[sym].decl_node;
    return if decl >= 0 && decl < db.nodes.len { db.nodes[decl].first } else { -1 };
}

recursive fn init_has_call(db: const CompilerDb&, node: i32, depth: i32) -> bool {
    guard node >= 0 && node < db.nodes.len && depth < 64 else { return false; }
    let k = db.nodes[node].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { return true; }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if init_has_call(db, child, inc_i32(depth)) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// The constant (a `let` or `const` global) a name in an initializer refers
// to, or -1.
fn init_ident_const(db: const CompilerDb&, node: i32) -> i32 {
    guard db.nodes[node].kind == AstKind.Ident else { return -1; }
    let sp = db.nodes[node].span;
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && !db.symbols[sym].is_var else { return -1; }
    return sym;
}

// The constant a name in an initializer refers to, if it is a constant
// hiss declares: else -1.
fn init_named_const(db: const CompilerDb&, node: i32) -> i32 {
    guard db.nodes[node].kind == AstKind.Ident else { return -1; }
    let sp = db.nodes[node].span;
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    return if const_is_declared(db, sym) { sym } else { -1 };
}

recursive fn init_names_deferred(db: const CompilerDb&, node: i32, depth: i32) -> bool {
    guard node >= 0 && node < db.nodes.len && depth < 64 else { return false; }
    let named = init_named_const(db, node);
    if named >= 0 && (db.symbols[named].sym_flags & SYM_FLAG_CONST_DEFER) != 0 { return true; }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if init_names_deferred(db, child, inc_i32(depth)) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// SYM_FLAG_CONST_DEFER on each constant that names a call constant, or one
// that does.
fn mark_deferred_consts(db: CompilerDb&) {
    for round in inc_i64(db.symbols.len) {
        var changed = false;
        for i in db.symbols.len {
            guard db.symbols[i].kind == SymKind.ConstSym else { continue; }
            let fl = db.symbols[i].sym_flags;
            guard (fl & SYM_FLAG_CONST_LEFT) == 0 && (fl & SYM_FLAG_CONST_DEFER) == 0 else { continue; }
            if init_names_deferred(db, const_rhs(db, i as i32), 0) {
                db.symbols[i].sym_flags = fl | SYM_FLAG_CONST_DEFER;
                changed = true;
            }
        }
        if !changed { break; }
    }
}

// Whether a constant hiss declares waits for the functions its initializer
// calls, itself or through the constants it names: written among the
// functions, after them (emit_lean_module).
fn const_is_deferred(db: const CompilerDb&, sym: i32) -> bool {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym else { return false; }
    return (db.symbols[sym].sym_flags & SYM_FLAG_CONST_DEFER) != 0 && const_is_declared(db, sym);
}

// Whether hiss declares a constant: classify_consts said so, or, where it
// has not run yet, const_problem does.
recursive fn const_is_declared(db: const CompilerDb&, sym: i32) -> bool {
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && !db.symbols[sym].is_var else { return false; }
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DONE) != 0 { return (fl & SYM_FLAG_CONST_LEFT) == 0; }
    var stack: i32[..32] = [];
    var why:   u8[..256] = [];
    let bad, _ = const_problem(db, sym, false, stack, why);
    return !bad;
}

// Whether a constant comes after the module's types (const_is_early).
fn const_is_late(db: const CompilerDb&, sym: i32) -> bool {
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DONE) != 0 { return (fl & SYM_FLAG_CONST_LATE) != 0; }
    return !const_is_early(db, sym, 0);
}

fn record_ident_const(db: const CompilerDb&, st: AnalysisState&, file_id: i32, txt: const u8[:]) {
    let p = trim_ascii_ws(txt);
    guard p.len > 0 && p != "_" && p[0] != '\'' && p[0] != '"' && p[0] != '-' else { return; }
    let sym = find_symbol_in_file(db, file_id, p);
    guard const_is_declared(db, sym) else { return; }
    record_used_type(db, st, const_value_desc(db, sym), 0);
    push_unique_i32(st.used_consts, sym);
    if st.record_callees && const_is_deferred(db, sym) { record_const_callees(db, st, sym, const_rhs(db, sym), 0); }
}

// A constant whose initializer calls functions (SYM_FLAG_CONST_CALL) is a
// Lean def of that initializer where it means what Goose's global does.
// Goose runs the initializer once, before main, after the globals declared
// before it (goose_spec.md §11.1), and a program that names a global before
// its initializer has run does not compile; an initializer that aborts ends
// the program there, before main. With no input and no global variable it
// reads, the initializer computes the same each run: it never aborts, and
// the def has its value, or it always aborts, and no function of the
// program ever runs, to read the def (written then to fall back on the
// type's default, call_init_may_abort). So each function called must be
// one hiss translates: not skipped, without I/O, writing no reference
// parameter, with one result the constant's type takes as it is, reading
// no global variable, and out of any call cycle (the constant is written
// after it); one that may abort needs a type with a Lean default. Why not,
// in `why`; false if it is. `full` adds what is known only once the
// analysis settled: call cycles and global variables.
recursive fn call_const_problem(db: const CompilerDb&, st: const AnalysisState&, sym: i32, why: u8[..256]&, full: bool, depth: i32) -> bool {
    guard depth < 16 else { why.clear(); reason_push(why, "constants nested too deep"); return true; }
    let rhs = const_rhs(db, sym);
    if call_init_problem(db, st, sym, rhs, why, full, depth, 0) { return true; }
    if call_init_may_abort(db, st, rhs, 0) && !const_value_has_default(db, sym) {
        let _ = init_reason(db, why, "", rhs, ", which may abort, of a type with no Lean default");
        return true;
    }
    return false;
}

// Whether a call constant's initializer may abort: a function it calls may
// (FnPlan.may_abort), or an argument must fit a limited parameter. Its def
// then takes the value of the initializer that does not abort, and the
// type's default where it would: no run of the program reads it then
// (call_const_problem).
recursive fn call_init_may_abort(db: const CompilerDb&, st: const AnalysisState&, node: i32, depth: i32) -> bool {
    guard node >= 0 && node < db.nodes.len && depth < 64 else { return false; }
    let k = db.nodes[node].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        let p = find_plan_by_node(db, st, node);
        if (p >= 0 && st.plans[p].may_abort) || call_needs_fit(db, st, node) { return true; }
    }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if call_init_may_abort(db, st, child, inc_i32(depth)) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Whether the Lean type of a constant's value has a default (`Inhabited`):
// a scalar, an array, a structure or an inductive hiss declares (each
// derives Inhabited).
fn const_value_has_default(db: const CompilerDb&, sym: i32) -> bool {
    let td = const_value_desc(db, sym);
    guard !td.is_ref else { return false; }
    let k = td.kind;
    if k == TyKind.IntLit || k == TyKind.Bool || is_int_ty(k) || is_float_ty(k) { return true; }
    if k == TyKind.ByteSlice || k == TyKind.ByteBuf || k == TyKind.Slice { return true; }
    return (k == TyKind.Struct || k == TyKind.Enum) && td.sym_id >= 0;
}

recursive fn call_init_problem(
    db:    const CompilerDb&,
    st:    const AnalysisState&,
    sym:   i32,
    node:  i32,
    why:   u8[..256]&,
    full:  bool,
    depth: i32,
    nest:  i32,
) -> bool {
    guard node >= 0 && node < db.nodes.len && nest < 64 else { return false; }
    let k = db.nodes[node].kind;
    if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && const_call_problem(db, st, sym, node, why, full) { return true; }
    let named = init_ident_const(db, node);
    if named >= 0 && (db.symbols[named].sym_flags & SYM_FLAG_CONST_DEFER) != 0 {
        var inner: u8[..256] = [];
        if call_const_problem(db, st, named, inner, full, inc_i32(depth)) {
            let _ = init_reason(db, why, "constant ", node, ": ");
            reason_push(why, inner[..]);
            return true;
        }
    }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if call_init_problem(db, st, sym, child, why, full, depth, inc_i32(nest)) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Why one call of a call constant's initializer is no value Lean can take
// for it (call_const_problem); false if it is.
fn const_call_problem(db: const CompilerDb&, st: const AnalysisState&, sym: i32, call: i32, why: u8[..256]&, full: bool) -> bool {
    let p = find_plan_by_node(db, st, call);
    guard p >= 0 else { return init_reason(db, why, "call to ", call, ", no function of the program") >= 0; }
    let plan = st.plans[p];
    let f = plan.fn_node;
    if is_generic_template(db, f) { return init_reason(db, why, "call to ", call, ", a generic call no instance took") >= 0; }
    if plan.std_decl || plan.std_model || plan.builtin_extern || is_extern_fn(db, f) {
        return init_reason(db, why, "call to ", call, ", std's or an extern fn") >= 0;
    }
    if !plan.selected || plan.skipped { return init_reason(db, why, "call to ", call, ", which hiss skips") >= 0; }
    if plan.uses_io { return init_reason(db, why, "call to ", call, ", which does I/O") >= 0; }
    if plan.mut_ref_count > 0 { return init_reason(db, why, "call to ", call, ", which writes a reference parameter") >= 0; }
    if decl_result_count(db, f) != 1 { return init_reason(db, why, "call to ", call, ", which has no single result") >= 0; }
    if call == const_rhs(db, sym) && !const_call_type_fits(db, sym, f) {
        return init_reason(db, why, "call to ", call, ", whose result the constant's type converts") >= 0;
    }
    guard full else { return false; }
    if plan.cycle >= 0 { return init_reason(db, why, "call to ", call, ", of a call cycle") >= 0; }
    if plan_reaches_globals(db, st, p) { return init_reason(db, why, "call to ", call, ", which reads a global variable") >= 0; }
    return false;
}

// The first result type a function declares, and the file it is written in.
fn fn_result_text(db: const CompilerDb&, fn_node: i32) -> const u8[:], i32 {
    if db.nodes[fn_node].ret_count > 0 {
        let rt0 = db.nodes[fn_node].ret_start;
        if rt0 >= 0 && rt0 < db.nodes.len { return text_of(db, db.nodes[rt0].span), db.nodes[rt0].span.file_id; }
    }
    let p0, _, _ = split_top_type_comma(trim_ascii_ws(text_of(db, db.nodes[fn_node].aux_span)));
    return p0, db.nodes[fn_node].aux_span.file_id;
}

// Whether a call constant's type takes its call's result as it is: it has
// no written type, or the result's own; a scalar may widen (§6.3), which
// never aborts. An array adapted to another length or capacity may abort
// (§3.3), and hiss writes no other conversion.
fn const_call_type_fits(db: const CompilerDb&, sym: i32, fn_node: i32) -> bool {
    let tsp = db.symbols[sym].type_span;
    let raw = trim_ascii_ws(text_of(db, tsp));
    guard raw.len > 0 else { return true; }
    let ct = parse_type_desc(db, raw, tsp.file_id);
    let rtxt, rfile = fn_result_text(db, fn_node);
    let rt = parse_type_desc(db, rtxt, rfile);
    guard !ct.is_ref && !rt.is_ref else { return false; }
    if is_scalar_ty_kind(ct.kind) && is_scalar_ty_kind(rt.kind) { return true; }
    return ct.kind == rt.kind && ct.sym_id == rt.sym_id && ct.elem_kind == rt.elem_kind
        && ct.array_kind == rt.array_kind && ct.static_len == rt.static_len;
}

// Whether a name in a body is a global variable's, as check_ident_constraint
// finds one.
fn node_names_global_var(db: const CompilerDb&, node: i32) -> bool {
    guard db.nodes[node].kind == AstKind.Ident else { return false; }
    let rs = db.nodes[node].ref_sym;
    if rs >= 0 && rs < db.symbols.len && db.symbols[rs].is_var && db.symbols[rs].scope_depth == 0
        && (db.symbols[rs].kind == SymKind.ConstSym || db.symbols[rs].kind == SymKind.LocalSym) {
        return true;
    }
    let sp = db.nodes[node].span;
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    return sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym && db.symbols[sym].is_var;
}

recursive fn subtree_names_global_var(db: const CompilerDb&, node: i32) -> bool {
    guard node >= 0 && node < db.nodes.len else { return false; }
    if node_names_global_var(db, node) { return true; }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_names_global_var(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Whether a function, or one it calls, names a global variable.
fn plan_reaches_globals(db: const CompilerDb&, st: const AnalysisState&, root: i32) -> bool {
    var seen: u8[>..]  = [];
    var work: i32[>..] = [];
    for i in st.plans.len { seen.push(0); }
    seen[root] = 1;
    work.push(root);
    for step in inc_i64(st.plans.len) {
        guard work.len > 0 else { break; }
        let p = work.pop();
        if subtree_names_global_var(db, st.plans[p].body_node) { return true; }
        let cs = st.plans[p].callee_start;
        let cc = st.plans[p].callee_count;
        for k in cc {
            let t = st.callees[add_i32(cs, k)];
            if t >= 0 && t < st.plans.len && seen[t] == 0 {
                seen[t] = 1;
                work.push(t);
            }
        }
    }
    return false;
}

// Leaves out each call constant with a call that call_const_problem
// refuses, once the functions are analyzed, and each constant naming one
// left out; true if it left any out, whose users are then skipped by
// another round of the analysis (prepare_and_analyze_db).
fn settle_call_consts(db: CompilerDb&, st: const AnalysisState&) -> bool {
    var any = false;
    var stack: i32[..32] = [];
    var why:   u8[..256] = [];
    for round in inc_i64(db.symbols.len) {
        var changed = false;
        for i in db.symbols.len {
            guard db.symbols[i].kind == SymKind.ConstSym else { continue; }
            let fl = db.symbols[i].sym_flags;
            guard (fl & SYM_FLAG_CONST_DONE) != 0 && (fl & SYM_FLAG_CONST_LEFT) == 0 && (fl & SYM_FLAG_CONST_DEFER) != 0 else { continue; }
            stack.clear();
            let named_bad, _ = const_problem(db, i as i32, st.debug_mode, stack, why);
            if named_bad || ((fl & SYM_FLAG_CONST_CALL) != 0 && call_const_problem(db, st, i as i32, why, true, 0)) {
                db.symbols[i].sym_flags = fl | SYM_FLAG_CONST_LEFT;
                changed = true;
            }
        }
        if !changed { break; }
        any = true;
    }
    return any;
}

// Before the callee closure: the functions the call constants of the files
// translated call, which the module declares whether or not a function
// uses them (declare_target_decls).
fn select_target_const_callees(db: const CompilerDb&, st: AnalysisState&) {
    for i in db.symbols.len {
        guard db.symbols[i].kind == SymKind.ConstSym && const_is_deferred(db, i as i32) else { continue; }
        let decl = db.symbols[i].decl_node;
        guard decl >= 0 && decl < db.nodes.len else { continue; }
        let fid = db.nodes[decl].span.file_id;
        guard fid >= 0 && fid < db.files.len && db.files[fid].is_target else { continue; }
        select_init_callees(db, st, const_rhs(db, i as i32), 0);
    }
}

recursive fn select_init_callees(db: const CompilerDb&, st: AnalysisState&, node: i32, depth: i32) {
    guard node >= 0 && node < db.nodes.len && depth < 64 else { return; }
    let k = db.nodes[node].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        let p = find_plan_by_node(db, st, node);
        if p >= 0 && !st.plans[p].selected && !is_generic_template(db, st.plans[p].fn_node) {
            st.plans[p].selected = true;
            check_fn_header(db, st.plans[p], st.allow_io);
        }
    }
    let named = init_named_const(db, node);
    if named >= 0 && const_is_deferred(db, named) { select_init_callees(db, st, const_rhs(db, named), inc_i32(depth)); }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        select_init_callees(db, st, child, inc_i32(depth));
        child = db.nodes[child].next;
    }
}

// The functions a call constant's initializer calls, itself or through the
// constants it names, as callees of the function naming the constant `via`
// (callee_via): that function needs them written before the constant, and
// is skipped where call_const_problem refuses one (propagate_one_round).
recursive fn record_const_callees(db: const CompilerDb&, st: AnalysisState&, via: i32, node: i32, depth: i32) {
    guard node >= 0 && node < db.nodes.len && depth < 64 else { return; }
    let k = db.nodes[node].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        let p = find_plan_by_node(db, st, node);
        if p >= 0 {
            st.callees.push(p);
            st.callee_via.push(via);
        }
    }
    let named = init_named_const(db, node);
    if named >= 0 && const_is_deferred(db, named) { record_const_callees(db, st, via, const_rhs(db, named), inc_i32(depth)); }
    var child = db.nodes[node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        record_const_callees(db, st, via, child, inc_i32(depth));
        child = db.nodes[child].next;
    }
}

// The names in a match pattern that may be constants (goose_spec.md §8.1):
// each item of a list, a variant or a constant (`-LIMIT` too), both bounds
// of a range.
recursive fn collect_pat_names(db: const CompilerDb&, pat_id: i32, out: Span[>..]&) {
    guard pat_id >= 0 && pat_id < db.nodes.len else { return; }
    let pk = db.nodes[pat_id].kind;
    if pk == AstKind.PatVariant && db.nodes[pat_id].aux_span.len == 0 {
        out.push(db.nodes[pat_id].span);
        return;
    }
    guard pk == AstKind.PatOr || pk == AstKind.PatRange else { return; }
    var child = db.nodes[pat_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if pk == AstKind.PatOr { collect_pat_names(db, child, out); }
        else { out.push(db.nodes[child].span); }
        child = db.nodes[child].next;
    }
}

// A pattern name without its sign, or "" for a literal or `_`.
fn pat_const_name(raw: const u8[:]) -> const u8[:] {
    var p = trim_ascii_ws(raw);
    if p.len > 1 && p[0] == '-' { p = trim_ascii_ws(p[1..]); }
    guard p.len > 0 && p != "_" && p[0] != '\'' && (p[0] < '0' || p[0] > '9') else { return ""; }
    return p;
}

fn record_match_arm_consts(db: const CompilerDb&, st: AnalysisState&, arm_id: i32) {
    guard db.nodes[arm_id].extra_count > 0 else { return; }
    var names: Span[>..] = [];
    collect_pat_names(db, db.nodes[arm_id].extra_start, names);
    for sp in names {
        let p = pat_const_name(text_of(db, sp));
        if p.len > 0 { record_ident_const(db, st, sp.file_id, p); }
    }
}

fn is_const_name(p: const u8[:]) -> bool {
    for b in p {
        let ok = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == ':';
        if !ok { return false; }
    }
    return p.len > 0;
}

// Over an integer, the names in a match pattern are constants (goose_spec.md
// §8.1). One that nothing resolves, a constant of a module that was not
// loaded, say, skips the function, as it does in an expression.
fn check_match_arm_consts(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, arm_id: i32) -> bool {
    record_match_arm_consts(db, st, arm_id);
    let m = db.nodes[arm_id].parent;
    let scrut = if m >= 0 && m < db.nodes.len { db.nodes[m].first } else { -1 };
    guard !plan.is_mono && db.nodes[arm_id].extra_count > 0 && scrut >= 0 && scrut < db.nodes.len else { return true; }
    guard is_int_or_lit(db.nodes[scrut].ty_kind) else { return true; }
    var names: Span[>..] = [];
    collect_pat_names(db, db.nodes[arm_id].extra_start, names);
    for sp in names {
        let p = pat_const_name(text_of(db, sp));
        if !is_const_name(p) || find_symbol_in_file(db, sp.file_id, p) >= 0 { continue; }
        if slice_find(p, "::") >= 0 { mark_skip_callee(plan, "unresolved qualified symbol ", p, sp); }
        else { mark_skip_callee(plan, "unknown identifier ", p, sp); }
        return false;
    }
    return true;
}

recursive fn collect_expr_consts(db: const CompilerDb&, st: AnalysisState&, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident {
        record_ident_const(db, st, db.nodes[node_id].span.file_id, text_of(db, db.nodes[node_id].span));
    } else if k == AstKind.FieldExpr && is_enum_or_variant_ty(db.nodes[node_id].ty_kind) {
        record_used_type(db, st, TypeDesc { kind: db.nodes[node_id].ty_kind, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    } else if k == AstKind.StructLit && db.nodes[node_id].ty_sym >= 0 {
        record_used_type(db, st, TypeDesc { kind: TyKind.Struct, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    } else if k == AstKind.MatchArm {
        record_match_arm_consts(db, st, node_id);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_expr_consts(db, st, child);
        child = db.nodes[child].next;
    }
}

fn find_used_const_idx(st: const AnalysisState&, sym_id: i32) -> i32 {
    for i in st.used_consts.len {
        if st.used_consts[i] == sym_id { return i as i32; }
    }
    return -1;
}

recursive fn collect_const_rhs_deps(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    vis:     u8[>..]&,
    sorted:  i32[>..]&,
    cyc:     bool&,
) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.Ident {
        let sym = find_symbol_in_file(db, db.nodes[node_id].span.file_id, trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
        let idx = find_used_const_idx(st, sym);
        if idx >= 0 {
            if vis[idx] == 1 { cyc = true; return; }
            if vis[idx] == 0 { dfs_const_topo(db, st, idx, vis, sorted, cyc); }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_const_rhs_deps(db, st, child, vis, sorted, cyc);
        child = db.nodes[child].next;
    }
}

recursive fn dfs_const_topo(
    db:     const CompilerDb&,
    st:     const AnalysisState&,
    idx:    i32,
    vis:    u8[>..]&,
    sorted: i32[>..]&,
    cyc:    bool&,
) {
    guard idx >= 0 && idx < st.used_consts.len else { return; }
    if vis[idx] == 1 { cyc = true; return; }
    if vis[idx] == 2 { return; }
    vis[idx] = 1;
    let sym_id = st.used_consts[idx];
    let decl_n = db.symbols[sym_id].decl_node;
    if decl_n >= 0 && decl_n < db.nodes.len {
        collect_const_rhs_deps(db, st, db.nodes[decl_n].first, vis, sorted, cyc);
    }
    vis[idx] = 2;
    sorted.push(sym_id);
}

fn close_and_sort_consts(db: const CompilerDb&, st: AnalysisState&) -> bool {
    for ti in st.used_types.len {
        let sym_id = st.used_types[ti];
        if db.symbols[sym_id].kind != SymKind.StructSym { continue; }
        let snode = db.symbols[sym_id].decl_node;
        guard snode >= 0 && snode < db.nodes.len else { continue; }
        var f = db.nodes[snode].first;
        for step in db.nodes.len {
            guard f >= 0 && f < db.nodes.len else { break; }
            if db.nodes[f].kind == AstKind.FieldDecl && default_in_structure(db, db.nodes[f].first, 0) {
                collect_expr_consts(db, st, db.nodes[f].first);
            }
            f = db.nodes[f].next;
        }
    }
    let max_rounds = inc_i32(db.symbols.len as i32);
    for round in max_rounds {
        let before = st.used_consts.len;
        for ci in before {
            let sym_id = st.used_consts[ci];
            let decl_n = db.symbols[sym_id].decl_node;
            if decl_n >= 0 && decl_n < db.nodes.len {
                collect_expr_consts(db, st, db.nodes[decl_n].first);
            }
        }
        if st.used_consts.len == before { break; }
    }
    var vis:    u8[>..]  = [];
    var sorted: i32[>..] = [];
    var has_cyc = false;
    for i in st.used_consts.len { vis.push(0); }
    for i in st.used_consts.len {
        if vis[i] == 0 {
            dfs_const_topo(db, st, i as i32, vis, sorted, has_cyc);
        }
    }
    st.used_consts.clear();
    for i in sorted.len { st.used_consts.push(sorted[i]); }
    return !has_cyc;
}

// The identifier at the root of a place, the variable a write to it lands
// on: `x` of `x`, `x.f`, `x[i]` and `x.f[i].g`; -1 for any other expression.
recursive fn place_root(db: const CompilerDb&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { return node_id; }
    if k == AstKind.FieldExpr || k == AstKind.IndexExpr { return place_root(db, db.nodes[node_id].first); }
    return -1;
}

// The variable an argument given to a mutable parameter writes: the root
// of its place (place_root), or of the array a sub-slice is taken of
// (`buf` of `buf[lo..hi]`); -1 for another expression.
fn mut_arg_root(db: const CompilerDb&, arg: i32) -> i32 {
    guard arg >= 0 && arg < db.nodes.len else { return -1; }
    return place_root(db, if db.nodes[arg].kind == AstKind.SliceExpr { db.nodes[arg].first } else { arg });
}

// Whether a place (`s.a[i].b`) takes an element on the way.
recursive fn place_has_index(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.IndexExpr { return true; }
    return k == AstKind.FieldExpr && place_has_index(db, db.nodes[node_id].first);
}

// Whether an element assignment's array is reached through an element
// (`xs[i].ys[j] = v`): a place whose indexes are evaluated once, in order
// (emit/lean.goose, write_place_assign_stmt).
fn index_assign_base_has_index(db: const CompilerDb&, node_id: i32) -> bool {
    guard (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 else { return false; }
    let rhs = assign_rhs(db, node_id);
    return place_has_index(db, if rhs >= 0 { db.nodes[rhs].next } else { db.nodes[node_id].first });
}

// Whether each struct a place takes a field of is one hiss declares.
recursive fn place_structs_supported(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    let base = db.nodes[node_id].first;
    if k == AstKind.Ident { return true; }
    if k == AstKind.IndexExpr { return place_structs_supported(db, base); }
    guard k == AstKind.FieldExpr && base >= 0 else { return false; }
    let sym = db.nodes[base].ty_sym;
    return sym >= 0 && struct_is_supported(db, sym, 0) && place_structs_supported(db, base);
}

// The identifier at the root of a variable or field path, `x` of `x` and
// `x.f.g`; -1 for anything else (an element, a slice, a call's result).
recursive fn field_path_root(db: const CompilerDb&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { return node_id; }
    if k == AstKind.FieldExpr { return field_path_root(db, db.nodes[node_id].first); }
    return -1;
}

fn push_place_root(db: const CompilerDb&, node_id: i32, out: u8[..64][>..]&) {
    let r = place_root(db, node_id);
    if r >= 0 { push_unique_name64(out, trim_ascii_ws(text_of(db, db.nodes[r].span))); }
}

// The target of an assignment that starts at `start`, the targets separated
// by top-level commas (`x`, `x.f`, `x[i]`, `a, b`): its root variable
// (`x`), whether it is the whole variable (no `.` or `[`), and where the
// next target starts.
fn next_assign_target(lhs: const u8[:], start: i64) -> const u8[:], bool, i64 {
    var root_end: i64 = -1;
    var depth:    i32 = 0;
    for i in sub_i64(inc_i64(lhs.len), start) {
        let at = add_i64(start, i);
        let b: u8 = if at < lhs.len { lhs[at] } else { ',' };
        if depth == 0 && (b == '.' || b == '[') && root_end < 0 { root_end = at; }
        if b == '(' || b == '[' { depth = inc_i32(depth); }
        else if (b == ')' || b == ']') && depth > 0 { depth = dec_i32(depth); }
        else if b == ',' && depth == 0 {
            let end = if root_end >= 0 { root_end } else { at };
            return trim_ascii_ws(lhs[start..end]), root_end < 0, inc_i64(at);
        }
    }
    return "", false, inc_i64(lhs.len);
}

// The callee's first parameter, if the call passes mutable references; -1
// otherwise. Parameters and arguments then go pairwise from it and from the
// call's first child.
fn mut_ref_call_params(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len && st.plans[pidx].mut_ref_count > 0 else { return -1; }
    return db.nodes[st.plans[pidx].fn_node].first;
}

fn is_mut_ref_param_node(db: const CompilerDb&, p: i32) -> bool {
    let sp = db.nodes[p].aux_span;
    return is_mut_ref_param(parse_type_desc(db, text_of(db, sp), sp.file_id));
}

// Whether a call passes the variable `name` to a mutable reference parameter.
fn call_writes_through_mut_ref(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    var p = mut_ref_call_params(db, st, node_id);
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if is_mut_ref_param_node(db, p) {
            let r = mut_arg_root(db, a);
            if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name { return true; }
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return false;
}

fn push_mut_ref_arg_roots(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[..64][>..]&) {
    var p = mut_ref_call_params(db, st, node_id);
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let r = mut_arg_root(db, a);
        if is_mut_ref_param_node(db, p) && r >= 0 { push_unique_name64(out, trim_ascii_ws(text_of(db, db.nodes[r].span))); }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
}

// The name a `for &x` loop binds, or "" for another loop.
fn for_ref_binder(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    guard (db.nodes[node_id].flags & FOR_FLAG_REF) != 0 && db.nodes[node_id].extra_count > 0 else { return ""; }
    let b = db.nodes[node_id].extra_start;
    guard b >= 0 && b < db.nodes.len else { return ""; }
    let n = trim_ascii_ws(text_of(db, db.nodes[b].span));
    return if n == "_" { "" } else { n };
}

// Which assignments subtree_writes_root counts.
const WRITES_NO_ASSIGN:  u8 = 0;  // none: only calls and loops write
const WRITES_INTO:       u8 = 1;  // into the variable: `s[i] = v`, `s.f = v`
const WRITES_ANY_ASSIGN: u8 = 2;  // and of the whole variable: `s = t`

// Whether a subtree writes the variable `name`: an assignment (as `assigns`
// says), a buffer method on it, a mutable reference argument, a `for &x`
// loop over it whose body writes `x`. Assigning a slice variable another
// slice (`s = s[1..]`) writes nothing through it.
recursive fn subtree_writes_root(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    name:    const u8[:],
    assigns: u8,
) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && name.len > 0 else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.AssignStmt && assigns != WRITES_NO_ASSIGN {
        let lhs = text_of(db, db.nodes[node_id].span);
        var at: i64 = 0;
        for step in inc_i64(lhs.len) {
            guard at <= lhs.len else { break; }
            let root, whole, next = next_assign_target(lhs, at);
            if root == name && (assigns == WRITES_ANY_ASSIGN || !whole) { return true; }
            at = next;
        }
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) {
        let r = place_root(db, db.nodes[node_id].first);
        if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name { return true; }
    }
    if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && call_writes_through_mut_ref(db, st, node_id, name) {
        return true;
    }
    if call_global_named(db, st, node_id, name, true) { return true; }
    if k == AstKind.ForStmt {
        let binder = for_ref_binder(db, node_id);
        let iter_n = db.nodes[node_id].first;
        let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
        if binder.len > 0 {
            let r = place_root(db, iter_n);
            if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == name && subtree_writes_root(db, st, body_n, binder, WRITES_ANY_ASSIGN) {
                return true;
            }
            // The body's `name` is the binder, not the variable.
            if binder == name { return subtree_writes_root(db, st, iter_n, name, assigns); }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_writes_root(db, st, child, name, assigns) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// The variables a subtree writes, by name (subtree_writes_root, rebinding
// included). A name written in one scope counts in every scope, so the list
// may hold more than is written.
recursive fn collect_written_names(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[..64][>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.AssignStmt {
        let lhs = text_of(db, db.nodes[node_id].span);
        var at: i64 = 0;
        for step in inc_i64(lhs.len) {
            guard at <= lhs.len else { break; }
            let root, _, next = next_assign_target(lhs, at);
            push_unique_name64(out, root);
            at = next;
        }
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) {
        push_place_root(db, db.nodes[node_id].first, out);
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        push_mut_ref_arg_roots(db, st, node_id, out);
        push_call_global_writes(db, st, node_id, out);
    }
    if k == AstKind.ForStmt {
        let binder = for_ref_binder(db, node_id);
        let iter_n = db.nodes[node_id].first;
        if binder.len > 0 && iter_n >= 0 && subtree_writes_root(db, st, db.nodes[iter_n].next, binder, WRITES_ANY_ASSIGN) {
            push_place_root(db, iter_n, out);
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_written_names(db, st, child, out);
        child = db.nodes[child].next;
    }
}

// Whether a `let`, `var`, loop binder or match binder in a subtree declares
// `name`. Lean refuses to shadow a variable bound `let mut`, which Goose
// allows, so hiss binds a variable `let mut` only if nothing in its scope
// declares its name again.
recursive fn subtree_declares_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_declares_name(db, node_id, name) { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_declares_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Whether a `let`, `var`, loop or match arm itself declares `name`.
fn node_declares_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.LetDecl {
        var rest = text_of(db, db.nodes[node_id].span);
        for step in inc_i64(rest.len) {
            let part, tail, has_comma = split_at_str(rest, ",");
            if trim_ascii_ws(part) == name { return true; }
            if !has_comma { break; }
            rest = tail;
        }
    }
    if k == AstKind.ForStmt {
        var b = db.nodes[node_id].extra_start;
        for bi in db.nodes[node_id].extra_count {
            guard b >= 0 && b < db.nodes.len else { break; }
            if trim_ascii_ws(text_of(db, db.nodes[b].span)) == name { return true; }
            b = db.nodes[b].next;
        }
    }
    if k == AstKind.MatchArm && db.nodes[node_id].extra_count > 0 {
        let pat = db.nodes[node_id].extra_start;
        if pat >= 0 && pat < db.nodes.len && db.nodes[pat].kind == AstKind.PatVariant {
            let bn = db.nodes[pat].first;
            if bn >= 0 && bn < db.nodes.len && trim_ascii_ws(text_of(db, db.nodes[bn].span)) == name { return true; }
        }
    }
    return false;
}

// Whether a statement after `node_id` in its block declares `name`, or
// anything within one.
fn later_declares_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    var cur = db.nodes[node_id].next;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if subtree_declares_name(db, cur, name) { return true; }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Evaluation order (goose_spec.md §2). Goose evaluates operands, arguments
// and fields left to right, and reads a by-value operand before the
// operands after it run. hiss writes a call that writes a variable (its
// mutable reference arguments) or a buffer method that does (`xs.pop()`)
// as statements before the one that holds it, so an operand before it
// would read what it wrote: the emitter binds such an operand to a
// temporary first (operand_read_before_write). A view (a slice, a
// reference, the array an index or slice reads) is read where it is used,
// after the operands that follow it, as hiss reads it, but keeps the
// length the array had: of an array whose length can change, or of a slice
// expression, which hiss copies, it skips the function
// (check_view_before_write).

// The variables written while `first` is evaluated and, with `chain`, the
// operands after it: what hiss binds before the statement holding them
// (collect_written_names).
fn collect_operand_writes(db: const CompilerDb&, st: const AnalysisState&, first: i32, chain: bool, out: u8[..64][>..]&) {
    var cur = first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        collect_written_names(db, st, cur, out);
        guard chain else { break; }
        cur = db.nodes[cur].next;
    }
}

// Whether an identifier reads a local hiss reads out of storage rooted at
// the variable `name` (plan_views): a read of it is a read of that.
fn view_reads_root(st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id < st.node_view.len && st.node_view[node_id] >= 0 else { return false; }
    return place_root_text(st.views[st.node_view[node_id]].base[..]) == name;
}

// Whether a subtree reads the variable `name` for its value: an
// identifier (a local read out of `name`'s storage too, view_reads_root),
// but not one passed to a mutable reference parameter, whose call hiss
// writes before the value is used.
recursive fn subtree_reads_name(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { return trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name || view_reads_root(st, node_id, name); }
    if call_global_named(db, st, node_id, name, false) { return true; }
    var p = if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { mut_ref_call_params(db, st, node_id) } else { -1 };
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let in_param = p >= 0 && db.nodes[p].kind == AstKind.ParamDecl;
        let by_ref = in_param && db.nodes[child].kind == AstKind.Ident && is_mut_ref_param_node(db, p);
        if !by_ref && subtree_reads_name(db, st, child, name) { return true; }
        p = if in_param { db.nodes[p].next } else { -1 };
        child = db.nodes[child].next;
    }
    return false;
}

// Whether `node_id`, evaluated before `later` (and, with `chain`, the
// operands after it), reads a variable one of them writes.
fn operand_read_before_write(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, later: i32, chain: bool) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && later >= 0 && later < db.nodes.len else { return false; }
    var names: u8[..64][>..] = [];
    collect_operand_writes(db, st, later, chain, names);
    for n in names {
        if subtree_reads_name(db, st, node_id, n[..]) { return true; }
    }
    return false;
}

// Whether evaluating `node_id` writes the variable `name`.
fn operand_writes_name(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    var names: u8[..64][>..] = [];
    collect_operand_writes(db, st, node_id, false, names);
    return str_in_list(names, name);
}

// Whether a destination of type `td` views its value instead of taking a
// copy: a reference or a slice (goose_spec.md §4.1, §7.2).
fn dest_is_view(td: TypeDesc) -> bool {
    return td.is_ref || td.array_kind == ArrayKind.Slice;
}

// Whether a destination of type `td` is a slice, a view that keeps the
// length its array had (goose_spec.md §3.10); a reference to a whole array
// sees it grow (§5.1).
fn dest_is_slice(td: TypeDesc) -> bool {
    return td.array_kind == ArrayKind.Slice && !td.is_ref;
}

// The type of the parameter that a call's `i`-th argument (the receiver of
// `x.f(a)` is the first) binds; Unknown for a builtin's.
fn call_param_desc(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, i: i32) -> TypeDesc {
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return unknown_ty(); }
    var p = db.nodes[st.plans[pidx].fn_node].first;
    var at: i32 = 0;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if at == i {
            let sp = db.nodes[p].aux_span;
            return parse_type_desc(db, text_of(db, sp), sp.file_id);
        }
        at = inc_i32(at);
        p = db.nodes[p].next;
    }
    return unknown_ty();
}

// Whether a call's argument `arg` is the array a buffer method (`push`,
// `append`, `pop`...) works on: its destination, which Goose resolves
// first and writes last (goose_spec.md §2), as hiss does.
fn is_buf_method_recv(db: const CompilerDb&, node_id: i32, arg: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.UfcsCallExpr && db.nodes[node_id].first == arg else { return false; }
    return is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
}

// Whether a call's `i`-th argument `arg` is no copy of what it names: bound
// to a reference or slice parameter, an array a builtin reads, or a buffer
// method's array.
fn call_arg_is_view(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, arg: i32, i: i32) -> bool {
    if is_buf_method_recv(db, node_id, arg) { return true; }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return is_slice_or_buf_ty(db.nodes[arg].ty_kind); }
    return dest_is_view(call_param_desc(db, st, node_id, i));
}

// Whether a call's `i`-th argument `arg` is a slice of what it names:
// bound to a slice parameter, or an array a builtin reads (not a buffer
// method's array).
fn call_arg_is_slice(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, arg: i32, i: i32) -> bool {
    if is_buf_method_recv(db, node_id, arg) { return false; }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return is_slice_or_buf_ty(db.nodes[arg].ty_kind); }
    return dest_is_slice(call_param_desc(db, st, node_id, i));
}

// The declared type of the field that a struct literal's field `f` writes.
fn lit_field_desc(db: const CompilerDb&, lit: i32, f: i32) -> TypeDesc {
    let decl = struct_lit_decl(db, lit);
    guard decl >= 0 else { return unknown_ty(); }
    let fname = trim_ascii_ws(text_of(db, db.nodes[f].span));
    var d = db.nodes[decl].first;
    for step in db.nodes.len {
        guard d >= 0 && d < db.nodes.len else { break; }
        if db.nodes[d].kind == AstKind.FieldDecl && trim_ascii_ws(text_of(db, db.nodes[d].span)) == fname {
            let sp = db.nodes[d].aux_span;
            return parse_type_desc(db, text_of(db, sp), sp.file_id);
        }
        d = db.nodes[d].next;
    }
    return unknown_ty();
}

// The declared type of a function's `i`-th result.
fn fn_result_desc(db: const CompilerDb&, fn_node: i32, i: i32) -> TypeDesc {
    guard fn_node >= 0 && fn_node < db.nodes.len else { return unknown_ty(); }
    let sp = db.nodes[fn_node].aux_span;
    var rest = trim_ascii_ws(text_of(db, sp));
    for at in inc_i32(i) {
        guard rest.len > 0 else { break; }
        let part, tail, has_comma = split_top_type_comma(rest);
        if at == i { return parse_type_desc(db, part, sp.file_id); }
        guard has_comma else { break; }
        rest = tail;
    }
    return unknown_ty();
}

// The function a node is in.
fn enclosing_fn(db: const CompilerDb&, node_id: i32) -> i32 {
    var cur = node_id;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { return -1; }
        if db.nodes[cur].kind == AstKind.FnDecl { return cur; }
        cur = db.nodes[cur].parent;
    }
    return -1;
}

// Whether a view of an operand keeps its elements where hiss reads them:
// a variable, field or element (not a slice expression, whose elements
// hiss copies) of a fixed array or a slice, whose length never changes
// (goose_spec.md §3.3), or of a value that is no array.
fn view_keeps_length(db: const CompilerDb&, node_id: i32) -> bool {
    guard db.nodes[node_id].kind != AstKind.SliceExpr else { return false; }
    guard is_slice_or_buf_ty(db.nodes[node_id].ty_kind) else { return true; }
    let ak = db.nodes[node_id].array_kind;
    return ak == ArrayKind.Fixed || ak == ArrayKind.Slice;
}

// An operand `node_id`, a slice (`is_slice`) evaluated before `later`
// (and, with `chain`, the operands after it), of an array one of them
// writes, which hiss cannot give as Goose does (view_keeps_length): Goose
// keeps the length the array had (goose_spec.md §2, §3.10), and the
// elements of a slice expression as they are when it is used. Skips the
// function.
fn check_view_before_write(
    db:       const CompilerDb&,
    st:       const AnalysisState&,
    plan:     FnPlan&,
    node_id:  i32,
    later:    i32,
    chain:    bool,
    is_slice: bool,
) -> bool {
    guard is_slice && node_id >= 0 && node_id < db.nodes.len && later >= 0 && !view_keeps_length(db, node_id) else { return true; }
    let base = if db.nodes[node_id].kind == AstKind.SliceExpr { db.nodes[node_id].first } else { node_id };
    let r = place_root(db, base);
    guard r >= 0 else { return true; }
    let root = trim_ascii_ws(text_of(db, db.nodes[r].span));
    var names: u8[..64][>..] = [];
    collect_operand_writes(db, st, later, chain, names);
    guard str_in_list(names, root) else { return true; }
    mark_skip_callee(plan, "view of an array before an operand that writes it: ", root, db.nodes[node_id].span);
    return false;
}

// Whether `child`, the `i`-th operand of a call, a literal or a `return`,
// is a slice of what it names: an argument bound to a slice
// (call_arg_is_slice), a literal's slice field, a slice result, a slice
// expression an array literal holds.
fn listed_operand_is_slice(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, child: i32, i: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.StructLit {
        return db.nodes[child].kind == AstKind.FieldDecl && dest_is_slice(lit_field_desc(db, node_id, child));
    }
    if k == AstKind.ReturnStmt { return dest_is_slice(fn_result_desc(db, enclosing_fn(db, node_id), i)); }
    if k == AstKind.ArrayLit { return db.nodes[child].kind == AstKind.SliceExpr; }
    return call_arg_is_slice(db, st, node_id, child, i);
}

// The operands of a call, a literal or a `return`, in order
// (check_view_before_write); a struct literal's field holds its value.
fn check_listed_views(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let is_lit = db.nodes[node_id].kind == AstKind.StructLit;
    var c = db.nodes[node_id].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        let v = if is_lit { db.nodes[c].first } else { c };
        let sl = listed_operand_is_slice(db, st, node_id, c, i);
        guard check_view_before_write(db, st, plan, v, db.nodes[c].next, true, sl) else { return false; }
        i = inc_i32(i);
        c = db.nodes[c].next;
    }
    return true;
}

// The slices among a node's operands that a later operand writes
// (check_view_before_write): the arguments a call binds to a slice, a
// literal's slice fields, a slice result, an array operand of an operator,
// the array an index or slice reads, and the array an element assignment
// writes into, which Goose resolves before the right-hand side.
fn check_operand_views(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr || k == AstKind.StructLit || k == AstKind.ReturnStmt
        || k == AstKind.ArrayLit {
        return check_listed_views(db, st, plan, node_id);
    }
    let c0 = db.nodes[node_id].first;
    guard c0 >= 0 else { return true; }
    let op = db.nodes[node_id].op_tok;
    if k == AstKind.BinaryExpr && op != TOK_ANDAND && op != TOK_OROR {
        return check_view_before_write(db, st, plan, c0, db.nodes[c0].next, false, is_slice_or_buf_ty(db.nodes[c0].ty_kind));
    }
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr {
        return check_view_before_write(db, st, plan, c0, db.nodes[c0].next, true, true);
    }
    if k == AstKind.AssignStmt && (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 {
        // The right-hand side is the first child; the array and the index
        // follow. `a[i]++` has none.
        let rhs = assign_rhs(db, node_id);
        guard rhs >= 0 else { return true; }
        let base = db.nodes[rhs].next;
        guard db.nodes[node_id].op_tok != TOK_ASSIGN || place_has_index(db, base) else { return check_view_before_write(db, st, plan, base, rhs, false, true); }
        return check_view_before_write(db, st, plan, base, rhs, false, true) && check_place_views(db, st, plan, base, rhs);
    }
    if k == AstKind.AssignStmt && (db.nodes[node_id].flags & ASSIGN_FLAG_PATH) != 0 {
        let rhs = assign_rhs(db, node_id);
        return rhs < 0 || check_place_views(db, st, plan, assign_path_place(db, node_id), rhs);
    }
    return true;
}

// check_view_before_write for each array a place takes an element of
// (`xs[i].ys[j]`), which Goose resolves before the right-hand side `rhs`.
recursive fn check_place_views(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32, rhs: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return true; }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.FieldExpr || k == AstKind.IndexExpr else { return true; }
    let base = db.nodes[node_id].first;
    if k == AstKind.IndexExpr && !check_view_before_write(db, st, plan, base, rhs, false, true) { return false; }
    return check_place_views(db, st, plan, base, rhs);
}

// Limited arrays (goose_spec.md §4.2, §4.4, §5.3). A `T[..k]` built or
// assigned from an array of another kind takes its elements, and aborts
// past its capacity: hiss holds it as an `Array`, so it checks such a value
// with Hiss.toBounded where its length may exceed `k` (bounded_fit_cap).
// A `T[..]` takes its capacity from the value it is built from, which its
// type does not give: assigning one skips the function.

// The most elements a value can have, where its form or type says: an
// array literal's count, a string literal's length (escapes counted in
// full), a fixed array's length, a limited array's capacity; -1 where
// nothing does.
fn value_max_len(db: const CompilerDb&, node_id: i32) -> i64 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    let ak = db.nodes[node_id].array_kind;
    let n = db.nodes[node_id].arr_len;
    if (ak == ArrayKind.Fixed || ak == ArrayKind.StaticCap || k == AstKind.StringLit) && n >= 0 { return n; }
    if k == AstKind.ArrayLit && (db.nodes[node_id].flags & ARRAY_LIT_FLAG_REPEAT) == 0 {
        return count_call_args(db, node_id);
    }
    if k == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == "[]" { return 0; }
    return -1;
}

// The capacity `k` a value must fit at a destination of type `td`, a
// limited array `T[..k]`, where the value may be longer (value_max_len);
// -1 for another destination, or a value that fits.
fn bounded_fit_cap(db: const CompilerDb&, td: TypeDesc, val: i32) -> i32 {
    guard td.array_kind == ArrayKind.StaticCap && td.static_len >= 0 else { return -1; }
    let n = value_max_len(db, val);
    return if n >= 0 && n <= td.static_len { -1 } else { td.static_len };
}

// The capacity a `let` or `var`'s value must fit, of the type it is
// written with (bounded_fit_cap).
fn let_fit_cap(db: const CompilerDb&, node_id: i32) -> i32 {
    let sp = db.nodes[node_id].aux_span;
    let ann = trim_ascii_ws(text_of(db, sp));
    guard ann.len > 0 && slice_find(text_of(db, db.nodes[node_id].span), ",") < 0 else { return -1; }
    return bounded_fit_cap(db, parse_type_desc(db, ann, sp.file_id), db.nodes[node_id].first);
}

// The capacity a whole assignment's value must fit, of the variable or
// field it assigns (bounded_fit_cap; the type checker records the
// destination's array kind and length on the assignment).
fn assign_fit_cap(db: const CompilerDb&, node_id: i32) -> i32 {
    guard db.nodes[node_id].op_tok == TOK_ASSIGN && (db.nodes[node_id].flags & (ASSIGN_FLAG_INDEX | ASSIGN_FLAG_MULTI)) == 0 else { return -1; }
    let td = TypeDesc { array_kind: db.nodes[node_id].array_kind, static_len: db.nodes[node_id].arr_len, .. };
    return bounded_fit_cap(db, td, db.nodes[node_id].first);
}

// The declared type of the variable `name` of a function, a parameter or a
// `let`/`var` (the first of that name).
fn decl_type_by_name(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> TypeDesc {
    var cur = fn_node;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == name {
            let sp = db.nodes[cur].aux_span;
            return parse_type_desc(db, text_of(db, sp), sp.file_id);
        }
        cur = advance_preorder(db, fn_node, cur);
    }
    return unknown_ty();
}

// A limited array an assignment writes as a whole that hiss cannot check:
// a `T[..]`, whose capacity is the length of the value it was built from,
// or one of several targets (`b, ok = f()`). Marks the skip.
fn check_limited_assign(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    guard db.nodes[node_id].op_tok == TOK_ASSIGN && (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) == 0 else { return true; }
    let sp = db.nodes[node_id].span;
    if db.nodes[node_id].array_kind == ArrayKind.Bounded {
        mark_skip_callee(plan, "assignment to a limited array of unknown capacity: ", trim_ascii_ws(text_of(db, sp)), sp);
        return false;
    }
    let lhs = text_of(db, sp);
    guard slice_find(lhs, ",") >= 0 else { return true; }
    var at: i64 = 0;
    for step in inc_i64(lhs.len) {
        guard at <= lhs.len else { break; }
        let root, whole, next = next_assign_target(lhs, at);
        if whole && is_bounded_arr_kind(decl_type_by_name(db, plan.fn_node, root).array_kind) {
            mark_skip_callee(plan, "several results assigned to a limited array: ", root, sp);
            return false;
        }
        at = next;
    }
    return true;
}

// The capacity a call's `i`-th argument must fit, bound by value to a
// limited array parameter (bounded_fit_cap).
fn call_arg_fit_cap(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, arg: i32, i: i32) -> i32 {
    let td = call_param_desc(db, st, node_id, i);
    return if td.is_ref { -1 } else { bounded_fit_cap(db, td, arg) };
}

fn call_needs_fit(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    var a = db.nodes[node_id].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        if call_arg_fit_cap(db, st, node_id, a, i) >= 0 { return true; }
        i = inc_i32(i);
        a = db.nodes[a].next;
    }
    return false;
}

// The capacity a struct literal's field `f` must fit (bounded_fit_cap).
fn lit_field_fit_cap(db: const CompilerDb&, lit: i32, f: i32) -> i32 {
    return bounded_fit_cap(db, lit_field_desc(db, lit, f), db.nodes[f].first);
}

fn lit_needs_fit(db: const CompilerDb&, lit: i32) -> bool {
    var f = db.nodes[lit].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && lit_field_fit_cap(db, lit, f) >= 0 { return true; }
        f = db.nodes[f].next;
    }
    return false;
}

// The capacity a function's `i`-th result `val` must fit (bounded_fit_cap).
fn result_fit_cap(db: const CompilerDb&, fn_node: i32, i: i32, val: i32) -> i32 {
    return bounded_fit_cap(db, fn_result_desc(db, fn_node, i), val);
}

fn return_needs_fit(db: const CompilerDb&, node_id: i32) -> bool {
    let fn_n = enclosing_fn(db, node_id);
    var v = db.nodes[node_id].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        if result_fit_cap(db, fn_n, i, v) >= 0 { return true; }
        i = inc_i32(i);
        v = db.nodes[v].next;
    }
    return false;
}

// Whether a value a function with one result gives by its last statement
// (an expression there, or the last statement of a block, or of a branch of
// an `if` or `match`, there) must fit a limited array result.
recursive fn tail_needs_fit(db: const CompilerDb&, fn_node: i32, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Block || k == AstKind.BlockExpr || k == AstKind.MatchStmt {
        var c = db.nodes[node_id].first;
        var last: i32 = -1;
        for step in db.nodes.len {
            guard c >= 0 && c < db.nodes.len else { break; }
            if k == AstKind.MatchStmt && db.nodes[c].kind == AstKind.MatchArm && tail_needs_fit(db, fn_node, db.nodes[c].first) {
                return true;
            }
            last = c;
            c = db.nodes[c].next;
        }
        return k != AstKind.MatchStmt && tail_needs_fit(db, fn_node, last);
    }
    if k == AstKind.IfStmt {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        return tail_needs_fit(db, fn_node, then_n) || tail_needs_fit(db, fn_node, else_n);
    }
    guard !is_stmt_only_kind(k) else { return false; }
    return result_fit_cap(db, fn_node, 0, node_id) >= 0;
}

// Whether values of a struct are of variable size (goose_spec.md §3.8,
// §4.1): a field is a growable or variable-size array, a reference, or
// such a struct. A slice is a fixed-size view: a struct holding one is
// copied.
recursive fn struct_is_nonfixed(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            let ak = ftd.array_kind;
            if ftd.is_ref || ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink || ak == ArrayKind.Var {
                return true;
            }
            if ftd.kind == TyKind.Struct && struct_is_nonfixed(db, ftd.sym_id, inc_i32(depth)) { return true; }
        }
        f = db.nodes[f].next;
    }
    return false;
}

// A variable-size value (goose_spec.md §4.1): a growable or variable-size
// array, or a struct holding one.
fn node_is_nonfixed(db: const CompilerDb&, node_id: i32) -> bool {
    let ak = db.nodes[node_id].array_kind;
    if ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink || ak == ArrayKind.Var { return true; }
    let tk = db.nodes[node_id].ty_kind;
    if tk == TyKind.GrowVec || tk == TyKind.GrowShrinkVec { return true; }
    return tk == TyKind.Struct && struct_is_nonfixed(db, db.nodes[node_id].ty_sym, 0);
}

// Whether a statement after `node_id` in its block, or anything within one,
// writes the variable `name`.
fn later_writes_root(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, name: const u8[:]) -> bool {
    var cur = db.nodes[node_id].next;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if subtree_writes_root(db, st, cur, name, WRITES_ANY_ASSIGN) { return true; }
        cur = db.nodes[cur].next;
    }
    return false;
}

// Whether a statement after the reference binding `node_id` writes the
// storage it names: the variable at the root of the place it binds (`c`,
// `p` of `p.x`, `xs` of `xs[i]`), or any variable read by a construct that
// chooses the place (`if b { x } else { y }`).
fn later_writes_referent(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, target: i32) -> bool {
    let root = place_root(db, target);
    if root >= 0 { return later_writes_root(db, st, node_id, trim_ascii_ws(text_of(db, db.nodes[root].span))); }
    var cur = target;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.Ident && later_writes_root(db, st, node_id, trim_ascii_ws(text_of(db, db.nodes[cur].span))) {
            return true;
        }
        cur = advance_preorder(db, target, cur);
    }
    return false;
}

// A `let` or `var` that names another variable's storage (goose_spec.md
// §4.1), which hiss writes as a copy:
// - a view: a slice of an array, a copy of a slice variable or field, or a
//   whole array bound to a variable of a slice type (`let s: u8[:] = buf`,
//   §3.10); a write into its elements reaches the array (assigning it
//   another slice does not). An element assigned through a slice
//   expression's binding is refused already, as a field or index
//   assignment (sema/types.goose).
// - a reference (§3.8): taken with `&`, bound to a variable of a reference
//   type (`let r: const i64& = c`), or a variable-size variable, field or
//   element bound without a written type. Every write through it reaches
//   the storage it names, and every write to that storage while it is
//   live reaches it: the copy would keep the value it was bound to.
fn check_reference_binding(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let rhs = db.nodes[node_id].first;
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    guard rhs >= 0 && rhs < db.nodes.len && slice_find(name, ",") < 0 else { return true; }
    let rk = db.nodes[rhs].kind;
    let is_place = rk == AstKind.Ident || rk == AstKind.FieldExpr || rk == AstKind.IndexExpr;
    let slice_ty = db.nodes[rhs].array_kind == ArrayKind.Slice || db.nodes[node_id].array_kind == ArrayKind.Slice;
    let is_slice_copy = is_place && slice_ty;
    let is_addr = rk == AstKind.UnaryExpr && db.nodes[rhs].op_tok == TOK_AMP;
    let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    let ann_ref = ann.len > 0 && parse_type_desc(db, ann, db.nodes[node_id].aux_span.file_id).is_ref;
    let is_ref = is_addr || ann_ref || (ann.len == 0 && is_place && node_is_nonfixed(db, rhs));
    let assigns = if is_ref { WRITES_ANY_ASSIGN } else if is_slice_copy { WRITES_INTO } else { WRITES_NO_ASSIGN };
    guard is_ref || is_slice_copy || rk == AstKind.SliceExpr else { return true; }
    if subtree_writes_root(db, st, plan.body_node, name, assigns) {
        mark_skip_callee(plan, "write through reference binding ", name, db.nodes[node_id].span);
        return false;
    }
    let target = if is_addr { db.nodes[rhs].first } else { rhs };
    // A local plan_views reads out of its storage where that is written
    // (#26's views) is no copy, and one plan_views refuses skips the
    // function with its reason: only a reference written as a copy is
    // skipped here.
    let planned = node_id < st.node_view.len && st.node_view[node_id] >= 0;
    guard is_ref && !planned && !plan.views_refused && later_writes_referent(db, st, node_id, target) else { return true; }
    mark_skip_callee(plan, "write to the referent of reference binding ", name, db.nodes[node_id].span);
    return false;
}

// A `for &x` loop whose body writes `x` writes the element back; that needs
// a variable or field path to iterate, not an element, a slice or a call's
// result.
fn check_for_ref_target(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let binder = for_ref_binder(db, node_id);
    guard binder.len > 0 && (db.nodes[node_id].flags & FOR_FLAG_ELEM) != 0 else { return true; }
    let iter_n = db.nodes[node_id].first;
    let body_n = if iter_n >= 0 { db.nodes[iter_n].next } else { -1 };
    guard field_path_root(db, iter_n) < 0 && subtree_writes_root(db, st, body_n, binder, WRITES_ANY_ASSIGN) else { return true; }
    mark_skip_callee(plan, "write through for &x binder over a value that is not a variable: ", binder, db.nodes[node_id].span);
    return false;
}

// Places (goose_spec.md §9.2): a variable, a field path, an element, as
// text (`xs`, `p.a`, `xs[`, the index left out), and whether a write to one
// may reach another's storage.

// Whether the place `p` is `prefix` or lies in it: `p.a` and `xs[` lie in
// `p` and `xs`.
fn path_has_prefix(p: const u8[:], prefix: const u8[:]) -> bool {
    guard prefix.len > 0 && p.len >= prefix.len && p[..prefix.len] == prefix else { return false; }
    return p.len == prefix.len || p[prefix.len] == '.' || p[prefix.len] == '[';
}

// Whether two places may share storage: one lies in the other.
fn places_overlap(a: const u8[:], b: const u8[:]) -> bool {
    return path_has_prefix(a, b) || path_has_prefix(b, a);
}

// Appends the place an expression names, a variable, a field path, or an
// element of one (`xs[`, and `xs[` for `xs[i].f`); false for any other
// expression.
recursive fn append_place_text(db: const CompilerDb&, node_id: i32, out: u8[>..]&) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident {
        out.append(trim_ascii_ws(text_of(db, db.nodes[node_id].span)));
        return true;
    }
    guard k == AstKind.FieldExpr || k == AstKind.IndexExpr else { return false; }
    guard append_place_text(db, db.nodes[node_id].first, out) else { return false; }
    guard out.len == 0 || out[dec_i64(out.len)] != '[' else { return true; }
    if k == AstKind.IndexExpr {
        out.append("[");
    } else {
        out.append(".");
        out.append(trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span)));
    }
    return true;
}

// The place of the assignment target at `start` in `lhs` (an element up to
// its `[`), and where the next target starts (next_assign_target).
fn next_assign_place(lhs: const u8[:], start: i64) -> const u8[:], i64 {
    var depth: i32 = 0;
    for i in sub_i64(inc_i64(lhs.len), start) {
        let at = add_i64(start, i);
        let b: u8 = if at < lhs.len { lhs[at] } else { ',' };
        if b == '(' || b == '[' { depth = inc_i32(depth); }
        else if (b == ')' || b == ']') && depth > 0 { depth = dec_i32(depth); }
        else if b == ',' && depth == 0 {
            let t = trim_ascii_ws(lhs[start..at]);
            let open = slice_find(t, "[");
            return if open >= 0 { t[..inc_i64(open)] } else { t }, inc_i64(at);
        }
    }
    return "", inc_i64(lhs.len);
}

// What subtree_writes_place looks for: a write into a place, one that may
// change the length of the array there, one that may shorten it, or one
// that may change the elements it holds (not growing or shrinking it: what
// a view of it covers, a resizable array keeps while the view is live,
// goose_spec.md §5.1, §5.2).
const PLACE_WRITES:   u8 = 0;
const PLACE_RESIZES:  u8 = 1;
const PLACE_SHRINKS:  u8 = 2;
const PLACE_ELEMENTS: u8 = 3;

// Whether a mode looks for a change of length.
fn is_resize_mode(mode: u8) -> bool {
    return mode == PLACE_RESIZES || mode == PLACE_SHRINKS;
}

// Whether writing the place `w` writes into `path` (places_overlap), or,
// for a change of length (`mode`), may change the length of the array at
// `path`: `w` is the array or holds it, and is no element.
fn write_reaches_place(w: const u8[:], path: const u8[:], mode: u8) -> bool {
    return if is_resize_mode(mode) { path_has_prefix(path, w) } else { places_overlap(w, path) };
}

// Whether an assignment writes into `path` (write_reaches_place).
fn assign_writes_place(db: const CompilerDb&, node_id: i32, path: const u8[:], mode: u8) -> bool {
    let lhs = text_of(db, db.nodes[node_id].span);
    var at: i64 = 0;
    for step in inc_i64(lhs.len) {
        guard at <= lhs.len else { break; }
        let t, next = next_assign_place(lhs, at);
        if t.len > 0 && write_reaches_place(t, path, mode) { return true; }
        at = next;
    }
    return false;
}

// Whether a buffer method writes into `path`; for a change of length
// (`mode`), one that may change it (any but `move_from`) or shorten it
// (nor `push` or `append`); for its elements, `move_from`. Growing an array
// writes none of the elements it held, nor a place in one.
fn buf_method_writes_place(db: const CompilerDb&, node_id: i32, path: const u8[:], mode: u8) -> bool {
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let grows = name == "push" || name == "append";
    guard is_buf_ufcs_name(name) && (!is_resize_mode(mode) || name != "move_from") && !(mode == PLACE_SHRINKS && grows) else { return false; }
    guard mode != PLACE_ELEMENTS || name == "move_from" else { return false; }
    var r: u8[>..] = [];
    guard append_place_text(db, db.nodes[node_id].first, r) && write_reaches_place(r[..], path, mode) else { return false; }
    return mode != PLACE_WRITES || !grows || !(path.len > r.len && path_has_prefix(path, r[..]) && path[r.len] == '[');
}

// Whether a call passes `path`, or a place it lies in or that lies in it,
// to a mutable reference parameter; for a change of length (`mode`), to one
// that is no slice, through which the callee may change its length.
fn call_arg_writes_place(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, path: const u8[:], mode: u8) -> bool {
    var p = mut_ref_call_params(db, st, node_id);
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if is_mut_ref_param_node(db, p) {
            let sp = db.nodes[p].aux_span;
            let is_slice = dest_is_slice(parse_type_desc(db, text_of(db, sp), sp.file_id));
            var r: u8[>..] = [];
            let at = if db.nodes[a].kind == AstKind.SliceExpr { db.nodes[a].first } else { a };
            if append_place_text(db, at, r) && write_reaches_place(r[..], path, mode) && !(is_resize_mode(mode) && is_slice) {
                return true;
            }
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return false;
}

// Whether a `for &x` loop over a place that may share `path`'s storage
// writes `x`.
fn for_ref_writes_place(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, path: const u8[:]) -> bool {
    let binder = for_ref_binder(db, node_id);
    guard binder.len > 0 else { return false; }
    let iter_n = db.nodes[node_id].first;
    var r: u8[>..] = [];
    guard append_place_text(db, iter_n, r) && places_overlap(r[..], path) else { return false; }
    return subtree_writes_root(db, st, db.nodes[iter_n].next, binder, WRITES_ANY_ASSIGN);
}

// The variable a place names first (`p` of `p.a`).
fn place_root_text(path: const u8[:]) -> const u8[:] {
    for i in path.len {
        if path[i] == '.' || path[i] == '[' { return path[..i]; }
    }
    return path;
}

// Whether a subtree writes into the place `path` or a place sharing its
// storage (PLACE_WRITES): an assignment, a buffer method, a mutable
// reference argument, a `for &x` loop whose body writes `x`. Or, with
// PLACE_RESIZES, only what may change the length of the array at `path`: an
// assignment or a buffer method (but `move_from`) of it or of what holds
// it, a mutable reference argument holding it that is no slice; with
// PLACE_SHRINKS, of those, what may shorten it (no `push` or `append`);
// with PLACE_ELEMENTS, the writes but growing or shrinking it.
// Names count whatever scope declares them, so a write to another variable
// of the same name counts too.
recursive fn subtree_writes_place(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    path:    const u8[:],
    mode:    u8,
) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && path.len > 0 else { return false; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.AssignStmt && assign_writes_place(db, node_id, path, mode) { return true; }
    if k == AstKind.UfcsCallExpr && buf_method_writes_place(db, node_id, path, mode) { return true; }
    if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && call_arg_writes_place(db, st, node_id, path, mode) {
        return true;
    }
    if call_global_named(db, st, node_id, place_root_text(path), true) { return true; }
    if k == AstKind.ForStmt {
        if !is_resize_mode(mode) && for_ref_writes_place(db, st, node_id, path) { return true; }
        // The body's name is the binder's, not the variable's.
        if for_ref_binder(db, node_id) == place_root_text(path) {
            return subtree_writes_place(db, st, db.nodes[node_id].first, path, mode);
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_writes_place(db, st, child, path, mode) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A `for` over an array iterates it in place (goose_spec.md §6.5): an
// element is read at its iteration, so a write the body makes to a later
// element is seen, and a resizable or limited array's length is read
// before each iteration, so the body's growth adds iterations and its
// shrinking ends them. Lean's `for x in xs do` iterates the `Array` it
// starts with. Where the body writes the array, hiss reads each element at
// its iteration (for_reads_in_place, an index loop over the length it
// starts with), over a variable or field path whose length the body leaves
// alone. Any other such loop skips the function.

// Whether an array kind's length can change (goose_spec.md §3.3): a
// resizable or limited array's.
fn array_len_may_change(ak: ArrayKind) -> bool {
    return ak == ArrayKind.Grow || ak == ArrayKind.GrowShrink || ak == ArrayKind.Bounded || ak == ArrayKind.StaticCap;
}

// The storage a `for` over an array walks, as a place: the variable or
// field path it iterates, an element's, a slice expression's array; false
// for a range, or a temporary (a call's result, a literal).
fn for_walk_place(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[>..]&) -> bool {
    guard (db.nodes[node_id].flags & FOR_FLAG_ELEM) != 0 else { return false; }
    let iter_n = db.nodes[node_id].first;
    guard iter_n >= 0 && iter_n < db.nodes.len else { return false; }
    let seq = if db.nodes[iter_n].kind == AstKind.SliceExpr { db.nodes[iter_n].first } else { iter_n };
    if seq < st.node_view.len && st.node_view[seq] >= 0 {
        out.append(st.views[st.node_view[seq]].base[..]);
        return true;
    }
    return append_place_text(db, seq, out);
}

// Whether a `for` over an array reads each element at its iteration, as
// Goose does (goose_spec.md §6.5): its body writes the variable or field
// path it iterates.
fn for_reads_in_place(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    var path: u8[>..] = [];
    guard for_walk_place(db, st, node_id, path) && field_path_root(db, db.nodes[node_id].first) >= 0 else { return false; }
    let iter_n = db.nodes[node_id].first;
    return subtree_writes_place(db, st, db.nodes[iter_n].next, path[..], PLACE_WRITES);
}

// Whether a subtree names the variable `name` other than for its length
// (`name.len`), which a `for &x` loop leaves alone.
recursive fn subtree_reads_besides_len(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name {
        let p = db.nodes[node_id].parent;
        let of_len = p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.FieldExpr
            && trim_ascii_ws(text_of(db, db.nodes[p].aux_span)) == "len";
        return !of_len;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_reads_besides_len(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A `for` over an array whose body writes it (for_reads_in_place): over a
// variable or field path, and of a length the body leaves alone. A `for &x`
// loop whose body writes `x` writes it back at the end of each iteration
// (write_for_ref_loop), where Goose writes through it at once: its body
// may not name the array otherwise.
fn check_for_in_place(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    var path: u8[>..] = [];
    guard for_walk_place(db, st, node_id, path) else { return true; }
    let iter_n = db.nodes[node_id].first;
    let body_n = db.nodes[iter_n].next;
    let sp = db.nodes[node_id].span;
    let binder = for_ref_binder(db, node_id);
    if binder.len > 0 && field_path_root(db, iter_n) >= 0 && subtree_writes_root(db, st, body_n, binder, WRITES_ANY_ASSIGN) {
        let root = place_root_text(path[..]);
        let seq_root = trim_ascii_ws(text_of(db, db.nodes[field_path_root(db, iter_n)].span));
        if subtree_reads_besides_len(db, body_n, root) || subtree_writes_root(db, st, body_n, root, WRITES_ANY_ASSIGN)
            || (seq_root != root && subtree_reads_besides_len(db, body_n, seq_root)) {
            mark_skip_callee(plan, "array named in a for &x loop that writes its binder: ", root, sp);
            return false;
        }
        return true;
    }
    guard subtree_writes_place(db, st, body_n, path[..], PLACE_WRITES) else { return true; }
    if field_path_root(db, iter_n) < 0 {
        mark_skip_callee(plan, "for over an array its body writes, not a variable or field: ", path[..], sp);
        return false;
    }
    if array_len_may_change(db.nodes[iter_n].array_kind) && subtree_writes_place(db, st, body_n, path[..], PLACE_RESIZES) {
        mark_skip_callee(plan, "for over an array its body grows or shrinks: ", path[..], sp);
        return false;
    }
    return true;
}

// Locals that name other storage (goose_spec.md §2, §3.8, §3.10, §4.1): a
// slice views its array, and a reference names its referent; "a reference
// or slice retains its address or view, not a snapshot of its contents"
// (§2). hiss holds such a local as a copy of what it names, taken where it
// is bound, which is the same while nothing writes that storage. Where the
// function writes the storage and then reads the local
// (reads_after_writes), hiss reads the local out of the storage at
// each use instead (plan_views): a slice as a `Hiss.View`, the bounds it
// covers, read as `(s.of xs)`; a reference as its referent. node_view
// gives, for the binding, the assignments and the reads of such a local,
// its entry in views. A slice stored in a field or an element, which hiss
// cannot follow, and a local whose storage hiss cannot name at each use,
// skip the function where it would read a copy.

// A local that names other storage: its binding, whether it is a reference
// (else a slice), its name, the place it names as text (`base`: `xs`,
// `p.a`, `rows[` for an element) and as written (`base_node`), whether that
// is a variable or field path (`stable`), and whether an assignment binds
// it to a slice of another place (`other`).
struct ViewLocal {
    decl:      i32       = -1,
    is_ref:    bool      = false,
    name:      u8[..64]  = [],
    base:      u8[..128] = [],
    base_node: i32       = -1,
    stable:    bool      = false,
    other:     bool      = false,
    // The value it is bound to (a slice's array, a referent), or -1 for a
    // value hiss takes apart only by collect_value_places.
    src: i32 = -1,
}

// The last of `locals` named `name`, or -1.
fn find_view_local(locals: const ViewLocal[:], name: const u8[:]) -> i64 {
    var found: i64 = -1;
    for v, i in locals {
        if v.name[..] == name { found = i; }
    }
    return found;
}

// Fills in the place a view local names from `src`, the value it is bound
// to (a slice's array, or a referent), through a slice of another local of
// `locals` to what that local names. False where hiss cannot name it at
// each use: no variable or field path's value, or a reference to another
// such local.
fn resolve_view_base(db: const CompilerDb&, locals: const ViewLocal[:], src: i32, v: ViewLocal&) -> bool {
    v.stable = false;
    guard src >= 0 && src < db.nodes.len else { return false; }
    var p: u8[>..] = [];
    guard append_place_text(db, src, p) && p.len <= 128 else { return false; }
    let li = find_view_local(locals, place_root_text(p[..]));
    if li >= 0 {
        guard !v.is_ref && db.nodes[src].kind == AstKind.Ident else { return false; }
        copy_bounded_str(v.base, locals[li].base[..]);
        v.base_node = locals[li].base_node;
        v.stable = locals[li].stable;
        return true;
    }
    copy_bounded_str(v.base, p[..]);
    v.base_node = src;
    v.stable = field_path_root(db, src) >= 0;
    return true;
}

// Whether a `let` or `var` binds a local that names other storage, which
// it then describes in `v`: a slice (a slice expression, or a value of a
// slice type), or a reference (`&x`, or a variable-size variable, field or
// element bound without a written type, check_reference_binding).
fn view_local_of(db: const CompilerDb&, locals: const ViewLocal[:], decl: i32, v: ViewLocal&) -> bool {
    let name = trim_ascii_ws(text_of(db, db.nodes[decl].span));
    let rhs = db.nodes[decl].first;
    guard rhs >= 0 && rhs < db.nodes.len && name.len > 0 && name.len <= 64 && slice_find(name, ",") < 0 else { return false; }
    let rk = db.nodes[rhs].kind;
    let is_place = rk == AstKind.Ident || rk == AstKind.FieldExpr || rk == AstKind.IndexExpr;
    let has_ann = trim_ascii_ws(text_of(db, db.nodes[decl].aux_span)).len > 0;
    let is_addr = rk == AstKind.UnaryExpr && db.nodes[rhs].op_tok == TOK_AMP;
    let is_slice = rk == AstKind.SliceExpr || db.nodes[decl].array_kind == ArrayKind.Slice;
    let is_ref = is_addr || (!is_slice && !has_ann && is_place && node_is_nonfixed(db, rhs));
    guard is_ref || is_slice else { return false; }
    v.decl = decl;
    v.is_ref = is_ref;
    copy_bounded_str(v.name, name);
    let src = if is_addr || rk == AstKind.SliceExpr { db.nodes[rhs].first } else if is_place { rhs } else { -1 };
    v.src = src;
    resolve_view_base(db, locals, src, v);
    return true;
}

// The locals of a function body that name other storage, in source order.
recursive fn collect_view_locals(db: const CompilerDb&, node_id: i32, out: ViewLocal[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.LetDecl {
        var v = ViewLocal {};
        if view_local_of(db, out[..], node_id, v) { out.push(v); }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_view_locals(db, child, out);
        child = db.nodes[child].next;
    }
}

// Whether a subtree names `name`.
recursive fn subtree_mentions_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_mentions_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Whether a subtree holds a `defer`.
recursive fn subtree_has_defer(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.DeferStmt { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_has_defer(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A scan for a read of some names after a write of some places, statement
// by statement in the order they run (scan_reads_after_writes): whether a
// write was seen, a read after one found, a `defer` that reads seen.
struct RawScan {
    written:  bool = false,
    found:    bool = false,
    deferred: bool = false,
    // A write seen anywhere, before a `return` too: a `defer` runs after it.
    any_written: bool = false,
}

// Whether a subtree mentions one of `names`.
fn mentions_any(db: const CompilerDb&, node_id: i32, names: const u8[..128][:]) -> bool {
    for n in names {
        if subtree_mentions_name(db, node_id, n[..]) { return true; }
    }
    return false;
}

// Whether a subtree writes one of `q.places` (subtree_writes_place: with
// `q.elements`, PLACE_ELEMENTS), or writes through a slice one of
// `q.holders` holds (subtree_writes_through).
fn writes_any(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, q: const RawSets&) -> bool {
    let mode = if q.elements { PLACE_ELEMENTS } else { PLACE_WRITES };
    for p in q.places {
        if subtree_writes_place(db, st, node_id, p[..], mode) { return true; }
    }
    for h in q.holders {
        var seen: i32[..8] = [];
        if subtree_writes_through(db, st, node_id, h[..], seen) { return true; }
    }
    return false;
}

// The names a scan looks for reads of, the places it looks for writes of
// (with `elements`, only of the elements they hold, which is what a slice
// sees: not growth), and the locals holding slices it looks for writes
// through.
struct RawSets {
    names:    u8[..128][>..]&,
    places:   u8[..128][>..]&,
    holders:  u8[..128][>..]&,
    elements: bool = true,
}

// A statement taken whole: one that reads after a write before it, or
// both reads and writes (an order within it hiss does not follow), is a
// read after a write.
fn scan_whole(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, q: const RawSets&, s: RawScan&) {
    let r = mentions_any(db, node_id, q.names[..]);
    let w = writes_any(db, st, node_id, q);
    if r && (s.written || w) { s.found = true; }
    if r && subtree_has_defer(db, node_id) { s.deferred = true; }
    if w {
        s.written = true;
        s.any_written = true;
    }
}

// Whether a block ends in a `return`: what it wrote reaches no statement
// of the function after the `if` holding it (but a `defer`). After a
// `break` or `continue` the loop's statements, or those after it, run on.
fn block_returns(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var last: i32 = -1;
    var c = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        last = c;
        c = db.nodes[c].next;
    }
    guard last >= 0 else { return false; }
    return db.nodes[last].kind == AstKind.ReturnStmt;
}

// scan_reads_after_writes over one statement: a block's statements in
// order; an `if`'s condition, then each branch from the state before it,
// a branch that returns leaving no write behind; a loop's header and body
// twice, as a later iteration runs them after the writes of an earlier
// one; any other statement whole (scan_whole).
recursive fn scan_stmt(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, q: const RawSets&, s: RawScan&) {
    guard node_id >= 0 && node_id < db.nodes.len && !s.found else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Block {
        var c = db.nodes[node_id].first;
        for step in db.nodes.len {
            guard c >= 0 && c < db.nodes.len && !s.found else { break; }
            scan_stmt(db, st, c, q, s);
            c = db.nodes[c].next;
        }
        return;
    }
    if k == AstKind.IfStmt {
        let cond_n = db.nodes[node_id].first;
        let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
        let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
        scan_whole(db, st, cond_n, q, s);
        let before = s.written;
        var t = s;
        scan_stmt(db, st, then_n, q, t);
        var e = s;
        if else_n >= 0 { scan_stmt(db, st, else_n, q, e); }
        s.found = t.found || e.found;
        s.deferred = t.deferred || e.deferred;
        s.any_written = t.any_written || e.any_written;
        let t_w = if block_returns(db, then_n) { before } else { t.written };
        let e_w = if else_n >= 0 && block_returns(db, else_n) { before } else { e.written };
        s.written = t_w || e_w;
        return;
    }
    if k == AstKind.WhileStmt || k == AstKind.ForStmt || k == AstKind.LoopStmt {
        for pass in 2 {
            var c = db.nodes[node_id].first;
            for step in db.nodes.len {
                guard c >= 0 && c < db.nodes.len && !s.found else { break; }
                scan_stmt(db, st, c, q, s);
                c = db.nodes[c].next;
            }
        }
        return;
    }
    scan_whole(db, st, node_id, q, s);
}

// Whether, after the statement `stmt` binds a local to a view of storage,
// the function may write one of `q.places` (that storage), or through a
// slice one of `q.holders` holds, and then read one of `q.names` (the
// local, or another name for the storage), where a copy and a view differ
// (scan_stmt over the statements after `stmt` in its block). A `defer`
// that reads one runs at the block's end, after any write.
fn reads_after_writes(db: const CompilerDb&, st: const AnalysisState&, stmt: i32, q: const RawSets&) -> bool {
    var s = RawScan {};
    var cur = db.nodes[stmt].next;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && !s.found else { break; }
        scan_stmt(db, st, cur, q, s);
        cur = db.nodes[cur].next;
    }
    return s.found || (s.any_written && s.deferred);
}

// How many times a function declares `name`: its parameters, and the
// `let`s, loop binders and match binders of its body.
recursive fn count_name_decls(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return 0; }
    let k = db.nodes[node_id].kind;
    let own = (k == AstKind.ParamDecl && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name)
        || node_declares_name(db, node_id, name);
    var n: i32 = if own { 1 } else { 0 };
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        n = add_i32(n, count_name_decls(db, child, name));
        child = db.nodes[child].next;
    }
    return n;
}

// The assignments of the whole variable `name` (`name = v`) in a subtree.
recursive fn collect_assigns_of(db: const CompilerDb&, node_id: i32, name: const u8[:], out: i32[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.AssignStmt && db.nodes[node_id].op_tok == TOK_ASSIGN
        && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name {
        out.push(node_id);
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_assigns_of(db, child, name, out);
        child = db.nodes[child].next;
    }
}

// Whether an assignment of the slice local `v` binds it to a slice of the
// place it names already.
fn assign_keeps_view_base(db: const CompilerDb&, locals: const ViewLocal[:], assign: i32, v: const ViewLocal&) -> bool {
    let rhs = db.nodes[assign].first;
    guard rhs >= 0 && rhs < db.nodes.len else { return false; }
    let rk = db.nodes[rhs].kind;
    let is_place = rk == AstKind.Ident || rk == AstKind.FieldExpr || rk == AstKind.IndexExpr;
    let src = if rk == AstKind.SliceExpr { db.nodes[rhs].first } else if is_place { rhs } else { -1 };
    var w = ViewLocal {};
    return resolve_view_base(db, locals, src, w) && w.base[..] == v.base[..];
}

// Marks each read of a view local after the statement that binds it (an
// identifier of its name, which plan_views allows only once in a
// function) with its entry `vi`.
recursive fn mark_view_reads(db: const CompilerDb&, st: AnalysisState&, node_id: i32, name: const u8[:], vi: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    if db.nodes[node_id].kind == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == name {
        st.node_view[node_id] = vi;
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        mark_view_reads(db, st, child, name, vi);
        child = db.nodes[child].next;
    }
}

// Why hiss cannot read the local `v` out of what it names at each use, or
// "": it names an element or a construct's value; a limited array it views
// may shrink, leaving slots past its length that the view still reads
// (goose_spec.md §5.3, §9.4); a slice it views is assigned another; it is
// bound to slices of two places; or its name is declared again.
fn view_unmodelled(db: const CompilerDb&, st: const AnalysisState&, body: i32, fn_node: i32, v: const ViewLocal&) -> const u8[:] {
    if !v.stable {
        return if v.is_ref { "reference to an element or a value written while it is live: " } else { "slice of an element or a value written while it is live: " };
    }
    if count_name_decls(db, fn_node, v.name[..]) > 1 {
        return if v.is_ref { "reference variable declared again: " } else { "slice variable declared again: " };
    }
    guard !v.is_ref else { return ""; }
    if v.other { return "slice variable bound to slices of two places: "; }
    let ak = db.nodes[v.base_node].array_kind;
    if is_bounded_arr_kind(ak) && subtree_writes_place(db, st, body, v.base[..], PLACE_SHRINKS) {
        return "slice of a limited array that shrinks while the slice is live: ";
    }
    if ak == ArrayKind.Slice && subtree_writes_place(db, st, body, v.base[..], PLACE_RESIZES) {
        return "slice of a slice assigned another while it is live: ";
    }
    return "";
}

// Reads the local `v` out of what it names at each use, or skips the
// function (view_unmodelled): false then.
fn plan_one_view(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, v: const ViewLocal&) -> bool {
    let body = st.plans[plan_idx].body_node;
    let why = view_unmodelled(db, st, body, st.plans[plan_idx].fn_node, v);
    if why.len > 0 {
        mark_skip_callee(st.plans[plan_idx], why, v.name[..], db.nodes[v.decl].span);
        return false;
    }
    let vi = st.views.len as i32;
    st.views.push(v);
    st.node_view[v.decl] = vi;
    var assigns: i32[>..] = [];
    if !v.is_ref { collect_assigns_of(db, body, v.name[..], assigns); }
    for a in assigns { st.node_view[a] = vi; }
    var cur = db.nodes[v.decl].next;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        mark_view_reads(db, st, cur, v.name[..], vi);
        cur = db.nodes[cur].next;
    }
    return true;
}

// A slice stored in a local's value (slice_store_of): the statement that
// stores it, the local, and the place the slice views.
struct SliceHolder {
    stmt: i32       = -1,
    name: u8[..64]  = [],
    base: u8[..128] = [],
}

// Appends `t` to a list of names or places.
fn push_text128(list: u8[..128][>..]&, t: const u8[:]) {
    var b: u8[..128] = [];
    copy_bounded_str(b, t);
    list.push(b);
}

// The locals holding a slice of the storage at `base`, but `skip`.
fn holders_of(holders: const SliceHolder[:], base: const u8[:], skip: const u8[:], out: u8[..128][>..]&) {
    for h in holders {
        if places_overlap(h.base[..], base) && h.name[..] != skip { push_text128(out, h.name[..]); }
    }
}

// The places a slice value may view where hiss cannot name one (a
// construct choosing between slices, a call's result): a variable or field
// path of an array, slice or struct type the value is, a slice
// expression's array, those of each branch of an `if`, `match` or block
// (not its condition), and those of a call's arguments (not its scalar
// ones), whose storage its result may view.
recursive fn collect_value_places(db: const CompilerDb&, locals: const ViewLocal[:], node_id: i32, out: u8[..128][>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    let tk = db.nodes[node_id].ty_kind;
    if k == AstKind.Ident || k == AstKind.FieldExpr || k == AstKind.IndexExpr {
        guard is_slice_or_buf_ty(tk) || tk == TyKind.Struct else { return; }
        push_slice_base(db, locals, node_id, out);
        return;
    }
    if k == AstKind.SliceExpr {
        collect_value_places(db, locals, db.nodes[node_id].first, out);
        return;
    }
    guard k == AstKind.IfExpr || k == AstKind.MatchStmt || k == AstKind.BlockExpr || k == AstKind.Block
        || k == AstKind.MatchArm || k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { return; }
    // An `if`'s condition and a `match`'s scrutinee choose; the rest give.
    var child = db.nodes[node_id].first;
    if k == AstKind.IfExpr || k == AstKind.MatchStmt { child = if child >= 0 { db.nodes[child].next } else { -1 }; }
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_value_places(db, locals, child, out);
        child = db.nodes[child].next;
    }
}

// Whether the local `v` must be read out of what it names: the function
// writes that (or a local holding a slice of it) and then reads `v`, after
// its binding or an assignment of it (reads_after_writes), which marks
// `v.other` where one binds it to a slice of another place.
fn view_needed(db: const CompilerDb&, st: const AnalysisState&, body: i32, locals: const ViewLocal[:], holders: const SliceHolder[:], v: ViewLocal&) -> bool {
    var names:  u8[..128][>..] = [];
    var places: u8[..128][>..] = [];
    var hs:     u8[..128][>..] = [];
    push_text128(names, v.name[..]);
    if v.base.len > 0 {
        push_text128(places, v.base[..]);
        holders_of(holders, v.base[..], "", hs);
    } else {
        // The referent itself, whose assignment points a reference to a
        // slice variable elsewhere, and what it views.
        var own: u8[>..] = [];
        if v.src >= 0 && append_place_text(db, v.src, own) && own.len <= 128 { push_text128(places, own[..]); }
        collect_value_places(db, locals, if v.src >= 0 { v.src } else { db.nodes[v.decl].first }, places);
        for p in places { holders_of(holders, p[..], "", hs); }
    }
    guard places.len > 0 else { return false; }
    // Growth changes what a reference to a whole array sees, and what a
    // view of a limited array covers once it has shrunk (goose_spec.md §5.3).
    let limited = v.base_node >= 0 && is_bounded_arr_kind(db.nodes[v.base_node].array_kind);
    let q = RawSets { names: names, places: places, holders: hs, elements: !v.is_ref && !limited };
    var need = reads_after_writes(db, st, v.decl, q);
    guard !v.is_ref else { return need; }
    var assigns: i32[>..] = [];
    collect_assigns_of(db, body, v.name[..], assigns);
    for a in assigns {
        if reads_after_writes(db, st, a, q) { need = true; }
        if !assign_keeps_view_base(db, locals, a, v) { v.other = true; }
    }
    return need;
}

// Which locals of a function that name other storage hiss reads out of it
// at each use, or why it skips the function; then the slices stored in
// other values (check_slice_holders) and the writes through them
// (check_view_nodes). A slice of a place one such local views is read
// there too, so that slices taken of each other read the same place.
fn plan_views(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32) {
    let body = st.plans[plan_idx].body_node;
    guard body >= 0 && body < db.nodes.len else { return; }
    var locals: ViewLocal[>..] = [];
    collect_view_locals(db, body, locals);
    var holders: SliceHolder[>..] = [];
    collect_slice_holders(db, st.plans[plan_idx].fn_node, locals[..], body, holders);
    var needs: bool[>..] = [];
    for i in locals.len {
        var v = locals[i];
        needs.push(view_needed(db, st, body, locals[..], holders[..], v));
        locals[i] = v;
    }
    for i in locals.len {
        guard !locals[i].is_ref && !needs[i] else { continue; }
        for j in locals.len {
            if needs[j] && !locals[j].is_ref && locals[j].base[..] == locals[i].base[..] { needs[i] = true; }
        }
    }
    for i in locals.len {
        if needs[i] && !plan_one_view(db, st, plan_idx, locals[i]) { return; }
    }
    guard check_slice_holders(db, st, plan_idx, locals[..], holders[..]) else { return; }
    guard check_value_params(db, st, plan_idx) else { return; }
    check_view_nodes(db, st, plan_idx, body, holders[..]);
}

// Slices stored in other values: a struct or array literal's slice field or
// element, a slice assigned to a field, pushed onto an array, or a call's
// result whose type holds a slice, which may view any array or slice
// argument. hiss holds such a slice as a copy, which does not see a later
// write to its array, nor make a write through it reach the array.

// Whether values of a struct hold a slice: a field of a slice type, or of
// such a struct.
recursive fn struct_holds_slice(db: const CompilerDb&, sym_id: i32, depth: i32) -> bool {
    guard depth < 16 && sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let node_id = db.symbols[sym_id].decl_node;
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl {
            let ftd = parse_type_desc(db, text_of(db, db.nodes[f].aux_span), db.nodes[f].aux_span.file_id);
            if dest_is_slice(ftd) { return true; }
            if ftd.kind == TyKind.Struct && struct_holds_slice(db, ftd.sym_id, inc_i32(depth)) { return true; }
        }
        f = db.nodes[f].next;
    }
    return false;
}

// Appends the place a slice value views (a slice expression's array, a
// variable or field path, through a slice local of `locals` to what it
// names), if hiss can name it.
fn push_slice_base(db: const CompilerDb&, locals: const ViewLocal[:], val: i32, out: u8[..128][>..]&) {
    guard val >= 0 && val < db.nodes.len else { return; }
    let k = db.nodes[val].kind;
    let src = if k == AstKind.SliceExpr { db.nodes[val].first } else { val };
    var w = ViewLocal {};
    if resolve_view_base(db, locals, src, w) {
        var b: u8[..128] = [];
        copy_bounded_str(b, w.base[..]);
        out.push(b);
    }
}

// The written type of the variable or parameter `name` of a function (the
// first of that name), or "".
fn decl_type_text(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> const u8[:] {
    var cur = fn_node;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if (k == AstKind.ParamDecl || k == AstKind.LetDecl) && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == name {
            return trim_ascii_ws(text_of(db, db.nodes[cur].aux_span));
        }
        cur = advance_preorder(db, fn_node, cur);
    }
    return "";
}

// Whether an array type's elements are slices (`u8[:][>..]`,
// `(i64[:])[>..]`), as written.
fn elem_type_is_slice(t: const u8[:]) -> bool {
    var open:  i64 = -1;
    var depth: i32 = 0;
    for i in t.len {
        let b = t[i];
        if b == '(' { depth = inc_i32(depth); }
        else if b == ')' && depth > 0 { depth = dec_i32(depth); }
        else if b == '[' && depth == 0 { open = i; }
    }
    guard open > 0 else { return false; }
    var e = trim_ascii_ws(t[..open]);
    if e.len >= 2 && e[0] == '(' && e[dec_i64(e.len)] == ')' { e = trim_ascii_ws(e[1..dec_i64(e.len)]); }
    return slice_ends_with(e, "[:]");
}

// Whether the array a `push` stores into holds slices, as the written type
// of its variable, parameter or field says. One whose type hiss cannot read
// counts as holding slices.
fn array_holds_slices(db: const CompilerDb&, fn_node: i32, recv: i32) -> bool {
    let k = db.nodes[recv].kind;
    if k == AstKind.Ident {
        let t = decl_type_text(db, fn_node, trim_ascii_ws(text_of(db, db.nodes[recv].span)));
        return t.len == 0 || elem_type_is_slice(t);
    }
    guard k == AstKind.FieldExpr else { return true; }
    let base = db.nodes[recv].first;
    guard base >= 0 && db.nodes[base].ty_kind == TyKind.Struct else { return true; }
    let f, _ = find_struct_field(db, db.nodes[base].ty_sym, trim_ascii_ws(text_of(db, db.nodes[recv].aux_span)));
    guard f >= 0 else { return true; }
    return elem_type_is_slice(trim_ascii_ws(text_of(db, db.nodes[f].aux_span)));
}

// The places the slices a value stores view: a struct literal's slice
// fields, an array literal's slice elements, and so on into the literals
// they hold.
recursive fn collect_stored_slices(db: const CompilerDb&, locals: const ViewLocal[:], node_id: i32, out: u8[..128][>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.StructLit || k == AstKind.ArrayLit else { return; }
    var c = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        let is_field = k == AstKind.StructLit && db.nodes[c].kind == AstKind.FieldDecl;
        let val = if is_field { db.nodes[c].first } else { c };
        let slot_slice = if is_field { dest_is_slice(lit_field_desc(db, node_id, c)) } else { db.nodes[c].kind == AstKind.SliceExpr || db.nodes[c].array_kind == ArrayKind.Slice };
        if slot_slice { push_slice_base(db, locals, val, out); }
        else { collect_stored_slices(db, locals, val, out); }
        c = db.nodes[c].next;
    }
}

// The places a call's arguments name, any of which a result holding a
// slice may view.
fn collect_arg_places(db: const CompilerDb&, locals: const ViewLocal[:], call: i32, out: u8[..128][>..]&) {
    var a = db.nodes[call].first;
    for step in db.nodes.len {
        guard a >= 0 && a < db.nodes.len else { break; }
        push_slice_base(db, locals, a, out);
        a = db.nodes[a].next;
    }
}

// The local a statement stores slices into, and the places they view: a
// `let` or an assignment of a literal holding slices or of a call's result
// whose type holds one, a slice assigned to a field, a slice (or a literal
// holding one) pushed onto an array. "" for any other statement.
fn slice_store_of(db: const CompilerDb&, fn_node: i32, locals: const ViewLocal[:], stmt: i32, out: u8[..128][>..]&) -> const u8[:] {
    let k = db.nodes[stmt].kind;
    if k == AstKind.UfcsCallExpr {
        let name = trim_ascii_ws(text_of(db, db.nodes[stmt].span));
        let recv = db.nodes[stmt].first;
        // `append` copies its argument's elements (goose_spec.md §3.3); `push`
        // stores its argument as one, a slice where the array holds slices.
        guard name == "push" && recv >= 0 && place_root(db, recv) >= 0 else { return ""; }
        let val = db.nodes[recv].next;
        guard val >= 0 && val < db.nodes.len else { return ""; }
        let is_slice = db.nodes[val].kind == AstKind.SliceExpr || db.nodes[val].array_kind == ArrayKind.Slice;
        if is_slice && array_holds_slices(db, fn_node, recv) { push_slice_base(db, locals, val, out); }
        else if !is_slice { collect_stored_slices(db, locals, val, out); }
        return trim_ascii_ws(text_of(db, db.nodes[place_root(db, recv)].span));
    }
    guard k == AstKind.LetDecl || k == AstKind.AssignStmt else { return ""; }
    let rhs = db.nodes[stmt].first;
    guard rhs >= 0 && rhs < db.nodes.len else { return ""; }
    let lhs = trim_ascii_ws(text_of(db, db.nodes[stmt].span));
    guard slice_find(lhs, ",") < 0 && slice_find(lhs, "[") < 0 else { return ""; }
    let root, whole, _ = next_assign_target(lhs, 0);
    let rk = db.nodes[rhs].kind;
    if k == AstKind.AssignStmt && !whole && db.nodes[stmt].array_kind == ArrayKind.Slice {
        push_slice_base(db, locals, rhs, out);
    } else if rk == AstKind.StructLit || rk == AstKind.ArrayLit {
        collect_stored_slices(db, locals, rhs, out);
    } else if (rk == AstKind.CallExpr || rk == AstKind.UfcsCallExpr) && db.nodes[stmt].ty_kind == TyKind.Struct
        && struct_holds_slice(db, db.nodes[stmt].ty_sym, 0) {
        collect_arg_places(db, locals, rhs, out);
    }
    return if k == AstKind.LetDecl { lhs } else { root };
}

// The slices stored in the locals of a subtree of the function `fn_node`
// (slice_store_of), in source order.
recursive fn collect_slice_holders(db: const CompilerDb&, fn_node: i32, locals: const ViewLocal[:], node_id: i32, out: SliceHolder[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    collect_holder_stmt(db, fn_node, locals, node_id, out);
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        collect_slice_holders(db, fn_node, locals, child, out);
        child = db.nodes[child].next;
    }
}

// The slices one statement stores in a local (slice_store_of).
fn collect_holder_stmt(db: const CompilerDb&, fn_node: i32, locals: const ViewLocal[:], node_id: i32, out: SliceHolder[>..]&) {
    var bases: u8[..128][>..] = [];
    let holder = slice_store_of(db, fn_node, locals, node_id, bases);
    guard holder.len > 0 && holder.len <= 64 else { return; }
    for b in bases {
        var h = SliceHolder { stmt: node_id, .. };
        copy_bounded_str(h.name, holder);
        copy_bounded_str(h.base, b[..]);
        out.push(h);
    }
}

// Whether the callee of `call` may write through a slice its mutable
// reference parameter `p` holds: into a slice in a field of it
// (field_slice_written), or by passing it on to a mutable reference
// parameter of a callee that may. A callee hiss does not see may, and so
// does one more than 8 calls down. `seen` holds the callees being looked
// into: one called again adds no write of its own (by induction on how
// deeply a run nests its calls).
fn callee_writes_through_param(db: const CompilerDb&, st: const AnalysisState&, call: i32, p: i32, seen: i32[..8]&) -> bool {
    let pidx = find_plan_by_node(db, st, call);
    guard pidx >= 0 && pidx < st.plans.len && st.plans[pidx].body_node >= 0 else { return true; }
    for q in seen {
        if q == pidx { return false; }
    }
    guard seen.len < seen.cap else { return true; }
    seen.push(pidx);
    let pname = trim_ascii_ws(text_of(db, db.nodes[p].span));
    let w = subtree_writes_through(db, st, st.plans[pidx].body_node, pname, seen);
    let _ = seen.pop();
    return w;
}

// Whether a node writes through a slice the local `h` holds: into a slice
// in a field of it (field_slice_written, the place rooted at `h`), or a
// call given a place rooted at `h` for a mutable reference parameter that
// is no slice, whose callee may write through one
// (callee_writes_through_param); a buffer method growing or shrinking `h`
// writes through none.
fn node_writes_through(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, h: const u8[:], seen: i32[..8]&) -> bool {
    let f = field_slice_written(db, st, node_id);
    if f >= 0 {
        let r = place_root(db, f);
        if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == h { return true; }
    }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { return false; }
    guard k == AstKind.CallExpr || !is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) else { return false; }
    var p = mut_ref_call_params(db, st, node_id);
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if is_mut_ref_param_node(db, p) {
            let r = mut_arg_root(db, a);
            let sp = db.nodes[p].aux_span;
            let is_slice = dest_is_slice(parse_type_desc(db, text_of(db, sp), sp.file_id));
            if r >= 0 && trim_ascii_ws(text_of(db, db.nodes[r].span)) == h && !is_slice && callee_writes_through_param(db, st, node_id, p, seen) {
                return true;
            }
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return false;
}

// Whether a subtree writes through a slice the local `h` holds
// (node_writes_through).
recursive fn subtree_writes_through(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, h: const u8[:], seen: i32[..8]&) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_writes_through(db, st, node_id, h, seen) { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_writes_through(db, st, child, h, seen) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A slice stored in a local's value, which hiss holds as a copy: its array
// (or another local holding a slice of it) written and then the local read
// does not see the write; the local's slice written through
// (subtree_writes_through) and then the array read (by its name, a local
// naming it, or another local holding a slice of it) misses it. Skips the
// function.
fn check_slice_holders(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, locals: const ViewLocal[:], holders: const SliceHolder[:]) -> bool {
    for h in holders {
        var names:  u8[..128][>..] = [];
        var places: u8[..128][>..] = [];
        var hs:     u8[..128][>..] = [];
        push_text128(names, h.name[..]);
        push_text128(places, h.base[..]);
        holders_of(holders, h.base[..], h.name[..], hs);
        var why = "";
        let qa = RawSets { names: names, places: places, holders: hs, elements: false };
        if reads_after_writes(db, st, h.stmt, qa) {
            why = "slice stored in a field or an element, its array written while it is live: ";
        } else {
            var others: u8[..128][>..] = [];
            var none:   u8[..128][>..] = [];
            var mine:   u8[..128][>..] = [];
            push_text128(others, place_root_text(h.base[..]));
            for v in locals {
                if places_overlap(v.base[..], h.base[..]) { push_text128(others, v.name[..]); }
            }
            holders_of(holders, h.base[..], h.name[..], others);
            push_text128(mine, h.name[..]);
            let qb = RawSets { names: others, places: none, holders: mine };
            if reads_after_writes(db, st, h.stmt, qb) {
                why = "array read after a write through a slice stored in a field or an element: ";
            }
        }
        if why.len > 0 {
            mark_skip_callee(st.plans[plan_idx], why, h.base[..], db.nodes[h.stmt].span);
            return false;
        }
    }
    return true;
}

// A parameter taken by value whose type holds a slice, written into: a
// write through the slice reaches the caller's array (goose_spec.md
// §3.10, §4.1), where hiss writes the parameter's copy, which no caller
// sees. Skips the function.
fn check_value_params(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32) -> bool {
    let fn_node = st.plans[plan_idx].fn_node;
    let body = st.plans[plan_idx].body_node;
    var p = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let sp = db.nodes[p].aux_span;
        let td = parse_type_desc(db, text_of(db, sp), sp.file_id);
        let pname = trim_ascii_ws(text_of(db, db.nodes[p].span));
        if !is_mut_ref_param(td) && td.kind == TyKind.Struct && struct_holds_slice(db, td.sym_id, 0)
            && subtree_writes_place(db, st, body, pname, PLACE_WRITES) {
            mark_skip_callee(st.plans[plan_idx], "write into a parameter that holds a slice: ", pname, db.nodes[p].span);
            return false;
        }
        p = db.nodes[p].next;
    }
    return true;
}

// Whether `name` is one of the function's mutable reference parameters,
// whose writes the function gives back to its callers.
fn is_mut_ref_param_name(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> bool {
    var p = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[p].span)) == name { return is_mut_ref_param_node(db, p); }
        p = db.nodes[p].next;
    }
    return false;
}

// A node writing through a slice held in a field (field_slice_written) of
// a value hiss cannot follow: not a mutable reference parameter, whose
// writes go back to its callers, nor a local holding a slice it knows
// (check_slice_holders). Skips the function, false then. (A literal
// holding a slice of an array another argument writes is refused already,
// as an argument that may overlap, check_call_overlaps.)
fn check_view_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32, holders: const SliceHolder[:]) -> bool {
    let f = field_slice_written(db, st, node_id);
    guard f >= 0 else { return true; }
    var place: u8[>..] = [];
    if !append_place_text(db, f, place) { place.append(trim_ascii_ws(text_of(db, db.nodes[f].aux_span))); }
    let root = place_root_text(place[..]);
    guard !is_mut_ref_param_name(db, st.plans[plan_idx].fn_node, root) else { return true; }
    for h in holders {
        if h.name[..] == root { return true; }
    }
    mark_skip_callee(st.plans[plan_idx], "write through a slice in a field: ", place[..], db.nodes[node_id].span);
    return false;
}

// check_view_node over a subtree, until it skips the function.
recursive fn check_view_nodes(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32, holders: const SliceHolder[:]) {
    guard node_id >= 0 && node_id < db.nodes.len && !st.plans[plan_idx].skipped else { return; }
    guard check_view_node(db, st, plan_idx, node_id, holders) else { return; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        check_view_nodes(db, st, plan_idx, child, holders);
        child = db.nodes[child].next;
    }
}

// A slice held in a field that a place takes an element of on the way
// (`p.s` of `p.s[i].f`), or -1.
recursive fn place_field_slice(db: const CompilerDb&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    guard k == AstKind.FieldExpr || k == AstKind.IndexExpr else { return -1; }
    let base = db.nodes[node_id].first;
    if k == AstKind.IndexExpr && is_field_slice(db, base) { return base; }
    return place_field_slice(db, base);
}

// The slice held in a field that an argument given to a mutable parameter
// writes through, or -1: the argument itself (`p.s`), or a slice the place
// or the sub-slice takes on the way (`p.s[i]`, `p.s[lo..hi]`).
fn arg_field_slice(db: const CompilerDb&, a: i32) -> i32 {
    guard a >= 0 && a < db.nodes.len else { return -1; }
    let at = if db.nodes[a].kind == AstKind.SliceExpr { db.nodes[a].first } else { a };
    return if is_field_slice(db, at) { at } else { place_field_slice(db, at) };
}

// Whether an expression is a slice held in a field (`p.s`).
fn is_field_slice(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    return db.nodes[node_id].kind == AstKind.FieldExpr && db.nodes[node_id].array_kind == ArrayKind.Slice;
}

// Whether the callee of `call` may write its mutable reference parameter
// `p`: its body writes into it, or passes it on to one (subtree_writes_root);
// a callee hiss does not see may.
fn callee_may_write_param(db: const CompilerDb&, st: const AnalysisState&, call: i32, p: i32) -> bool {
    let pidx = find_plan_by_node(db, st, call);
    guard pidx >= 0 && pidx < st.plans.len && st.plans[pidx].body_node >= 0 else { return true; }
    let pname = trim_ascii_ws(text_of(db, db.nodes[p].span));
    return subtree_writes_root(db, st, st.plans[pidx].body_node, pname, WRITES_INTO);
}

// The slice held in a field that a node writes through, or -1: an element
// assignment into it, a `for &x` loop over it that writes `x`, `move_from`
// into it, or a callee given it for a parameter it writes.
fn field_slice_written(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> i32 {
    let k = db.nodes[node_id].kind;
    let c0 = db.nodes[node_id].first;
    if k == AstKind.AssignStmt && (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 && c0 >= 0 {
        let rhs = assign_rhs(db, node_id);
        let base = if rhs >= 0 { db.nodes[rhs].next } else { c0 };
        return if is_field_slice(db, base) { base } else { place_field_slice(db, base) };
    }
    if k == AstKind.AssignStmt && (db.nodes[node_id].flags & ASSIGN_FLAG_PATH) != 0 {
        return place_field_slice(db, assign_path_place(db, node_id));
    }
    if k == AstKind.ForStmt {
        let binder = for_ref_binder(db, node_id);
        let wr = binder.len > 0 && is_field_slice(db, c0) && subtree_writes_root(db, st, db.nodes[c0].next, binder, WRITES_ANY_ASSIGN);
        return if wr { c0 } else { -1 };
    }
    guard k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { return -1; }
    if k == AstKind.UfcsCallExpr && trim_ascii_ws(text_of(db, db.nodes[node_id].span)) == "move_from" && is_field_slice(db, c0) {
        return c0;
    }
    var p = mut_ref_call_params(db, st, node_id);
    var a = c0;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let f = arg_field_slice(db, a);
        if is_mut_ref_param_node(db, p) && f >= 0 && callee_may_write_param(db, st, node_id, p) { return f; }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return -1;
}

fn check_let_constraint(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    if db.nodes[node_id].op_tok == TOK_REBIND {
        mark_skip(plan, "reference rebind .=", sp);
        return false;
    }
    if !check_global_ref_let(db, st, plan, node_id) { return false; }
    let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if ann.len > 0 {
        let td = parse_type_desc(db, ann, db.nodes[node_id].aux_span.file_id);
        if is_float_ty(td.kind) || is_float_ty(td.elem_kind) { plan.has_float = true; }
        if !is_supported_value_ty(db, td, 0) {
            var why: u8[..256] = [];
            type_reason(db, "local type", ann, db.nodes[node_id].aux_span.file_id, td, why);
            mark_skip(plan, why[..], sp);
            return false;
        }
        record_used_type(db, st, td, 0);
    }
    // Without a written type, a variant literal makes a local of its variant type.
    let rhs = db.nodes[node_id].first;
    if rhs < 0 && ann.len == 0 {
        mark_skip_callee(plan, "local without a type or a value: ", text_of(db, sp), sp);
        return false;
    }
    let variant_local = ann.len == 0 && rhs >= 0 && db.nodes[rhs].kind == AstKind.StructLit && variant_lit_sym(db, rhs) >= 0;
    if variant_local {
        mark_skip_callee(plan, "local of a variant type: ", text_of(db, db.nodes[rhs].span), sp);
        return false;
    }
    if db.nodes[node_id].ty_kind == TyKind.Unsupported {
        mark_skip_callee(plan, "local of a type hiss does not translate: ", text_of(db, sp), sp);
        return false;
    }
    if let_fit_cap(db, node_id) >= 0 { plan.may_abort = true; }
    return check_reference_binding(db, st, plan, node_id);
}

// A value Lean's and Hiss's operators on numbers take: an integer, an
// untyped integer constant, a float.
fn is_number_ty(k: TyKind) -> bool {
    return is_int_or_lit(k) || is_float_ty(k);
}

fn operand_ty(db: const CompilerDb&, node_id: i32) -> TyKind {
    return if node_id >= 0 && node_id < db.nodes.len { db.nodes[node_id].ty_kind } else { TyKind.Unknown };
}

// Why hiss does not write a unary operator, or "": `-` and `~` on a value
// that is no number (elementwise on an array or a struct, goose_spec.md
// §6.1), `!` on one that is no bool, and under --mode debug a `-` on a
// value whose signedness the sema did not infer, which decides the check.
// `&x` reads `x` (a copy: check_reference_binding refuses writes through).
fn unary_problem(db: const CompilerDb&, node_id: i32, debug: bool) -> const u8[:] {
    let op = db.nodes[node_id].op_tok;
    let ta = operand_ty(db, db.nodes[node_id].first);
    if op == TOK_AMP || ta == TyKind.Unknown && !(debug && op == TOK_MINUS) { return ""; }
    if op == TOK_BANG { return if ta == TyKind.Bool { "" } else { "operator on a value hiss does not take for a bool: " }; }
    if ta == TyKind.Unknown { return "operator on a value of a type hiss does not infer: "; }
    let ok = if op == TOK_TILDE { is_int_or_lit(ta) } else { is_number_ty(ta) };
    return if ok { "" } else { "operator on a value hiss does not take for a number: " };
}

// Why hiss does not write a binary operator, or "": arithmetic, a bitwise
// operator, a shift or an ordering on a value that is no number
// (elementwise on arrays and structs, goose_spec.md §6.1); `&&` and `||` on
// one that is no bool; `/`, `%` and shifts, which it writes for integers or
// floats, and under --mode debug checked arithmetic, on a value whose type
// the sema did not infer. Equality takes any type Lean compares.
fn binary_problem(db: const CompilerDb&, node_id: i32, debug: bool) -> const u8[:] {
    let op = db.nodes[node_id].op_tok;
    let a = db.nodes[node_id].first;
    let ta = operand_ty(db, a);
    let tb = operand_ty(db, if a >= 0 { db.nodes[a].next } else { -1 });
    if op == TOK_EQ || op == TOK_NE || op == TOK_REF_EQ || op == TOK_REF_NE { return ""; }
    if op == TOK_ANDAND || op == TOK_OROR {
        let ok = (ta == TyKind.Bool || ta == TyKind.Unknown) && (tb == TyKind.Bool || tb == TyKind.Unknown);
        return if ok { "" } else { "operator on a value hiss does not take for a bool: " };
    }
    let bitwise = op == TOK_AMP || op == TOK_PIPE || op == TOK_CARET;
    let ok_a = ta == TyKind.Unknown || is_number_ty(ta) || (bitwise && ta == TyKind.Bool);
    let ok_b = tb == TyKind.Unknown || is_number_ty(tb) || (bitwise && tb == TyKind.Bool);
    guard ok_a && ok_b else { return "operator on a value hiss does not take for a number: "; }
    guard ta == TyKind.Unknown || tb == TyKind.Unknown else { return ""; }
    let by_type = op == TOK_DIV || op == TOK_MOD || op == TOK_SHL || op == TOK_SHR;
    let checked = debug && (op == TOK_PLUS || op == TOK_MINUS || op == TOK_MUL);
    return if by_type || checked { "operator on a value of a type hiss does not infer: " } else { "" };
}

// Why hiss does not write a cast, or "": a value that is no number (a
// bool, an enum) or of a type the sema did not infer, which Hiss.cast,
// intToFloat and floatToInt, chosen by its type, would take for an integer.
fn cast_problem(db: const CompilerDb&, node_id: i32) -> const u8[:] {
    let ta = operand_ty(db, db.nodes[node_id].first);
    if is_number_ty(ta) { return ""; }
    return if ta == TyKind.Unknown { "cast of a value of a type hiss does not infer: " } else { "cast of a value hiss does not take for a number: " };
}

fn mark_skip_quoted(db: const CompilerDb&, plan: FnPlan&, what: const u8[:], node_id: i32) {
    var why: u8[..256] = [];
    reason_push(why, what);
    push_quote(why, text_of(db, db.nodes[node_id].span));
    mark_skip(plan, why[..], db.nodes[node_id].span);
}

fn check_op_constraint(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if k == AstKind.CastExpr {
        let td = parse_type_desc(db, text_of(db, db.nodes[node_id].aux_span), db.nodes[node_id].aux_span.file_id);
        if !is_scalar_ty_kind(td.kind) {
            mark_skip(plan, "cast target", sp);
            return false;
        }
        let problem = cast_problem(db, node_id);
        if problem.len > 0 { mark_skip_quoted(db, plan, problem, node_id); return false; }
        if st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs && !is_float_ty(td.kind) {
            plan.may_abort = true;
        }
    } else if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        if !is_supported_bin_op(op) { mark_skip(plan, "binary operator", sp); return false; }
        if db.nodes[node_id].ty_kind == TyKind.Unsupported { mark_skip(plan, "incompatible binary operand types", sp); return false; }
        let problem = binary_problem(db, node_id, st.debug_mode);
        if problem.len > 0 { mark_skip_quoted(db, plan, problem, node_id); return false; }
        if (op == TOK_DIV || op == TOK_MOD) && !is_float_ty(db.nodes[node_id].ty_kind) { plan.may_abort = true; }
        if st.debug_mode && is_debug_checked_bin(op, db.nodes[node_id].ty_kind) { plan.may_abort = true; }
    } else if k == AstKind.UnaryExpr {
        if db.nodes[node_id].ty_kind == TyKind.Unsupported { mark_skip(plan, "unary operand type", sp); return false; }
        let problem = unary_problem(db, node_id, st.debug_mode);
        if problem.len > 0 { mark_skip_quoted(db, plan, problem, node_id); return false; }
        if db.nodes[node_id].op_tok == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
            plan.may_abort = true;
        }
    }
    return true;
}

fn check_ident_constraint(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    let txt = trim_ascii_ws(text_of(db, sp));
    if txt.len > 0 && txt[0] == '"' { return true; }
    if slice_starts_with(txt, "default<") && slice_ends_with(txt, ">()") {
        let dt = db.nodes[node_id].ty_kind;
        if dt == TyKind.Unknown || dt == TyKind.Unsupported {
            mark_skip(plan, "default<T>() type", sp);
            return false;
        }
        let tsp = db.nodes[node_id].aux_span;
        if !default_value_is_exact(db, parse_type_desc(db, text_of(db, tsp), tsp.file_id), 0) {
            mark_skip_callee(plan, "default value of ", trim_ascii_ws(text_of(db, tsp)), sp);
            return false;
        }
        return true;
    }
    let sym = find_symbol_in_file(db, sp.file_id, txt);
    if sym < 0 && slice_find(txt, "::") >= 0 && slice_find(txt, ".") < 0 {
        mark_skip_callee(plan, "unresolved qualified symbol ", txt, sp);
        return false;
    }
    // A name that no scope, namespace or file resolves (the HIR pass left
    // ref_sym unset): a constant of a module that was not loaded, say, which
    // the emitted Lean would not know either. Not in a monomorphized copy,
    // whose names the HIR pass did not see.
    if !plan.is_mono && sym < 0 && db.nodes[node_id].ref_sym < 0 && slice_find(txt, ".") < 0 {
        let what = if is_name_text(txt) { "unknown identifier " } else { "construct hiss does not parse: " };
        mark_skip_callee(plan, what, txt, sp);
        return false;
    }
    if sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym {
        if db.symbols[sym].is_var { return check_global_ident(db, st, plan, node_id, sym, txt); }
        // A `let` global the program writes (collect_written_lets): hiss
        // declares a `let` as its initializer's value.
        if i32_in_slice(st.written_lets[..], sym) {
            mark_skip_callee(plan, "let global the program writes: ", txt, sp);
            return false;
        }
        if !const_is_declared(db, sym) {
            mark_skip_const(db, st, plan, sym, txt, sp);
            return false;
        }
    }
    record_ident_const(db, st, sp.file_id, txt);
    return true;
}

// A use of a constant hiss does not declare: "constant ORIGIN: <why not>"
// (const_problem), as a use of a struct it does not declare names the field.
fn mark_skip_const(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, sym: i32, name: const u8[:], sp: Span) {
    var inner: u8[..256] = [];
    const_left_reason(db, st, sym, inner);
    var why: u8[..256] = [];
    reason_push(why, "constant ");
    let _ = push_one_line(why, name);
    reason_push(why, ": ");
    reason_push(why, inner[..]);
    mark_skip(plan, why[..], sp);
}

// Why hiss does not declare a constant: for a call constant settle_call_consts
// left out, or one naming such, which call it refuses
// (call_const_problem); else what const_problem says.
fn const_left_reason(db: const CompilerDb&, st: const AnalysisState&, sym: i32, why: u8[..256]&) {
    let fl = db.symbols[sym].sym_flags;
    if (fl & SYM_FLAG_CONST_DEFER) != 0 && (fl & SYM_FLAG_CONST_LEFT) != 0 {
        why.clear();
        if call_const_problem(db, st, sym, why, true, 0) { return; }
    }
    var stack: i32[..32] = [];
    let _, _ = const_problem(db, sym, st.debug_mode, stack, why);
}

recursive fn subtree_has_return(db: const CompilerDb&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if db.nodes[node_id].kind == AstKind.ReturnStmt { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_has_return(db, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// Where an `if` expression may have a branch that returns: a `let` or `var`
// initializer (write_let_stmt writes the `if` as a statement) or the whole
// value of a `return`, through `else if` chains. Elsewhere it is lowered as
// an operand, and the branch's return would be taken for the `if`'s value:
// `1 + (if ok { return 9; } else { s[0] })` gave 10, where Goose returns 9.
fn if_return_is_handled(db: const CompilerDb&, node_id: i32) -> bool {
    var cur = node_id;
    for step in db.nodes.len {
        let p = db.nodes[cur].parent;
        guard p >= 0 && p < db.nodes.len else { return false; }
        let pk = db.nodes[p].kind;
        if pk == AstKind.LetDecl { return db.nodes[p].first == cur; }
        if pk == AstKind.ReturnStmt { return db.nodes[p].first == cur && db.nodes[cur].next < 0; }
        guard pk == AstKind.IfExpr && db.nodes[p].first != cur else { return false; }
        cur = p;
    }
    return false;
}

fn check_if_expr_return(plan: FnPlan&, db: const CompilerDb&, node_id: i32) -> bool {
    let cond_n = db.nodes[node_id].first;
    let then_n = if cond_n >= 0 { db.nodes[cond_n].next } else { -1 };
    let else_n = if then_n >= 0 { db.nodes[then_n].next } else { -1 };
    guard subtree_has_return(db, then_n) || subtree_has_return(db, else_n) else { return true; }
    guard if_return_is_handled(db, node_id) else {
        mark_skip(plan, "return inside an if expression", db.nodes[node_id].span);
        return false;
    }
    return true;
}

fn check_node_constraints(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let sp = db.nodes[node_id].span;
    if !check_operand_views(db, st, plan, node_id) { return false; }
    if k == AstKind.IfExpr && !check_if_expr_return(plan, db, node_id) { return false; }
    if k == AstKind.ReturnStmt && (db.nodes[node_id].flags & RET_FLAG_FROM) != 0 {
        mark_skip(plan, "return ... from target", sp);
        return false;
    }
    if k == AstKind.ReturnStmt && return_needs_fit(db, node_id) { plan.may_abort = true; }
    if node_id == plan.body_node && plan.ret_count == 1 && tail_needs_fit(db, plan.fn_node, node_id) { plan.may_abort = true; }
    if k == AstKind.FloatLit || is_float_ty(db.nodes[node_id].ty_kind) { plan.has_float = true; }
    if k == AstKind.StringLit { return true; }
    if k == AstKind.LetDecl { return check_let_constraint(db, st, plan, node_id); }
    if k == AstKind.AssignStmt { return check_assign_stmt(db, st, plan, node_id); }
    if k == AstKind.ForStmt && !check_for_ref_target(db, st, plan, node_id) { return false; }
    if k == AstKind.ForStmt && !check_for_in_place(db, st, plan, node_id) { return false; }
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr {
        let base = db.nodes[node_id].first;
        if base < 0 || !is_slice_or_buf_ty(db.nodes[base].ty_kind) {
            mark_skip_not_array(db, plan, if k == AstKind.SliceExpr { "slice " } else { "index " }, base, sp);
            return false;
        }
        plan.may_abort = true;
        return true;
    }
    if k == AstKind.CastExpr || k == AstKind.BinaryExpr || k == AstKind.UnaryExpr {
        return check_op_constraint(db, st, plan, node_id);
    }
    if k == AstKind.MatchArm {
        return check_arm_const_construct(db, plan, node_id) && check_arm_binder(db, plan, node_id) && check_match_arm_consts(db, st, plan, node_id);
    }
    if k == AstKind.Ident { return check_ident_constraint(db, st, plan, node_id); }
    if k == AstKind.StructLit { return check_struct_lit_constraint(db, st, plan, node_id); }
    return true;
}

// A struct or variant literal: of a supported type, and leaving Lean no
// field to fill wrongly (lit_left_out_field).
fn check_struct_lit_constraint(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    var why: u8[..256] = [];
    if struct_lit_problem(db, node_id, why) {
        mark_skip(plan, why[..], sp);
        return false;
    }
    let sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    let lf = lit_left_out_field(db, node_id);
    if lf >= 0 {
        var why: u8[..256] = [];
        push_left_out_field(db, node_id, lf, why);
        mark_skip(plan, why[..], sp);
        return false;
    }
    let vsym = variant_lit_sym(db, node_id);
    if vsym >= 0 {
        record_used_type(db, st, TypeDesc { kind: TyKind.Enum, sym_id: db.symbols[vsym].ty_sym, .. }, 0);
    }
    record_used_type(db, st, TypeDesc { kind: TyKind.Struct, sym_id: sym, .. }, 0);
    if lit_needs_fit(db, node_id) { plan.may_abort = true; }
    return true;
}

// Whether a comma-separated binder list (`a, b`, `&x, i`) names `name`.
fn list_names(raw: const u8[:], name: const u8[:]) -> bool {
    var rest = raw;
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_at_str(rest, ",");
        var b = trim_ascii_ws(part);
        if b.len > 0 && b[0] == '&' { b = trim_ascii_ws(b[1..]); }
        if b == name { return true; }
        if !has_comma { return false; }
        rest = tail;
    }
    return false;
}

fn chain_names(db: const CompilerDb&, start: i32, count: i32, name: const u8[:]) -> bool {
    var b = start;
    for step in count {
        guard b >= 0 && b < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[b].span)) == name { return true; }
        b = db.nodes[b].next;
    }
    return false;
}

// Whether a function binds `name` anywhere: a parameter, a `let` or `var`, a
// `for` binder or a match binder, in nested blocks and functions too.
recursive fn subtree_binds_name(db: const CompilerDb&, node_id: i32, name: const u8[:]) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let n = db.nodes[node_id];
    let k = n.kind;
    if k == AstKind.ParamDecl && trim_ascii_ws(text_of(db, n.span)) == name { return true; }
    if k == AstKind.LetDecl || k == AstKind.ForStmt || k == AstKind.TrailingBlock {
        if list_names(text_of(db, n.span), name) || chain_names(db, n.extra_start, n.extra_count, name) { return true; }
    }
    if k == AstKind.MatchArm && n.extra_count > 0 && subtree_binds_name(db, n.extra_start, name) { return true; }
    if (k == AstKind.PatVariant || k == AstKind.PatOr) && n.aux_span.len > 0 && trim_ascii_ws(text_of(db, n.aux_span)) == name {
        return true;
    }
    var child = n.first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_binds_name(db, child, name) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

// A name in a default, looked up where the function is declared: none may
// be one that a local of the caller binds, which would capture it.
fn default_name_is_free(db: const CompilerDb&, caller: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let a = db.nodes[node_id].first;
    if k == AstKind.FieldExpr {
        guard a >= 0 && db.nodes[a].kind == AstKind.Ident && is_enum_or_variant_ty(db.nodes[node_id].ty_kind) else { return false; }
        return !subtree_binds_name(db, caller, strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[a].span))));
    }
    let txt = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    guard txt.len > 0 && !slice_starts_with(txt, "default<") else { return false; }
    return txt[0] == '"' || !subtree_binds_name(db, caller, strip_ns_prefix(txt));
}

// An operator or cast that cannot abort, in the mode translated.
fn default_op_is_pure(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let op = db.nodes[node_id].op_tok;
    let tk = db.nodes[node_id].ty_kind;
    if k == AstKind.UnaryExpr { return !(st.debug_mode && is_signed_ty(tk) && op == TOK_MINUS); }
    if k == AstKind.CastExpr { return !(st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs); }
    guard k == AstKind.BinaryExpr && op != TOK_DIV && op != TOK_MOD else { return false; }
    return !(st.debug_mode && is_debug_checked_bin(op, tk));
}

// A default hiss writes at the call (goose_spec.md §7.1): a literal, a named
// constant, an enum variant, and operators and casts over them that cannot
// abort, so that it goes inline into any argument position.
recursive fn left_out_default_is_simple(db: const CompilerDb&, st: const AnalysisState&, caller: i32, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    let k = db.nodes[node_id].kind;
    if is_literal_kind(k) { return true; }
    if k == AstKind.Ident || k == AstKind.FieldExpr { return default_name_is_free(db, caller, node_id); }
    guard default_op_is_pure(db, st, node_id) else { return false; }
    let a = db.nodes[node_id].first;
    guard left_out_default_is_simple(db, st, caller, a) else { return false; }
    return k != AstKind.BinaryExpr || left_out_default_is_simple(db, st, caller, db.nodes[a].next);
}

// The parameters a call leaves to their defaults (goose_spec.md §7.1) are
// written at the call: each default must be one hiss writes inline, and
// passes the caller's checks, which also record the constants it names (in
// the declaring file's namespace, as the default's own spans have it).
// A call's arguments but a trailing block, which goes to a generic
// function's `F`, no parameter.
fn count_value_args(db: const CompilerDb&, call_node: i32) -> i32 {
    var count: i32 = 0;
    var child = db.nodes[call_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind != AstKind.TrailingBlock { count = inc_i32(count); }
        child = db.nodes[child].next;
    }
    return count;
}

recursive fn walk_left_out_defaults(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    guard !st.plans[plan_idx].skipped else { return; }
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    guard name != "assert" && !(db.nodes[node_id].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(name)) else { return; }
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len && !is_builtin_extern_callee(db, st, node_id, pidx) else { return; }
    let fn_node = st.plans[pidx].fn_node;
    let argc = count_call_args(db, node_id);
    let sp = db.nodes[node_id].span;
    if argc < count_required_params(db, fn_node) {
        mark_skip_callee(st.plans[plan_idx], "too few arguments in a call to ", name, sp);
        return;
    }
    // More arguments than the function takes: hiss resolved the call to a
    // function of that name that Goose would not call (a call of the
    // builtin `format` with four arguments to a two-parameter `format`
    // hook of another namespace), and would write it with them.
    if count_value_args(db, node_id) > count_fn_params(db, fn_node) {
        mark_skip_callee(st.plans[plan_idx], "too many arguments in a call to ", name, sp);
        return;
    }
    let caller = st.plans[plan_idx].fn_node;
    var p = db.nodes[fn_node].first;
    var i: i32 = 0;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl {
            let def_n = db.nodes[p].first;
            if i >= argc {
                let ptd = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
                if is_mut_ref_param(ptd) || !left_out_default_is_simple(db, st, caller, def_n) {
                    mark_skip_callee(st.plans[plan_idx], "default argument ", trim_ascii_ws(text_of(db, db.nodes[p].span)), sp);
                    return;
                }
                walk_body_node(db, st, plan_idx, def_n);
            }
            i = inc_i32(i);
        }
        p = db.nodes[p].next;
    }
}

// The most statements one block may have. Lean's `do` elaborator recurses
// about twice for each statement of a block, within its default
// maxRecDepth of 512: a longer block is rejected, and so is the module
// holding it (goose-crypto's unrolled SHA-256 compression, 272 statements).
const LEAN_BLOCK_STATEMENTS: i32 = 256;

// A block longer than LEAN_BLOCK_STATEMENTS skips its function, naming how
// long; false then. walk_body_node checks a block after its statements.
fn check_block_length(db: const CompilerDb&, plan: FnPlan&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    guard k == AstKind.Block || k == AstKind.BlockExpr else { return true; }
    let n = child_count(db, node_id);
    guard n > LEAN_BLOCK_STATEMENTS else { return true; }
    var count: u8[>..] = [];
    format_int(count, n);
    count.append(" statements");
    mark_skip_callee(plan, "block longer than Lean's do elaborator takes (256 statements): ", count[..], db.nodes[node_id].span);
    return false;
}

// `.cap` of a limited array of static capacity, `T[..k]`: k (goose_spec.md
// §3.3), where the receiver is a variable or a field of one, which goose
// evaluates without an effect (codegen's GenLoc; its optimizer folds such
// a `.cap` to k too). -1 for any other `.cap`: of a `T[..]`, whose capacity
// is chosen when it is built; of a capacity hiss does not evaluate; of an
// element or a call's result, whose evaluation may abort; of a growable
// array or a slice, which goose refuses (`.cap` is for limited arrays).
fn static_cap_of(db: const CompilerDb&, base: i32) -> i32 {
    guard base >= 0 && base < db.nodes.len && db.nodes[base].array_kind == ArrayKind.StaticCap else { return -1; }
    guard is_slice_or_buf_ty(db.nodes[base].ty_kind) && field_path_root(db, base) >= 0 else { return -1; }
    return db.nodes[base].arr_len;
}

// Why hiss does not write a `.cap` (static_cap_of -1).
fn cap_skip_reason(db: const CompilerDb&, base: i32) -> const u8[:] {
    let ak = db.nodes[base].array_kind;
    guard ak == ArrayKind.StaticCap || ak == ArrayKind.Bounded else { return "slice or buffer .cap"; }
    if ak == ArrayKind.Bounded { return "limited array .cap of a T[..], whose capacity its type does not give"; }
    if db.nodes[base].arr_len < 0 { return "limited array .cap of a capacity hiss does not evaluate"; }
    return "limited array .cap of an element or a value, not a variable or field";
}

recursive fn walk_body_node(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, node_id: i32) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    guard !st.plans[plan_idx].skipped else { return; }
    if node_id == st.plans[plan_idx].body_node && !check_plan_globals(db, st, plan_idx) { return; }
    if check_unsupported_kind(db, st.plans[plan_idx], node_id) { return; }
    if !check_node_constraints(db, st, st.plans[plan_idx], node_id) { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        check_call_node(db, st, plan_idx, node_id);
        walk_left_out_defaults(db, st, plan_idx, node_id);
    }
    if k == AstKind.FieldExpr && is_enum_or_variant_ty(db.nodes[node_id].ty_kind) {
        record_used_type(db, st, TypeDesc { kind: db.nodes[node_id].ty_kind, sym_id: db.nodes[node_id].ty_sym, .. }, 0);
    }
    if k == AstKind.FieldExpr && trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span)) == "cap" {
        let base = db.nodes[node_id].first;
        if base >= 0 && is_slice_or_buf_ty(db.nodes[base].ty_kind) && static_cap_of(db, base) < 0 {
            mark_skip(st.plans[plan_idx], cap_skip_reason(db, base), db.nodes[node_id].span);
            return;
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let next_c = db.nodes[child].next;
        walk_body_node(db, st, plan_idx, child);
        child = next_c;
    }
    // After its statements, so that a reason they give comes first.
    if !st.plans[plan_idx].skipped { let _ = check_block_length(db, st.plans[plan_idx], node_id); }
}

fn collect_header_types(db: const CompilerDb&, st: AnalysisState&, fn_node: i32) {
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let tsp = db.nodes[child].aux_span;
            record_used_type(db, st, parse_type_desc(db, text_of(db, tsp), tsp.file_id), 0);
        }
        child = db.nodes[child].next;
    }
    let rsp = db.nodes[fn_node].aux_span;
    let raw = trim_ascii_ws(text_of(db, rsp));
    if raw.len == 0 || raw == "void" { return; }
    var rest = raw;
    for step in inc_i64(raw.len) {
        let part, tail, has_comma = split_top_type_comma(rest);
        record_used_type(db, st, parse_type_desc(db, part, rsp.file_id), 0);
        if !has_comma { break; }
        rest = tail;
    }
}

fn i32_in_slice(arr: const i32[:], val: i32) -> bool {
    for x in arr {
        if x == val { return true; }
    }
    return false;
}

fn push_fn_plan(db: const CompilerDb&, st: AnalysisState&, mono_nodes: const i32[:], fi: i32, cur: i32) {
    let fn_sym = db.nodes[cur].ref_sym;
    let plan_idx = st.plans.len as i32;
    let is_m = i32_in_slice(mono_nodes, cur);
    var mname: u8[..128] = [];
    if is_m { copy_bounded_str(mname, trim_ascii_ws(text_of(db, db.nodes[cur].span))); }
    let std_decl = db.files[fi].is_std_decls;
    let std_model = std_decl && std_model_lean_name(effective_fn_ns(db, cur, fi), trim_ascii_ws(text_of(db, db.nodes[cur].span))).len > 0;
    st.plans.push(FnPlan {
        fn_node:   cur,
        fn_sym:    fn_sym,
        file_id:   fi,
        selected:  db.files[fi].is_target,
        mono_name: mname,
        is_mono:   is_m,
        std_decl:  std_decl,
        std_model: std_model,
        ..
    });
    if fn_sym >= 0 && fn_sym < st.sym_to_plan.len && st.sym_to_plan[fn_sym] < 0 {
        st.sym_to_plan[fn_sym] = plan_idx;
    }
}

// A plan for every function, those of an `extern "lib" { ... }` block too,
// which are declared opaque, or skipped, as one declared alone is.
fn collect_target_fns(db: const CompilerDb&, st: AnalysisState&, mono_nodes: const i32[:]) {
    st.sym_to_plan.clear();
    for s in db.symbols.len { st.sym_to_plan.push(-1); }
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl { push_fn_plan(db, st, mono_nodes, fi as i32, cur); }
            if db.nodes[cur].kind == AstKind.ExternBlock {
                var ef = db.nodes[cur].first;
                for estep in db.nodes.len {
                    guard ef >= 0 && ef < db.nodes.len else { break; }
                    if db.nodes[ef].kind == AstKind.FnDecl { push_fn_plan(db, st, mono_nodes, fi as i32, ef); }
                    ef = db.nodes[ef].next;
                }
            }
            cur = db.nodes[cur].next;
        }
    }
}

fn fn_matches_filter(name: const u8[:], filter_csv: const u8[:]) -> bool {
    let f = trim_ascii_ws(filter_csv);
    if f.len == 0 || f == "*" { return true; }
    var rest = f;
    for step in inc_i64(f.len) {
        let pat, tail, has_comma = split_at_str(rest, ",");
        let p = trim_ascii_ws(pat);
        if p.len > 0 && glob_match(p, name) { return true; }
        if !has_comma { break; }
        rest = tail;
    }
    return false;
}

fn fn_param_types_equal(db: const CompilerDb&, fn_a: i32, fn_b: i32) -> bool {
    var pa = db.nodes[fn_a].first;
    var pb = db.nodes[fn_b].first;
    for step in db.nodes.len {
        let ha = pa >= 0 && pa < db.nodes.len && db.nodes[pa].kind == AstKind.ParamDecl;
        let hb = pb >= 0 && pb < db.nodes.len && db.nodes[pb].kind == AstKind.ParamDecl;
        if !ha && !hb { return true; }
        if ha != hb { return false; }
        let ta = parse_type_desc(db, text_of(db, db.nodes[pa].aux_span), db.nodes[pa].aux_span.file_id);
        let tb = parse_type_desc(db, text_of(db, db.nodes[pb].aux_span), db.nodes[pb].aux_span.file_id);
        if ta.kind != tb.kind || ta.sym_id != tb.sym_id || ta.elem_kind != tb.elem_kind || ta.array_kind != tb.array_kind || ta.static_len != tb.static_len {
            return false;
        }
        pa = db.nodes[pa].next;
        pb = db.nodes[pb].next;
    }
    return true;
}

fn append_type_mangle(out: u8[..128]&, db: const CompilerDb&, td: TypeDesc) {
    let tag = if td.kind == TyKind.Struct || is_enum_or_variant_ty(td.kind) {
        if td.sym_id >= 0 && td.sym_id < db.symbols.len { trim_ascii_ws(text_of(db, db.symbols[td.sym_id].name_span)) } else { "t" }
    } else if td.kind == TyKind.ByteSlice {
        "u8s"
    } else if td.kind == TyKind.ByteBuf {
        "u8b"
    } else if td.kind == TyKind.I8 {
        "i8"
    } else if td.kind == TyKind.I16 {
        "i16"
    } else if td.kind == TyKind.I32 {
        "i32"
    } else if td.kind == TyKind.I64 {
        "i64"
    } else if td.kind == TyKind.U8 {
        "u8"
    } else if td.kind == TyKind.U16 {
        "u16"
    } else if td.kind == TyKind.U32 {
        "u32"
    } else if td.kind == TyKind.U64 {
        "u64"
    } else if td.kind == TyKind.F32 {
        "f32"
    } else if td.kind == TyKind.F64 {
        "f64"
    } else if td.kind == TyKind.Bool {
        "bool"
    } else {
        "x"
    };
    for b in tag {
        if out.len < out.cap {
            out.push(if (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') { b } else { '_' });
        }
    }
}

fn set_overload_mono_name(db: const CompilerDb&, plan: FnPlan&) {
    if plan.mono_name.len > 0 { return; }
    let base = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[plan.fn_node].span)));
    var buf: u8[..128] = [];
    copy_bounded_str(buf, base);
    if buf.len < buf.cap { buf.push('_'); }
    if buf.len < buf.cap { buf.push('_'); }
    var p = db.nodes[plan.fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let td = parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id);
        append_type_mangle(buf, db, td);
        if buf.len < buf.cap { buf.push('_'); }
        p = db.nodes[p].next;
    }
    if buf.len > 0 && buf[dec_i64(buf.len)] == '_' { buf.pop(); }
    copy_bounded_str(plan.mono_name, buf[..]);
}

fn plan_matches_type_overload(
    db:  const CompilerDb&,
    st:  const AnalysisState&,
    i:   i64,
    j:   i64,
    ni:  const u8[:],
    nsi: const u8[:],
    ai:  i32,
) -> bool {
    guard j >= 0 && j != i && j < st.plans.len else { return false; }
    let n_i = st.plans[i].fn_node;
    let n_j = st.plans[j].fn_node;
    // A generic function is written only as its instances, under their
    // own names: no overload of its name to tell apart.
    guard !is_generic_template(db, n_i) && !is_generic_template(db, n_j) else { return false; }
    guard trim_ascii_ws(text_of(db, db.nodes[n_j].span)) == ni else { return false; }
    guard effective_fn_ns(db, n_j, st.plans[j].file_id) == nsi else { return false; }
    return count_fn_params(db, n_j) == ai && !fn_param_types_equal(db, n_i, n_j);
}

fn chain_has_type_overload(
    db:   const CompilerDb&,
    st:   const AnalysisState&,
    i:    i64,
    head: i32,
    ni:   const u8[:],
    nsi:  const u8[:],
    ai:   i32,
) -> bool {
    var cur = head;
    if db.symbols[cur].next_overload < 0 { return false; }
    for step in db.symbols.len {
        guard cur >= 0 && cur < db.symbols.len else { break; }
        if cur < st.sym_to_plan.len {
            let j: i64 = st.sym_to_plan[cur];
            if plan_matches_type_overload(db, st, i, j, ni, nsi, ai) { return true; }
        }
        let nxt = db.symbols[cur].next_overload;
        if nxt <= cur { break; }
        cur = nxt;
    }
    return false;
}

// Same-arity overloads that differ in their parameter types: named by
// those types, and resolved by them at each call (find_plan_by_node).
// Before the calls are checked, so that the checks resolve them as the
// emitter does.
fn mark_type_overloads(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        let n_i = st.plans[i].fn_node;
        let ni = trim_ascii_ws(text_of(db, db.nodes[n_i].span));
        let nsi = effective_fn_ns(db, n_i, st.plans[i].file_id);
        let ai = count_fn_params(db, n_i);
        let e = db.sym_index.get(hash(ni));
        var has_ovl = false;
        if e != null {
            let head: i32 = e;
            if head >= 0 {
                has_ovl = chain_has_type_overload(db, st, i, head, ni, nsi, ai);
            } else if head == SYM_IDX_COLLISION {
                for j in st.plans.len {
                    if plan_matches_type_overload(db, st, i, j, ni, nsi, ai) {
                        has_ovl = true;
                        break;
                    }
                }
            }
        }
        if has_ovl {
            set_overload_mono_name(db, st.plans[i]);
            st.plans[i].mangle_types = true;
        }
    }
}

// Whether the call names same-arity overloads (mangle_types) of its arity
// in its namespace (or any namespace if unqualified): find_plan_by_node found
// none it matches, or several.
fn calls_type_overload(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let raw_name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let fid = db.nodes[node_id].span.file_id;
    var resolved: u8[>..] = [];
    let name = if resolve_ns_alias_dyn(db, fid, raw_name, resolved) { resolved[..] } else { raw_name };
    let has_ns = slice_find(name, "::") >= 0;
    let bare = strip_ns_prefix(name);
    let want_ns = if has_ns {
        trim_ascii_ws(name[..slice_find(name, "::")])
    } else if fid >= 0 && fid < db.files.len {
        trim_ascii_ws(text_of(db, db.files[fid].ns_span))
    } else {
        ""
    };
    let argc = count_call_args(db, node_id);
    for i in st.plans.len {
        if !st.plans[i].mangle_types { continue; }
        let p_node = st.plans[i].fn_node;
        guard trim_ascii_ws(text_of(db, db.nodes[p_node].span)) == bare && fn_accepts_argc(db, p_node, argc) else {
            continue;
        }
        let pns = effective_fn_ns(db, p_node, st.plans[i].file_id);
        let same_ns = if has_ns { pns == want_ns } else { pns == want_ns || pns.len == 0 };
        if same_ns || !has_ns { return true; }
    }
    return false;
}

fn mark_overloads(db: const CompilerDb&, st: AnalysisState&) {
    for i in st.plans.len {
        if !st.plans[i].selected { continue; }
        let n_i = st.plans[i].fn_node;
        // A generic function is written only as its instances: it takes no
        // name an overload of it has (`fetch` beside `fetch<S>`, which takes
        // a function value besides the same parameters).
        if is_generic_template(db, n_i) { continue; }
        let ni = trim_ascii_ws(text_of(db, db.nodes[n_i].span));
        let nsi = effective_fn_ns(db, n_i, st.plans[i].file_id);
        let ai = count_fn_params(db, n_i);
        for j in st.plans.len {
            if i == j || !st.plans[j].selected { continue; }
            let n_j = st.plans[j].fn_node;
            if is_generic_template(db, n_j) { continue; }
            let nj = trim_ascii_ws(text_of(db, db.nodes[n_j].span));
            let nsj = effective_fn_ns(db, n_j, st.plans[j].file_id);
            if ni == nj && nsi == nsj {
                if ai == count_fn_params(db, n_j) {
                    if fn_param_types_equal(db, n_i, n_j) {
                        mark_skip(st.plans[i], "overload", db.nodes[n_i].span);
                    } else {
                        set_overload_mono_name(db, st.plans[i]);
                        st.plans[i].mangle_types = true;
                    }
                } else {
                    st.plans[i].mangle_arity = true;
                }
            }
        }
    }
}

fn collect_fn_callees(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32) {
    st.plans[plan_idx].callee_start = st.callees.len as i32;
    if !st.plans[plan_idx].skipped && st.plans[plan_idx].body_node >= 0 {
        plan_views_then_walk(db, st, plan_idx, true);
    }
    st.plans[plan_idx].callee_count = sub_i32(st.callees.len as i32, st.plans[plan_idx].callee_start);
}

recursive fn dfs_cycle(db: const CompilerDb&, st: AnalysisState&, idx: i32, stack: i32[>..<]&) {
    let vs = st.plans[idx].visit_state;
    if vs == 2 || !st.plans[idx].selected || st.plans[idx].skipped { return; }
    st.plans[idx].visit_state = 1;
    stack.push(idx);
    let c_start = st.plans[idx].callee_start;
    let c_count = st.plans[idx].callee_count;
    for k in c_count {
        let target = st.callees[add_i32(c_start, k)];
        if target < 0 || target >= st.plans.len { continue; }
        if st.plans[target].visit_state == 1 {
            var pos: i64 = -1;
            for si in stack.len {
                if stack[si] == target { pos = si; break; }
            }
            var has_rec_kw = st.plans[target].is_recursive || st.plans[idx].is_recursive;
            if pos >= 0 {
                for si in sub_i64(stack.len, pos) {
                    if st.plans[stack[add_i64(pos, si)]].is_recursive { has_rec_kw = true; }
                }
            }
            if !has_rec_kw {
                if pos >= 0 {
                    for si in sub_i64(stack.len, pos) {
                        let m = stack[add_i64(pos, si)];
                        mark_skip(st.plans[m], "recursion or call cycle", db.nodes[st.plans[m].fn_node].span);
                    }
                } else {
                    mark_skip(st.plans[idx], "recursion or call cycle", db.nodes[st.plans[idx].fn_node].span);
                    mark_skip(st.plans[target], "recursion or call cycle", db.nodes[st.plans[target].fn_node].span);
                }
            } else if pos >= 0 {
                for si in sub_i64(stack.len, pos) {
                    st.plans[stack[add_i64(pos, si)]].is_recursive = true;
                }
            }
        } else if st.plans[target].visit_state == 0 {
            dfs_cycle(db, st, target, stack);
        }
    }
    stack.pop();
    st.plans[idx].visit_state = 2;
}

// A caller of an extern fn skipped for its effects: --io is what it needs.
fn mark_skip_effects_caller(plan: FnPlan&, name: const u8[:], sp: Span) {
    var buf: u8[..256] = [];
    reason_push(buf, "calls extern fn ");
    let _ = push_one_line(buf, name);
    reason_push(buf, ", which has effects (use --io)");
    mark_skip(plan, buf[..], sp);
}

fn propagate_one_round(db: const CompilerDb&, st: AnalysisState&) -> bool {
    var changed = false;
    for i in st.plans.len {
        if !st.plans[i].selected || st.plans[i].skipped { continue; }
        let cs = st.plans[i].callee_start;
        let cc = st.plans[i].callee_count;
        for k in cc {
            let t = st.callees[add_i32(cs, k)];
            if t < 0 || t >= st.plans.len { continue; }
            // A function a constant the caller names calls: its skip, abort
            // or I/O leaves the constant out, and skips the caller naming it.
            let via = st.callee_via[add_i32(cs, k)];
            if via >= 0 {
                if mark_skip_const_call(db, st, i as i32, via) {
                    changed = true;
                    break;
                }
                continue;
            }
            if st.plans[t].skipped {
                let tname = trim_ascii_ws(text_of(db, db.nodes[st.plans[t].fn_node].span));
                let sp = db.nodes[st.plans[i].fn_node].span;
                if st.plans[t].skip_reason[..] == EXTERN_EFFECTS_REASON {
                    mark_skip_effects_caller(st.plans[i], tname, sp);
                } else {
                    mark_skip_callee(st.plans[i], "calls skipped fn ", tname, sp);
                }
                changed = true;
                break;
            }
            if st.plans[t].may_abort && !st.plans[i].may_abort {
                st.plans[i].may_abort = true;
                changed = true;
            }
            if st.plans[t].uses_io && !st.plans[i].uses_io {
                st.plans[i].uses_io = true;
                changed = true;
            }
        }
    }
    return changed;
}

// Skips the function at `i`, which names the call constant `via`, where a
// call of the constant's initializer is refused (call_const_problem).
fn mark_skip_const_call(db: const CompilerDb&, st: AnalysisState&, i: i32, via: i32) -> bool {
    var inner: u8[..256] = [];
    guard call_const_problem(db, st, via, inner, false, 0) else { return false; }
    var why: u8[..256] = [];
    reason_push(why, "constant ");
    let _ = push_one_line(why, trim_ascii_ws(text_of(db, db.symbols[via].name_span)));
    reason_push(why, ": ");
    reason_push(why, inner[..]);
    mark_skip(st.plans[i], why[..], db.nodes[st.plans[i].fn_node].span);
    return true;
}

recursive fn dfs_topo(st: AnalysisState&, idx: i32) {
    if !st.plans[idx].selected || st.plans[idx].skipped || st.plans[idx].visit_state == 2 { return; }
    st.plans[idx].visit_state = 1;
    let cs = st.plans[idx].callee_start;
    let cc = st.plans[idx].callee_count;
    for k in cc {
        let t = st.callees[add_i32(cs, k)];
        if t >= 0 && t < st.plans.len && st.plans[t].selected && !st.plans[t].skipped && st.plans[t].visit_state == 0 {
            dfs_topo(st, t);
        }
    }
    st.plans[idx].visit_state = 2;
    st.plans[idx].topo_order = st.topo.len as i32;
    st.topo.push(idx);
}

// Whether the function at `i` is written: selected and not skipped.
fn plan_is_written(st: const AnalysisState&, i: i32) -> bool {
    return i >= 0 && i < st.plans.len && st.plans[i].selected && !st.plans[i].skipped;
}

// The call cycles of several functions among those written (goose_spec.md
// §7.8): the strongly connected components of their call graph, by
// Tarjan's algorithm. Each function of one is recursive, whichever of
// them the keyword marks, and gets FnPlan.cycle.
fn find_cycles(st: AnalysisState&) {
    var index:    i32[>..]  = [];
    var low:      i32[>..]  = [];
    var on_stack: bool[>..] = [];
    var stack:    i32[>..]  = [];
    for i in st.plans.len {
        index.push(-1);
        low.push(-1);
        on_stack.push(false);
    }
    var counter: i32 = 0;
    for i in st.plans.len {
        if plan_is_written(st, i as i32) && index[i] < 0 {
            visit_cycles(st, i as i32, index, low, on_stack, stack, counter);
        }
    }
}

recursive fn visit_cycles(
    st:       AnalysisState&,
    v:        i32,
    index:    i32[>..]&,
    low:      i32[>..]&,
    on_stack: bool[>..]&,
    stack:    i32[>..]&,
    counter:  i32&,
) {
    index[v] = counter;
    low[v] = counter;
    counter = inc_i32(counter);
    stack.push(v);
    on_stack[v] = true;
    let cs = st.plans[v].callee_start;
    for k in st.plans[v].callee_count {
        let w = st.callees[add_i32(cs, k)];
        if !plan_is_written(st, w) { continue; }
        if index[w] < 0 {
            visit_cycles(st, w, index, low, on_stack, stack, counter);
            low[v] = min(low[v], low[w]);
        } else if on_stack[w] {
            low[v] = min(low[v], index[w]);
        }
    }
    if low[v] == index[v] { pop_cycle(st, v, on_stack, stack); }
}

// Pops the component Tarjan's stack holds from its root `v` up, and marks
// it a cycle where it has several functions: FnPlan.cycle, the least plan
// index in it.
fn pop_cycle(st: AnalysisState&, v: i32, on_stack: bool[>..]&, stack: i32[>..]&) {
    var start = dec_i64(stack.len);
    for step in stack.len {
        if start <= 0 || stack[start] == v { break; }
        start = dec_i64(start);
    }
    let n = sub_i64(stack.len, start);
    var least = v;
    for k in n { least = min(least, stack[add_i64(start, k)]); }
    for k in n {
        let m = stack[add_i64(start, k)];
        on_stack[m] = false;
        if n > 1 {
            st.plans[m].cycle = least;
            st.plans[m].is_recursive = true;
        }
    }
    stack.resize(start);
}

fn assign_may_abort(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    if (db.nodes[node_id].flags & ASSIGN_FLAG_INDEX) != 0 { return true; }
    if place_has_index(db, assign_path_place(db, node_id)) { return true; }
    let op = db.nodes[node_id].op_tok;
    if (op == TOK_DIVEQ || op == TOK_MODEQ) && !is_float_ty(db.nodes[node_id].ty_kind) { return true; }
    if st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind) {
        return op == TOK_PLUSEQ || op == TOK_MINUSEQ || op == TOK_MULEQ || op == TOK_INC || op == TOK_DEC;
    }
    return false;
}

fn call_node_may_abort(db: const CompilerDb&, st: const AnalysisState&, plan_fn: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
    let base = strip_ns_prefix(name);
    if k == AstKind.CallExpr {
        if name == "assert" || io_builtin_needs_io(name) { return true; }
        if base == "div_euclid" || base == "rem" || base == "abort" || base == "panic" {
            return true;
        }
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(name) {
        if name == "pop" || name == "pop_n" || name == "resize" || name == "move_from" { return true; }
        if (name == "push" || name == "append") && recv_is_bounded_buf(db, plan_fn, db.nodes[node_id].first) {
            return true;
        }
    }
    let idx = find_plan_by_node(db, st, node_id);
    return idx >= 0 && idx < st.plans.len && st.plans[idx].may_abort;
}

fn node_self_may_abort(db: const CompilerDb&, st: const AnalysisState&, plan_fn: i32, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.IndexExpr || k == AstKind.SliceExpr { return true; }
    if k == AstKind.AssignStmt { return assign_may_abort(db, st, node_id) || assign_fit_cap(db, node_id) >= 0; }
    if k == AstKind.LetDecl { return let_fit_cap(db, node_id) >= 0; }
    if k == AstKind.ReturnStmt { return return_needs_fit(db, node_id); }
    if k == AstKind.StructLit { return lit_needs_fit(db, node_id); }
    if k == AstKind.BinaryExpr {
        let op = db.nodes[node_id].op_tok;
        // Float `/` and `%` never abort (goose_spec.md §6.1).
        let int_div = (op == TOK_DIV || op == TOK_MOD) && !is_float_ty(db.nodes[node_id].ty_kind);
        return int_div || (st.debug_mode && is_debug_checked_bin(op, db.nodes[node_id].ty_kind));
    }
    if k == AstKind.UnaryExpr {
        return db.nodes[node_id].op_tok == TOK_MINUS && st.debug_mode && is_signed_ty(db.nodes[node_id].ty_kind);
    }
    if k == AstKind.CastExpr {
        return st.debug_mode && db.nodes[node_id].cast_mode == CastMode.CheckedAs && !is_float_ty(db.nodes[node_id].ty_kind);
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr {
        return call_node_may_abort(db, st, plan_fn, node_id) || call_needs_fit(db, st, node_id);
    }
    return false;
}

// Whether an integer `/` or `%` divides by a constant other than 0 and -1
// (a literal, or a named constant), which never aborts in a release build
// (goose_spec.md §6.2): neither by zero nor `MIN / -1`.
fn divisor_never_aborts(db: const CompilerDb&, node_id: i32) -> bool {
    let op = db.nodes[node_id].op_tok;
    guard op == TOK_DIV || op == TOK_MOD else { return false; }
    let c0 = db.nodes[node_id].first;
    let d = if c0 >= 0 { db.nodes[c0].next } else { -1 };
    guard d >= 0 && d < db.nodes.len else { return false; }
    let k = db.nodes[d].kind;
    let raw = trim_ascii_ws(text_of(db, db.nodes[d].span));
    if k == AstKind.IntLit {
        let v, ok = eval_int_literal_str(raw);
        return ok && v != 0;
    }
    if k == AstKind.CharLit {
        let v, ok = eval_char_literal_str(raw);
        return ok && v != 0;
    }
    guard k == AstKind.Ident else { return false; }
    let sym = find_symbol_in_file(db, db.nodes[d].span.file_id, raw);
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].has_const && db.symbols[sym].is_const_global else { return false; }
    let v = db.symbols[sym].const_val;
    return v != 0 && v != 0xFFFFFFFFFFFFFFFF;
}

// Whether a node may itself abort with another abort than an index, a
// slice, a capacity or a buffer operation out of bounds (Abort.outOfBounds,
// node_self_may_abort): a division, a checked operation, `assert`, `abort`,
// a call of a function that may abort.
fn node_self_may_abort_besides_bounds(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    let k = db.nodes[node_id].kind;
    if k == AstKind.BinaryExpr && !st.debug_mode && divisor_never_aborts(db, node_id) { return false; }
    if k == AstKind.BinaryExpr || k == AstKind.UnaryExpr || k == AstKind.CastExpr {
        return node_self_may_abort(db, st, -1, node_id);
    }
    guard k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { return false; }
    guard k == AstKind.CallExpr || !is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) else { return false; }
    return call_node_may_abort(db, st, -1, node_id);
}

// Whether evaluating a subtree may abort with another abort than out of
// bounds (node_self_may_abort_besides_bounds). Where two checks can only
// fail out of bounds, either order gives the same result.
recursive fn subtree_may_abort_besides_bounds(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_may_abort(db, st, node_id) else { return false; }
    if node_self_may_abort_besides_bounds(db, st, node_id) { return true; }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if subtree_may_abort_besides_bounds(db, st, child) { return true; }
        child = db.nodes[child].next;
    }
    return false;
}

recursive fn compute_node_abort(db: const CompilerDb&, st: AnalysisState&, plan_fn: i32, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_id < st.node_abort.len {
        let cached = st.node_abort[node_id];
        if cached != NODE_ABORT_UNKNOWN { return cached == NODE_ABORT_MAY; }
    }
    var aborts = node_self_may_abort(db, st, plan_fn, node_id);
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if compute_node_abort(db, st, plan_fn, child) { aborts = true; }
        child = db.nodes[child].next;
    }
    if node_id < st.node_abort.len {
        st.node_abort[node_id] = if aborts { NODE_ABORT_MAY } else { NODE_ABORT_PURE };
    }
    return aborts;
}

fn fill_node_abort_cache(db: const CompilerDb&, st: AnalysisState&) {
    st.node_abort.clear();
    for i in db.nodes.len { st.node_abort.push(NODE_ABORT_UNKNOWN); }
    for i in st.plans.len {
        if st.plans[i].selected && !st.plans[i].skipped && st.plans[i].body_node >= 0 {
            compute_node_abort(db, st, st.plans[i].fn_node, st.plans[i].body_node);
        }
    }
}

fn node_may_abort(db: const CompilerDb&, st: const AnalysisState&, node_id: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len else { return false; }
    if node_id < st.node_abort.len {
        let cached = st.node_abort[node_id];
        if cached != NODE_ABORT_UNKNOWN {
            return cached == NODE_ABORT_MAY;
        }
    }
    return false;
}

// --- Global mutable variables (goose_spec.md §11.1) -------------------
//
// A `var` global is a variable of the program's outermost scope, which a
// function may read and write. hiss threads one through the functions that
// use it, in their own bodies or in the functions they call
// (plan_globals): such a function takes the global as a parameter after
// its own, and one it writes it also gives back, after its results and
// mutable references, as it gives back a mutable reference parameter. A
// call passes the caller's value and binds what comes back. A global is
// threaded where its value is Goose's: the program starts it at its
// initializer's value, which the module declares (`def counter'init`),
// and no thread_fn and no global's initializer touches it. Its type holds
// no array, slice or reference, so nothing views it but a reference
// argument, which the call checks (check_global_alias_args).

// The index in st.gvars of a symbol that is a `var` global, or -1.
fn gvar_index(st: const AnalysisState&, sym: i32) -> i32 {
    guard sym >= 0 else { return -1; }
    for i in st.gvars.len {
        if st.gvars[i].sym == sym { return i as i32; }
    }
    return -1;
}

// Whether hiss threads the global at index `g` (gvar_problem).
fn gvar_threaded(st: const AnalysisState&, g: i32) -> bool {
    return g >= 0 && g < st.gvars.len && st.gvars[g].why.len == 0;
}

// A global's name without its namespace, as the functions that use it
// write it and as hiss binds it.
fn global_leaf(db: const CompilerDb&, sym: i32) -> const u8[:] {
    return text_of(db, global_leaf_span(db, sym));
}

fn gvar_word(st: const AnalysisState&, pidx: i32, g: i32) -> i64 {
    return add_i64(pidx * st.g_words, g / 64);
}

fn gvar_bit(g: i32) -> u64 {
    return (1 as u64) << ((g % 64) as u64);
}

// Whether the plan uses the global at index `g`: reads or writes it, in its
// body or in a function it calls.
fn plan_uses_global(st: const AnalysisState&, pidx: i32, g: i32) -> bool {
    guard st.g_words > 0 && pidx >= 0 && pidx < st.plans.len && g >= 0 && g < st.gvars.len else { return false; }
    return (st.g_uses[gvar_word(st, pidx, g)] & gvar_bit(g)) != 0;
}

// Whether the plan writes the global at index `g`, in its body or in a
// function it calls.
fn plan_writes_global(st: const AnalysisState&, pidx: i32, g: i32) -> bool {
    guard st.g_words > 0 && pidx >= 0 && pidx < st.plans.len && g >= 0 && g < st.gvars.len else { return false; }
    return (st.g_writes[gvar_word(st, pidx, g)] & gvar_bit(g)) != 0;
}

// How many globals the plan takes as parameters (plan_uses_global).
fn plan_global_count(st: const AnalysisState&, pidx: i32) -> i32 {
    var n: i32 = 0;
    for g in st.gvars.len {
        if plan_uses_global(st, pidx, g as i32) { n = inc_i32(n); }
    }
    return n;
}

// How many globals the plan gives back (plan_writes_global).
fn plan_global_out_count(st: const AnalysisState&, pidx: i32) -> i32 {
    var n: i32 = 0;
    for g in st.gvars.len {
        if plan_writes_global(st, pidx, g as i32) { n = inc_i32(n); }
    }
    return n;
}

// The values a call of the plan gives back besides its results: its
// mutable reference parameters, then the globals it writes.
fn plan_out_count(st: const AnalysisState&, pidx: i32) -> i32 {
    guard pidx >= 0 && pidx < st.plans.len else { return 0; }
    return add_i32(st.plans[pidx].mut_ref_count, plan_global_out_count(st, pidx));
}

// What the call `node_id` of the plan `pidx` gives back besides its
// results (plan_out_count): a buffer method's plan, found by name, threads
// no globals (is_buf_method_call).
fn call_out_count(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, pidx: i32) -> i32 {
    guard pidx >= 0 && pidx < st.plans.len else { return 0; }
    return if is_buf_method_call(db, node_id) { st.plans[pidx].mut_ref_count } else { plan_out_count(st, pidx) };
}

fn set_global_use(st: AnalysisState&, pidx: i32, g: i32, writes: bool) {
    guard g >= 0 && st.g_words > 0 else { return; }
    let w = gvar_word(st, pidx, g);
    st.g_uses[w] = st.g_uses[w] | gvar_bit(g);
    if writes { st.g_writes[w] = st.g_writes[w] | gvar_bit(g); }
}

// The global an identifier names, as an index into st.gvars, or -1: the
// symbol the HIR pass resolved it to, or, where it did not resolve names
// (a monomorphized copy, a parameter's default, which names no local,
// goose_spec.md §7.1: `by_name`), the global of its name.
fn ident_gvar(db: const CompilerDb&, st: const AnalysisState&, pidx: i32, node_id: i32, by_name: bool = false) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len && db.nodes[node_id].kind == AstKind.Ident else { return -1; }
    var sym = db.nodes[node_id].ref_sym;
    if sym < 0 && (by_name || (pidx >= 0 && st.plans[pidx].is_mono)) {
        let sp = db.nodes[node_id].span;
        sym = find_symbol_in_file(db, sp.file_id, trim_ascii_ws(text_of(db, sp)));
    }
    return gvar_index(st, sym);
}

// The globals an assignment's targets are rooted at, which no declaration
// in scope at it takes (`counter += 1`, `gp.x = 3`), recorded as written.
fn mark_assign_globals(db: const CompilerDb&, st: AnalysisState&, pidx: i32, node_id: i32) {
    let lhs = text_of(db, db.nodes[node_id].span);
    let fid = db.nodes[node_id].span.file_id;
    var at: i64 = 0;
    for step in inc_i64(lhs.len) {
        guard at <= lhs.len else { break; }
        let root, _, next = next_assign_target(lhs, at);
        if root.len > 0 && decl_in_scope(db, node_id, root) < 0 {
            set_global_use(st, pidx, gvar_index(st, find_symbol_in_file(db, fid, root)), true);
        }
        at = next;
    }
}

// The body of a function, whether or not check_fn_header has looked at it.
fn fn_body_of(db: const CompilerDb&, fn_node: i32) -> i32 {
    var child = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.Block { return child; }
        child = db.nodes[child].next;
    }
    return -1;
}

// A buffer method on a growable or limited array (`xs.push(v)`,
// goose_spec.md §4.2), which hiss writes as one (emit/lean.goose,
// is_buf_recv_node), not as a call of a function of its name, which
// find_plan_by_node may find by name alone.
fn is_buf_method_call(db: const CompilerDb&, node_id: i32) -> bool {
    guard db.nodes[node_id].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) else { return false; }
    let recv = db.nodes[node_id].first;
    guard recv >= 0 && recv < db.nodes.len else { return false; }
    let tk = db.nodes[recv].ty_kind;
    return tk == TyKind.ByteBuf || tk == TyKind.GrowVec || tk == TyKind.GrowShrinkVec || tk == TyKind.BoundedVec
        || (db.nodes[recv].flags & IDENT_FLAG_BUF) != 0;
}

// What a call adds to the globals of plan `pidx`: its callee (onto
// `callees`); the roots of the places it gives to mutable parameters,
// written; and the defaults it leaves out, which are evaluated at it
// (goose_spec.md §7.1).
fn scan_call_globals(db: const CompilerDb&, st: AnalysisState&, pidx: i32, call: i32, callees: i32[>..]&) {
    guard !is_buf_method_call(db, call) else { return; }
    let c = find_plan_by_node(db, st, call);
    guard c >= 0 && c < st.plans.len else { return; }
    callees.push(c);
    let argc = count_call_args(db, call);
    var p = db.nodes[st.plans[c].fn_node].first;
    var a = db.nodes[call].first;
    var pi: i32 = 0;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl {
            if pi < argc && a >= 0 && is_mut_ref_param_node(db, p) {
                set_global_use(st, pidx, ident_gvar(db, st, pidx, mut_arg_root(db, a)), true);
            }
            if pi >= argc && db.nodes[p].first >= 0 { scan_globals(db, st, pidx, db.nodes[p].first, callees, true); }
            pi = inc_i32(pi);
            if a >= 0 { a = db.nodes[a].next; }
        }
        p = db.nodes[p].next;
    }
}

// Records in plan `pidx`'s bits the globals a subtree of its body names,
// and those it writes: the root of an assignment target, of a buffer
// method's receiver, of a `for &x` loop's array, of a place given to a
// mutable parameter. Each function it calls goes onto `callees`. A
// default's names are found `by_name` (ident_gvar).
recursive fn scan_globals(db: const CompilerDb&, st: AnalysisState&, pidx: i32, node_id: i32, callees: i32[>..]&, by_name: bool = false) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if k == AstKind.Ident { set_global_use(st, pidx, ident_gvar(db, st, pidx, node_id, by_name), false); }
    if k == AstKind.AssignStmt { mark_assign_globals(db, st, pidx, node_id); }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) {
        set_global_use(st, pidx, ident_gvar(db, st, pidx, place_root(db, db.nodes[node_id].first)), true);
    }
    if k == AstKind.ForStmt && for_ref_binder(db, node_id).len > 0 {
        set_global_use(st, pidx, ident_gvar(db, st, pidx, place_root(db, db.nodes[node_id].first)), true);
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { scan_call_globals(db, st, pidx, node_id, callees); }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        scan_globals(db, st, pidx, child, callees, by_name);
        child = db.nodes[child].next;
    }
}

fn is_thread_fn_plan(db: const CompilerDb&, st: const AnalysisState&, pidx: i32) -> bool {
    return (db.nodes[st.plans[pidx].fn_node].mod_flags & FN_MOD_THREAD_FN) != 0;
}

// The `var` globals of the program, declared at the top of a file.
fn collect_gvars(db: const CompilerDb&, st: AnalysisState&) {
    st.gvars.clear();
    for i in db.symbols.len {
        guard is_var_global_sym(db, i as i32) else { continue; }
        let decl = db.symbols[i].decl_node;
        guard decl >= 0 && decl < db.nodes.len && db.nodes[decl].kind == AstKind.LetDecl else { continue; }
        let parent = db.nodes[decl].parent;
        guard parent >= 0 && parent < db.nodes.len && db.nodes[parent].kind == AstKind.Module else { continue; }
        st.gvars.push(GlobalVar { sym: i as i32 });
    }
}

// The functions the initializers of the program's globals call
// (goose_spec.md §11.1: they run before `main`), onto `out`; a global an
// initializer gives to a mutable parameter is written then, and marked so.
recursive fn scan_init_calls(db: const CompilerDb&, st: AnalysisState&, node_id: i32, out: i32[>..]&) {
    guard node_id >= 0 && node_id < db.nodes.len else { return; }
    let k = db.nodes[node_id].kind;
    if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && !is_buf_method_call(db, node_id) {
        let c = find_plan_by_node(db, st, node_id);
        if c >= 0 && c < st.plans.len {
            out.push(c);
            var p = db.nodes[st.plans[c].fn_node].first;
            var a = db.nodes[node_id].first;
            for step in db.nodes.len {
                guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
                let g = ident_gvar(db, st, -1, mut_arg_root(db, a));
                if g >= 0 && is_mut_ref_param_node(db, p) && st.gvars[g].why.len == 0 {
                    copy_bounded_str(st.gvars[g].why, "written while the globals are initialized");
                }
                p = db.nodes[p].next;
                a = db.nodes[a].next;
            }
        }
    }
    var child = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        scan_init_calls(db, st, child, out);
        child = db.nodes[child].next;
    }
}

fn collect_init_calls(db: const CompilerDb&, st: AnalysisState&, out: i32[>..]&) {
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            if k == AstKind.ConstDecl || k == AstKind.LetDecl { scan_init_calls(db, st, db.nodes[cur].first, out); }
            cur = db.nodes[cur].next;
        }
    }
}

// Each plan's callees, as plan_globals found them: `starts` and `counts`
// into `list`.
struct GlobalCalls {
    starts: i32[>..]&,
    counts: i32[>..]&,
    list:   i32[>..]&,
}

// Scans the bodies of the plans on `work`, and of the functions they call,
// for the globals they name (scan_globals).
fn scan_plan_bodies(db: const CompilerDb&, st: AnalysisState&, work: i32[>..]&, gc: GlobalCalls&) {
    var done: bool[>..] = [];
    for i in st.plans.len { done.push(false); }
    var head: i64 = 0;
    for step in add_i64(add_i64(st.plans.len, db.nodes.len), 1) {
        guard head < work.len else { break; }
        let p = work[head];
        head = inc_i64(head);
        guard p >= 0 && p < st.plans.len && !done[p] else { continue; }
        done[p] = true;
        gc.starts[p] = gc.list.len as i32;
        let body = fn_body_of(db, st.plans[p].fn_node);
        if body >= 0 { scan_globals(db, st, p, body, gc.list); }
        gc.counts[p] = sub_i32(gc.list.len as i32, gc.starts[p]);
        for k in gc.counts[p] {
            let c = gc.list[add_i32(gc.starts[p], k)];
            if !done[c] { work.push(c); }
        }
    }
}

// Each plan's globals take in its callees' (plan_uses_global and
// plan_writes_global say what its body or a function it calls does), to a
// fixed point.
fn close_plan_globals(st: AnalysisState&, gc: const GlobalCalls&) {
    for round in add_i64(st.plans.len, 2) {
        var changed = false;
        for p in st.plans.len {
            for k in gc.counts[p] {
                let c = gc.list[add_i32(gc.starts[p], k)];
                for w in st.g_words {
                    let pw = add_i64(p * st.g_words, w);
                    let cw = add_i64(c * st.g_words, w);
                    let u = st.g_uses[pw] | st.g_uses[cw];
                    let wr = st.g_writes[pw] | st.g_writes[cw];
                    if u != st.g_uses[pw] || wr != st.g_writes[pw] { changed = true; }
                    st.g_uses[pw] = u;
                    st.g_writes[pw] = wr;
                }
            }
        }
        if !changed { break; }
    }
}

// Which globals each function uses and writes, before the bodies are
// walked (their checks ask what a call does to globals): the functions
// translated, the thread_fns and the functions the globals' initializers
// call, and what each calls, to a fixed point. Then why a global is not
// threaded: gvar_problem, a thread_fn that reaches it (a thread program
// has globals of its own, goose_spec.md §11.2), or an initializer that
// may write it before `main` starts.
fn plan_globals(db: const CompilerDb&, st: AnalysisState&) {
    collect_gvars(db, st);
    st.g_uses.clear();
    st.g_writes.clear();
    st.g_words = (st.gvars.len + 63) / 64;
    guard st.g_words > 0 else { return; }
    for i in st.plans.len * st.g_words {
        st.g_uses.push(0);
        st.g_writes.push(0);
    }
    var starts: i32[>..] = [];
    var counts: i32[>..] = [];
    var list:   i32[>..] = [];
    var work:   i32[>..] = [];
    for i in st.plans.len {
        starts.push(0);
        counts.push(0);
        if st.plans[i].selected || is_thread_fn_plan(db, st, i as i32) { work.push(i as i32); }
    }
    var inits: i32[>..] = [];
    collect_init_calls(db, st, inits);
    for c in inits { work.push(c); }
    var gc = GlobalCalls { starts: starts, counts: counts, list: list };
    scan_plan_bodies(db, st, work, gc);
    close_plan_globals(st, gc);
    var why: u8[..256] = [];
    for g in st.gvars.len {
        if st.gvars[g].why.len == 0 && gvar_problem(db, st, g as i32, why) { st.gvars[g].why = why; }
    }
    for c in inits { mark_globals_of(db, st, c, true, "written while the globals are initialized, by "); }
    for i in st.plans.len {
        if is_thread_fn_plan(db, st, i as i32) { mark_globals_of(db, st, i as i32, false, "used by thread_fn "); }
    }
}

// Marks the globals plan `pidx` uses (`writes`: writes) as not threaded,
// why being `prefix` and the function's name.
fn mark_globals_of(db: const CompilerDb&, st: AnalysisState&, pidx: i32, writes: bool, prefix: const u8[:]) {
    for g in st.gvars.len {
        let hit = if writes { plan_writes_global(st, pidx, g as i32) } else { plan_uses_global(st, pidx, g as i32) };
        guard hit && st.gvars[g].why.len == 0 else { continue; }
        var why: u8[..256] = [];
        reason_push(why, prefix);
        let _ = push_one_line(why, trim_ascii_ws(text_of(db, db.nodes[st.plans[pidx].fn_node].span)));
        st.gvars[g].why = why;
    }
}

// Whether a type holds no array, slice or reference anywhere: a scalar, an
// enum or a struct of such fields, whose value nothing views but a
// reference to it.
recursive fn flat_global_ty(db: const CompilerDb&, td: TypeDesc, depth: i32) -> bool {
    guard depth < 16 && !td.is_ref else { return false; }
    if is_scalar_ty_kind(td.kind) { return true; }
    guard (td.kind == TyKind.Struct || td.kind == TyKind.Enum) && td.sym_id >= 0 && td.sym_id < db.symbols.len else { return false; }
    let decl = db.symbols[td.sym_id].decl_node;
    if td.kind == TyKind.Struct { return struct_is_supported(db, td.sym_id, 0) && fields_flat(db, decl, inc_i32(depth)); }
    guard enum_is_supported(db, td.sym_id, 0) else { return false; }
    var v = db.nodes[decl].first;
    for step in db.nodes.len {
        guard v >= 0 && v < db.nodes.len else { break; }
        if !fields_flat(db, v, inc_i32(depth)) { return false; }
        v = db.nodes[v].next;
    }
    return true;
}

// Whether every field a node declares (a struct's, a variant's payload)
// is of a flat type (flat_global_ty).
recursive fn fields_flat(db: const CompilerDb&, node_id: i32, depth: i32) -> bool {
    guard node_id >= 0 && node_id < db.nodes.len && depth < 16 else { return false; }
    var f = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl && (db.nodes[f].extra_flags & PARAM_FLAG_PAD_FIELD) == 0 {
            let fsp = db.nodes[f].aux_span;
            if !flat_global_ty(db, parse_type_desc(db, text_of(db, fsp), fsp.file_id), depth) { return false; }
        }
        f = db.nodes[f].next;
    }
    return true;
}

// Whether another declaration a module may hold has the global's name
// without its namespace: two globals, or a global and a function, a type
// or a constant. A function taking the global binds that name, which
// would hide the other in it.
fn global_name_shared(db: const CompilerDb&, sym: i32) -> bool {
    let leaf = global_leaf(db, sym);
    for i in db.symbols.len {
        guard i as i32 != sym else { continue; }
        let k = db.symbols[i].kind;
        guard k == SymKind.ConstSym || k == SymKind.FnSym || k == SymKind.StructSym || k == SymKind.EnumSym || k == SymKind.TypeAliasSym else { continue; }
        if strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[i].name_span))) == leaf { return true; }
    }
    return false;
}

// Why hiss does not thread a global, in `why`: its type is not flat
// (flat_global_ty); its initializer is not a value hiss writes in a `def`
// (const_init_problem: a call, another global), or, without one, the
// default value is not Lean's; another declaration has its name
// (global_name_shared). False if it threads it.
fn gvar_problem(db: const CompilerDb&, st: const AnalysisState&, g: i32, why: u8[..256]&) -> bool {
    why.clear();
    let sym = st.gvars[g].sym;
    let decl = db.symbols[sym].decl_node;
    if db.nodes[decl].op_tok == TOK_REBIND { reason_push(why, "reference binding .="); return true; }
    let td = var_global_ty(db, sym);
    let tsp = db.symbols[sym].type_span;
    let raw = trim_ascii_ws(text_of(db, tsp));
    if td.array_kind == ArrayKind.Slice || !flat_global_ty(db, td, 0) {
        reason_push(why, "of a type that holds an array, a slice or a reference, or that hiss does not translate");
        if raw.len > 0 { reason_push(why, ": "); let _ = push_one_line(why, raw); }
        return true;
    }
    let rhs = db.nodes[decl].first;
    if rhs >= 0 {
        var stack: i32[..32] = [];
        // A call in a global's initializer is no call constant: refused, as
        // before call constants (calls_ok false).
        if const_init_problem(db, rhs, st.debug_mode, stack, why, 0, false) >= 0 { return true; }
    } else if !default_value_is_exact(db, td, 0) {
        reason_push(why, "without an initializer, whose default value Lean does not give");
        return true;
    }
    if global_name_shared(db, sym) {
        why.clear();
        reason_push(why, "whose name another declaration has");
        return true;
    }
    why.clear();
    return false;
}

// A skip for a global hiss does not thread: `prefix`, its name, and why;
// or, in a monomorphized copy of a generic function, whose names the HIR
// pass did not resolve, that it is one.
fn mark_skip_global(st: const AnalysisState&, plan: FnPlan&, prefix: const u8[:], name: const u8[:], g: i32, sp: Span) {
    var buf: u8[..256] = [];
    reason_push(buf, prefix);
    let _ = push_one_line(buf, name);
    if g >= 0 && g < st.gvars.len && st.gvars[g].why.len > 0 {
        reason_push(buf, ": ");
        reason_push(buf, st.gvars[g].why[..]);
    } else if plan.is_mono {
        reason_push(buf, ": in a monomorphized copy of a generic function");
    }
    mark_skip(plan, buf[..], sp);
}

// A global's name in a function: one hiss threads, named as the function's
// parameter for it is, without its namespace. A local of the name hides
// the global (the HIR pass resolved the identifier to it).
fn check_global_ident(db: const CompilerDb&, st: AnalysisState&, plan: FnPlan&, node_id: i32, sym: i32, txt: const u8[:]) -> bool {
    let sp = db.nodes[node_id].span;
    let rs = db.nodes[node_id].ref_sym;
    if !plan.is_mono && rs >= 0 && rs < db.symbols.len && !sym_is_global_kind(db.symbols[rs].kind) { return true; }
    let g = gvar_index(st, if !plan.is_mono && rs >= 0 { rs } else { sym });
    guard gvar_threaded(st, g) && !plan.is_mono else {
        mark_skip_global(st, plan, "global mutable variable ", txt, g, sp);
        return false;
    }
    guard slice_find(txt, "::") < 0 else {
        mark_skip_callee(plan, "global mutable variable named with its namespace: ", txt, sp);
        return false;
    }
    return true;
}

// An assignment to a global: to one hiss threads, named without its
// namespace, as a variable of the function (check_assign_stmt goes on).
fn check_global_assign(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let sp = db.nodes[node_id].span;
    let lhs = text_of(db, sp);
    var at: i64 = 0;
    for step in inc_i64(lhs.len) {
        guard at <= lhs.len else { break; }
        let root, _, next = next_assign_target(lhs, at);
        let sym = if root.len > 0 && decl_in_scope(db, node_id, root) < 0 { find_symbol_in_file(db, sp.file_id, root) } else { -1 };
        if is_var_global_sym(db, sym) {
            let g = gvar_index(st, sym);
            guard gvar_threaded(st, g) && !plan.is_mono else {
                mark_skip_global(st, plan, "assignment to global mutable variable ", root, g, sp);
                return false;
            }
            guard slice_find(root, "::") < 0 else {
                mark_skip_callee(plan, "global mutable variable named with its namespace: ", root, sp);
                return false;
            }
        }
        at = next;
    }
    return true;
}

// A `let` of a reference type bound to a place in a global (`let r: const
// i64& = counter`), which hiss binds as a copy: a write to the global
// after it, a call's too, would not be seen through it. Skips the
// function. (`let r = &counter` reads the global at each use, plan_views.)
fn check_global_ref_let(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, node_id: i32) -> bool {
    let rhs = db.nodes[node_id].first;
    guard rhs >= 0 && slice_find(text_of(db, db.nodes[node_id].aux_span), "&") >= 0 else { return true; }
    let g = ident_gvar(db, st, -1, place_root(db, rhs));
    guard g >= 0 else { return true; }
    mark_skip_callee(plan, "reference to a global mutable variable bound to a variable: ", global_leaf(db, st.gvars[g].sym), db.nodes[node_id].span);
    return false;
}

// Whether a function declares `name`: a parameter, or a `let`, loop binder
// or match binder of its body.
fn fn_declares_name(db: const CompilerDb&, fn_node: i32, name: const u8[:]) -> bool {
    var p = db.nodes[fn_node].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl && trim_ascii_ws(text_of(db, db.nodes[p].span)) == name { return true; }
        p = db.nodes[p].next;
    }
    return subtree_declares_name(db, fn_body_of(db, fn_node), name);
}

// What a function taking globals must not do: declare a variable of a
// global's name, which would hide the parameter hiss binds for it (Lean
// refuses to shadow it, and hiss would pass the variable on). It gives
// back no reference (check_return_types), and a slice it gives back views
// no global, whose type holds no array (flat_global_ty).
fn check_plan_globals(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32) -> bool {
    guard plan_global_count(st, plan_idx) > 0 else { return true; }
    let fn_node = st.plans[plan_idx].fn_node;
    let sp = db.nodes[fn_node].span;
    for g in st.gvars.len {
        guard plan_uses_global(st, plan_idx, g as i32) else { continue; }
        let leaf = global_leaf(db, st.gvars[g].sym);
        if fn_declares_name(db, fn_node, leaf) {
            mark_skip_callee(st.plans[plan_idx], "global mutable variable hidden by a variable of its name: ", leaf, sp);
            return false;
        }
    }
    return true;
}

// A call of a function that uses globals: an argument given by reference
// that is rooted at a global the callee uses is the global twice, once
// through the reference and once as hiss threads it, unless the callee
// only reads both (goose_spec.md §7.2). Skips the caller.
fn check_global_alias_args(db: const CompilerDb&, st: const AnalysisState&, plan: FnPlan&, call: i32, callee_idx: i32) -> bool {
    var p = db.nodes[st.plans[callee_idx].fn_node].first;
    var a = db.nodes[call].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        let psp = db.nodes[p].aux_span;
        let ptd = parse_type_desc(db, text_of(db, psp), psp.file_id);
        let g = if ptd.is_ref || ptd.array_kind == ArrayKind.Slice { ident_gvar(db, st, -1, mut_arg_root(db, a)) } else { -1 };
        let both = g >= 0 && plan_uses_global(st, callee_idx, g) && (plan_writes_global(st, callee_idx, g) || is_mut_ref_param(ptd));
        if both {
            mark_skip_callee(plan, "global mutable variable given by reference to a function that uses it: ", trim_ascii_ws(text_of(db, db.nodes[a].span)), db.nodes[a].span);
            return false;
        }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
    return true;
}

// The plan a call calls if globals are threaded at all, or -1. A buffer
// method calls none (is_buf_method_call).
fn global_callee(db: const CompilerDb&, st: const AnalysisState&, call: i32) -> i32 {
    guard st.g_words > 0 && call >= 0 && call < db.nodes.len else { return -1; }
    let k = db.nodes[call].kind;
    guard (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && !is_buf_method_call(db, call) else { return -1; }
    return find_plan_by_node(db, st, call);
}

// Whether a call's callee uses (`writes`: writes) the global the functions
// name `name`: the call reads (writes) it, as hiss passes it (binds what
// comes back).
fn call_global_named(db: const CompilerDb&, st: const AnalysisState&, call: i32, name: const u8[:], writes: bool) -> bool {
    let c = global_callee(db, st, call);
    guard c >= 0 else { return false; }
    for g in st.gvars.len {
        let hit = if writes { plan_writes_global(st, c, g as i32) } else { plan_uses_global(st, c, g as i32) };
        if hit && global_leaf(db, st.gvars[g].sym) == name { return true; }
    }
    return false;
}

// The globals a call's callee writes, by the name the functions give them,
// onto `out` (collect_written_names).
fn push_call_global_writes(db: const CompilerDb&, st: const AnalysisState&, call: i32, out: u8[..64][>..]&) {
    let c = global_callee(db, st, call);
    guard c >= 0 else { return; }
    for g in st.gvars.len {
        if plan_writes_global(st, c, g as i32) { push_unique_name64(out, global_leaf(db, st.gvars[g].sym)); }
    }
}

// Whether a plan takes the global the functions name `name`.
fn plan_takes_global_named(db: const CompilerDb&, st: const AnalysisState&, pidx: i32, name: const u8[:]) -> bool {
    for g in st.gvars.len {
        if plan_uses_global(st, pidx, g as i32) && global_leaf(db, st.gvars[g].sym) == name { return true; }
    }
    return false;
}

// Whether a symbol is a `var` global hiss does not thread (gvar_problem):
// a function naming it is skipped.
fn is_unthreaded_global(db: const CompilerDb&, st: const AnalysisState&, sym_id: i32) -> bool {
    guard sym_id >= 0 && sym_id < db.symbols.len else { return false; }
    let sym = db.symbols[sym_id];
    if sym.kind == SymKind.LocalSym && sym.is_var && sym.scope_depth == 0 { return true; }
    guard is_var_global_sym(db, sym_id) else { return false; }
    return !gvar_threaded(st, gvar_index(st, sym_id));
}

fn close_callee_closure(
    db:             const CompilerDb&,
    st:             AnalysisState&,
    has_filter:     bool,
    mono_templates: const i32[:],
    mono_nodes:     const i32[:],
) {
    let max_rounds = add_i32(st.plans.len as i32, 2);
    for round in max_rounds {
        st.callees.clear();
        st.callee_via.clear();
        for i in st.plans.len {
            if st.plans[i].selected { collect_fn_callees(db, st, i as i32); }
            else { st.plans[i].callee_start = 0; st.plans[i].callee_count = 0; }
        }
        if !has_filter && db.files.len <= 1 && mono_nodes.len == 0 { break; }
        var added = false;
        for i in st.plans.len {
            if !st.plans[i].selected || st.plans[i].skipped { continue; }
            let cs = st.plans[i].callee_start;
            let cc = st.plans[i].callee_count;
            for k in cc {
                let t = st.callees[add_i32(cs, k)];
                if t >= 0 && t < st.plans.len && !st.plans[t].selected && !i32_in_slice(mono_templates, st.plans[t].fn_node) {
                    st.plans[t].selected = true;
                    check_fn_header(db, st.plans[t], st.allow_io);
                    added = true;
                }
            }
        }
        if !added { break; }
    }
}

// plan_views, then walk_body_node, which reads what it planned. A skip
// plan_views finds waits until the walk has recorded every callee, which
// the walk stops at; while callees are collected (`pending`), until they
// all are (apply_view_skips): the callee closure takes no callee of a
// skipped function, which a skip found later, by a callee, does not hide.
fn plan_views_then_walk(db: const CompilerDb&, st: AnalysisState&, plan_idx: i32, pending: bool) {
    plan_views(db, st, plan_idx);
    let view_skip = st.plans[plan_idx].skipped;
    let reason = st.plans[plan_idx].skip_reason;
    let line = st.plans[plan_idx].skip_line;
    let col = st.plans[plan_idx].skip_col;
    st.plans[plan_idx].skipped = false;
    st.plans[plan_idx].views_refused = view_skip;
    walk_body_node(db, st, plan_idx, st.plans[plan_idx].body_node);
    st.plans[plan_idx].views_refused = false;
    guard view_skip && !st.plans[plan_idx].skipped else { return; }
    if pending {
        st.plans[plan_idx].view_skip = true;
        st.plans[plan_idx].view_reason = reason;
        st.plans[plan_idx].view_line = line;
        st.plans[plan_idx].view_col = col;
        return;
    }
    st.plans[plan_idx].skipped = true;
    st.plans[plan_idx].skip_reason = reason;
    st.plans[plan_idx].skip_line = line;
    st.plans[plan_idx].skip_col = col;
}

// Makes the skips plan_views found while callees were collected.
fn apply_view_skips(st: AnalysisState&) {
    for i in st.plans.len {
        if st.plans[i].selected && st.plans[i].view_skip && !st.plans[i].skipped {
            st.plans[i].skipped = true;
            st.plans[i].skip_reason = st.plans[i].view_reason;
            st.plans[i].skip_line = st.plans[i].view_line;
            st.plans[i].skip_col = st.plans[i].view_col;
        }
    }
}

// No local read out of the storage it names yet (plan_views); each walk
// over the bodies plans them again, adding to views (which is not shrunk:
// what the caller's options view may lie in an array of its kind, §5.1).
fn reset_views(db: const CompilerDb&, st: AnalysisState&) {
    for n in st.node_view.len { st.node_view[n] = -1; }
    for n in sub_i64(db.nodes.len, st.node_view.len) { st.node_view.push(-1); }
}

// `let` globals the program writes (goose_spec.md §4.4, §9.5, §11.1). A
// `let` forbids only assigning the variable whole: a field or an element of
// it can be assigned, a buffer method can grow it, and a reference or slice
// of it is writable, bound to a variable (`var r: i64& = g; r = 6;`) or given
// to a mutable parameter. hiss declares a `let` global as a constant, its
// initializer's value, which a read after such a write contradicts; so a
// function reading one is skipped (check_ident_constraint).

// The `let` global `name` names in `file_id`, or -1.
fn let_global_sym(db: const CompilerDb&, file_id: i32, name: const u8[:]) -> i32 {
    guard name.len > 0 else { return -1; }
    let sym = find_symbol_in_file(db, file_id, name);
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.ConstSym else { return -1; }
    let d = db.symbols[sym].decl_node;
    guard d >= 0 && d < db.nodes.len && db.nodes[d].kind == AstKind.LetDecl else { return -1; }
    return if db.nodes[d].op_tok == TOK_LET { sym } else { -1 };
}

// The variable a place, a reference to one or a slice of one starts at:
// `x` of `x`, `x.f`, `x[i]`, `&x.f`, `x[a..b]`; -1 for anything else.
recursive fn view_root(db: const CompilerDb&, node_id: i32) -> i32 {
    guard node_id >= 0 && node_id < db.nodes.len else { return -1; }
    let k = db.nodes[node_id].kind;
    if (k == AstKind.UnaryExpr && db.nodes[node_id].op_tok == TOK_AMP) || k == AstKind.SliceExpr {
        return view_root(db, db.nodes[node_id].first);
    }
    return place_root(db, node_id);
}

fn push_view_root(db: const CompilerDb&, node_id: i32, out: u8[..64][>..]&) {
    let r = view_root(db, node_id);
    if r >= 0 { push_unique_name64(out, trim_ascii_ws(text_of(db, db.nodes[r].span))); }
}

// The variables a call gives its mutable parameters (is_mut_ref_param), by
// the callee's declaration; a callee hiss has no declaration of is taken to
// write none.
fn push_mut_arg_view_roots(db: const CompilerDb&, st: const AnalysisState&, node_id: i32, out: u8[..64][>..]&) {
    let pidx = find_plan_by_node(db, st, node_id);
    guard pidx >= 0 && pidx < st.plans.len else { return; }
    var p = db.nodes[st.plans[pidx].fn_node].first;
    var a = db.nodes[node_id].first;
    for step in db.nodes.len {
        guard p >= 0 && a >= 0 && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        if is_mut_ref_param_node(db, p) { push_view_root(db, a, out); }
        p = db.nodes[p].next;
        a = db.nodes[a].next;
    }
}

// A `let` or `var` whose variable names storage rather than holding a copy
// (goose_spec.md §3.8, §3.10, §4.1): a reference (`&x`, `.=`, a written
// reference type that is not `const`, a variable-size place without a
// written type) or a slice of a place.
fn binding_names_storage(db: const CompilerDb&, node_id: i32) -> bool {
    let rhs = db.nodes[node_id].first;
    guard rhs >= 0 && rhs < db.nodes.len else { return false; }
    if db.nodes[node_id].op_tok == TOK_REBIND { return true; }
    let rk = db.nodes[rhs].kind;
    if (rk == AstKind.UnaryExpr && db.nodes[rhs].op_tok == TOK_AMP) || rk == AstKind.SliceExpr { return true; }
    let ann = trim_ascii_ws(text_of(db, db.nodes[node_id].aux_span));
    if ann.len > 0 {
        let td = parse_type_desc(db, ann, db.nodes[node_id].aux_span.file_id);
        return !td.is_const && (td.is_ref || td.array_kind == ArrayKind.Slice);
    }
    let is_place = rk == AstKind.Ident || rk == AstKind.FieldExpr || rk == AstKind.IndexExpr;
    return is_place && (node_is_nonfixed(db, rhs) || db.nodes[rhs].array_kind == ArrayKind.Slice);
}

// Records that `name` names the storage of `init`: the variable it starts
// at, or each variable a construct choosing the place reads.
fn push_binding_roots(
    db:     const CompilerDb&,
    name:   const u8[:],
    init:   i32,
    bnames: u8[..64][>..]&,
    broots: u8[..64][>..]&,
) {
    guard name.len > 0 && init >= 0 && init < db.nodes.len else { return; }
    var b: u8[..64] = [];
    copy_bounded_str(b, name);
    let r = view_root(db, init);
    if r >= 0 {
        var t: u8[..64] = [];
        copy_bounded_str(t, trim_ascii_ws(text_of(db, db.nodes[r].span)));
        bnames.push(b);
        broots.push(t);
        return;
    }
    var cur = init;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.Ident {
            var t: u8[..64] = [];
            copy_bounded_str(t, trim_ascii_ws(text_of(db, db.nodes[cur].span)));
            bnames.push(b);
            broots.push(t);
        }
        cur = advance_preorder(db, init, cur);
    }
}

// Whether a reference taken with `&` is kept beyond the expression reading
// it: stored in a literal, an array, a result or another variable.
fn amp_is_kept(db: const CompilerDb&, node_id: i32) -> bool {
    let par = db.nodes[node_id].parent;
    guard par >= 0 && par < db.nodes.len else { return false; }
    let pk = db.nodes[par].kind;
    if pk == AstKind.UfcsCallExpr { return is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[par].span))); }
    if pk == AstKind.LetDecl || pk == AstKind.CallExpr || pk == AstKind.BinaryExpr || pk == AstKind.UnaryExpr { return false; }
    return pk != AstKind.CastExpr && pk != AstKind.IndexExpr && pk != AstKind.FieldExpr && pk != AstKind.SliceExpr;
}

// What one node writes, by variable name (an assignment's targets, a buffer
// method's receiver, a mutable parameter's argument, a kept `&x`), and the
// storage the variables it binds name (bnames[i] names broots[i]'s).
fn note_node_writes(
    db:      const CompilerDb&,
    st:      const AnalysisState&,
    node_id: i32,
    written: u8[..64][>..]&,
    bnames:  u8[..64][>..]&,
    broots:  u8[..64][>..]&,
) {
    let k = db.nodes[node_id].kind;
    if k == AstKind.AssignStmt {
        let lhs = text_of(db, db.nodes[node_id].span);
        if db.nodes[node_id].op_tok == TOK_REBIND {
            let root, _, _ = next_assign_target(lhs, 0);
            push_binding_roots(db, root, db.nodes[node_id].first, bnames, broots);
            return;
        }
        var at: i64 = 0;
        for step in inc_i64(lhs.len) {
            guard at <= lhs.len else { break; }
            let root, _, next = next_assign_target(lhs, at);
            push_unique_name64(written, root);
            at = next;
        }
        return;
    }
    if k == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[node_id].span))) {
        push_view_root(db, db.nodes[node_id].first, written);
    }
    if k == AstKind.CallExpr || k == AstKind.UfcsCallExpr { push_mut_arg_view_roots(db, st, node_id, written); }
    if k == AstKind.ForStmt {
        push_binding_roots(db, for_ref_binder(db, node_id), db.nodes[node_id].first, bnames, broots);
    }
    if k == AstKind.LetDecl && binding_names_storage(db, node_id) {
        let name = trim_ascii_ws(text_of(db, db.nodes[node_id].span));
        if slice_find(name, ",") < 0 { push_binding_roots(db, name, db.nodes[node_id].first, bnames, broots); }
    }
    if k == AstKind.UnaryExpr && db.nodes[node_id].op_tok == TOK_AMP && amp_is_kept(db, node_id) {
        push_view_root(db, node_id, written);
    }
}

// The `let` globals a subtree writes, directly or through the variables
// naming their storage that it writes (`var r: i64& = g; var s: i64& = r;
// s = 1;` writes `g`). Variables are matched by name, a local of a global's
// name counting as the global.
fn note_written_lets_in(db: const CompilerDb&, st: AnalysisState&, root: i32) {
    var written: u8[..64][>..] = [];
    var bnames:  u8[..64][>..] = [];
    var broots:  u8[..64][>..] = [];
    var cur = root;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        note_node_writes(db, st, cur, written, bnames, broots);
        cur = advance_preorder(db, root, cur);
    }
    for round in inc_i64(bnames.len) {
        var added = false;
        for i in bnames.len {
            if str_in_list(written, bnames[i][..]) && !str_in_list(written, broots[i][..]) {
                push_unique_name64(written, broots[i][..]);
                added = true;
            }
        }
        if !added { break; }
    }
    let fid = db.nodes[root].span.file_id;
    for w in written {
        push_unique_i32(st.written_lets, let_global_sym(db, fid, w[..]));
    }
}

// Whether a global's initializer reads a `let` global the program writes.
fn init_reads_written_let(db: const CompilerDb&, st: const AnalysisState&, init: i32) -> bool {
    var cur = init;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.Ident {
            let sym = let_global_sym(db, db.nodes[cur].span.file_id, trim_ascii_ws(text_of(db, db.nodes[cur].span)));
            if sym >= 0 && i32_in_slice(st.written_lets[..], sym) { return true; }
        }
        cur = advance_preorder(db, init, cur);
    }
    return false;
}

// Whether `let` global `s`'s value follows another written one's: its
// initializer reads one, or, written itself, it names another's storage
// (`let gr: i64& = g;`), and so writes it. Records the latter.
fn let_follows_written(db: const CompilerDb&, st: AnalysisState&, s: i32) -> bool {
    let d = db.symbols[s].decl_node;
    if !i32_in_slice(st.written_lets[..], s) { return init_reads_written_let(db, st, db.nodes[d].first); }
    guard binding_names_storage(db, d) else { return false; }
    var bnames: u8[..64][>..] = [];
    var broots: u8[..64][>..] = [];
    push_binding_roots(db, "_", db.nodes[d].first, bnames, broots);
    var added = false;
    for r in broots {
        let t = let_global_sym(db, db.nodes[d].span.file_id, r[..]);
        if t >= 0 && !i32_in_slice(st.written_lets[..], t) {
            st.written_lets.push(t);
            added = true;
        }
    }
    return added;
}

// Every `let` global some function or global initializer of the files read
// writes, and those whose initializers read one: their values are not the
// initializer's alone.
fn collect_written_lets(db: const CompilerDb&, st: AnalysisState&) {
    st.written_lets.clear();
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            if k == AstKind.FnDecl || k == AstKind.LetDecl { note_written_lets_in(db, st, cur); }
            cur = db.nodes[cur].next;
        }
    }
    for round in db.symbols.len {
        var added = false;
        for s in db.symbols.len {
            let d = db.symbols[s].decl_node;
            if db.symbols[s].kind != SymKind.ConstSym || d < 0 || d >= db.nodes.len || db.nodes[d].kind != AstKind.LetDecl { continue; }
            if db.nodes[d].op_tok != TOK_LET { continue; }
            let was = i32_in_slice(st.written_lets[..], s as i32);
            if let_follows_written(db, st, s as i32) {
                if !was { st.written_lets.push(s as i32); }
                added = true;
            }
        }
        if !added { break; }
    }
}

fn analyze_functions_mono(
    db:             const CompilerDb&,
    st:             AnalysisState&,
    filter_csv:     const u8[:],
    mono_templates: const i32[:],
    mono_nodes:     const i32[:],
) {
    collect_target_fns(db, st, mono_nodes);
    reset_views(db, st);
    collect_written_lets(db, st);
    let has_filter = trim_ascii_ws(filter_csv).len > 0 && trim_ascii_ws(filter_csv) != "*";
    st.fn_filtered = has_filter;
    for i in st.plans.len {
        if i32_in_slice(mono_templates, st.plans[i].fn_node) {
            st.plans[i].selected = false;
            continue;
        }
        let is_targ = db.files[st.plans[i].file_id].is_target;
        let name = trim_ascii_ws(text_of(db, db.nodes[st.plans[i].fn_node].span));
        st.plans[i].selected = is_targ && (!has_filter || fn_matches_filter(name, filter_csv));
    }
    for i in st.plans.len {
        if st.plans[i].selected { check_fn_header(db, st.plans[i], st.allow_io); }
    }
    prepare_std_models(db, st);
    mark_type_overloads(db, st);
    if !has_filter { select_target_const_callees(db, st); }
    plan_globals(db, st);
    close_callee_closure(db, st, has_filter, mono_templates, mono_nodes);
    apply_view_skips(st);
    mark_overloads(db, st);
    var cyc_stack: i32[>..<] = [];
    for i in st.plans.len { dfs_cycle(db, st, i as i32, cyc_stack); }
    finish_analysis(db, st);
}

// After the plans' own skips: skips reach callers and abort effects
// callees' callers, then the types and constants the rest use, and the
// order to write them in. Run again when the emitter skips more
// (settle_emit_skips).
fn finish_analysis(db: const CompilerDb&, st: AnalysisState&) {
    let max_rounds = add_i32(st.plans.len as i32, 2);
    for round in max_rounds {
        if !propagate_one_round(db, st) { break; }
    }
    st.used_types.clear();
    st.used_consts.clear();
    st.record_callees = false;
    reset_views(db, st);
    for i in st.plans.len {
        if st.plans[i].selected && !st.plans[i].skipped {
            collect_header_types(db, st, st.plans[i].fn_node);
            if st.plans[i].body_node >= 0 { plan_views_then_walk(db, st, i as i32, false); }
        }
    }
    st.record_callees = true;
    if !close_and_sort_consts(db, st) {
        for i in st.plans.len {
            if st.plans[i].selected && !st.plans[i].skipped {
                mark_skip(st.plans[i], "cyclic const dependency", db.nodes[st.plans[i].fn_node].span);
            }
        }
    }
    fill_node_abort_cache(db, st);
    st.topo.clear();
    for i in st.plans.len {
        st.plans[i].visit_state = 0;
        st.plans[i].topo_order = -1;
    }
    for i in st.plans.len { dfs_topo(st, i as i32); }
    find_cycles(st);
}

fn analyze_functions(db: const CompilerDb&, st: AnalysisState&, filter_csv: const u8[:]) {
    var empty_t: i32[..1] = [];
    var empty_m: i32[..1] = [];
    analyze_functions_mono(db, st, filter_csv, empty_t[..], empty_m[..]);
}

// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// hiss: Goose to Lean 4 translator and verification model generator.
namespace hiss;

import std;
import os;
import dictionary;
import model.db;
import config.loader;
import frontend.lexer;
import frontend.parser;
import frontend.imports;
import frontend.hir;
import sema.types;
import sema.aborts;
import sema.terminates;
import sema.generics;
import sema.blocks;
import emit.lean_fmt;
import emit.lean_ctrl;
import emit.lean;

const VERSION: const u8[:] = "0.7.3"; // x-release-please-version

// Returns the current semantic version string of hiss.
fn version() -> const u8[:] {
    return VERSION;
}

struct EmitOptions {
    ns:             u8[..128]  = [],
    fn_filter:      u8[..4096] = [],
    root_dir:       u8[..512]  = [],
    pkg_map:        u8[..4096] = [],
    cache_dir:      u8[..512]  = [],
    debug_mode:     bool       = false,
    follow_imports: bool       = false,
    bounded_loops:  bool       = false,
    allow_io:       bool       = false,
}

fn default_emit_options() -> EmitOptions {
    return EmitOptions { .. };
}

fn is_ident_byte(b: u8) -> bool {
    if b >= 'a' && b <= 'z' { return true; }
    if b >= 'A' && b <= 'Z' { return true; }
    if b >= '0' && b <= '9' { return true; }
    return b == '_';
}

fn subst_ty_ident(raw: const u8[:], param: const u8[:], arg: const u8[:], out: u8[>..]&) {
    out.clear();
    guard param.len > 0 else { out.append(raw); return; }
    var i: i64 = 0;
    for step in inc_i64(raw.len) {
        guard i < raw.len else { break; }
        let tail = raw[i..];
        let prev_ok = i == 0 || !is_ident_byte(raw[dec_i64(i)]);
        let match_p = prev_ok && param.len <= tail.len && tail[..param.len] == param;
        let next_pos = add_i64(i, param.len);
        let next_ok = next_pos >= raw.len || !is_ident_byte(raw[next_pos]);
        if match_p && next_ok {
            out.append(arg);
            i = next_pos;
        } else {
            out.push(raw[i]);
            i = inc_i64(i);
        }
    }
}

fn subst_ty_multi(
    db:     CompilerDb&,
    sp:     Span,
    pnames: const u8[..64][>..]&,
    atexts: const u8[..128][>..]&,
) -> Span {
    let raw = text_of(db, sp);
    guard raw.len > 0 && pnames.len > 0 else { return sp; }
    var cur: u8[>..] = [];
    cur.append(raw);
    var next: u8[>..] = [];
    var changed = false;
    for pi in pnames.len {
        guard pi < atexts.len else { break; }
        subst_ty_ident(cur[..], pnames[pi][..], atexts[pi][..], next);
        if next[..] != cur[..] { changed = true; }
        cur.clear();
        cur.append(next[..]);
    }
    if !changed { return sp; }
    return put_text_at(db, cur[..], sp.file_id, sp.line, sp.col);
}

fn append_mangle_seg(out: u8[..128]&, s: const u8[:]) {
    var prev_us = out.len > 0 && out[dec_i64(out.len)] == '_';
    for b in s {
        if out.len >= out.cap { break; }
        if (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') {
            out.push(b);
            prev_us = false;
        } else if !prev_us {
            out.push('_');
            prev_us = true;
        }
    }
    if out.len > 0 && out[dec_i64(out.len)] == '_' { out.pop(); }
}

fn build_mono_name(base: const u8[:], atexts: const u8[..128][>..]&, out: u8[..128]&) {
    out.clear();
    copy_bounded_str(out, strip_ns_prefix(base));
    if out.len < out.cap { out.push('_'); }
    if out.len < out.cap { out.push('_'); }
    for i in atexts.len {
        if i > 0 && out.len < out.cap { out.push('_'); }
        append_mangle_seg(out, atexts[i][..]);
    }
}

fn clone_chain_subst(
    db:     CompilerDb&,
    start:  i32,
    count:  i32,
    pnames: const u8[..64][>..]&,
    atexts: const u8[..128][>..]&,
    is_ty:  bool,
) -> i32, i32 {
    guard count > 0 && start >= 0 && start < db.nodes.len else { return 0, 0; }
    var head: i32 = -1;
    var tail: i32 = -1;
    var src = start;
    var out_c: i32 = 0;
    for step in count {
        guard src >= 0 && src < db.nodes.len else { break; }
        let sp = if is_ty { subst_ty_multi(db, db.nodes[src].span, pnames, atexts) } else { db.nodes[src].span };
        let asp = if is_ty { subst_ty_multi(db, db.nodes[src].aux_span, pnames, atexts) } else { db.nodes[src].aux_span };
        let nid = new_node(db, db.nodes[src].kind, sp);
        db.nodes[nid].aux_span = asp;
        db.nodes[nid].extra_flags = db.nodes[src].extra_flags;
        db.nodes[nid].flags = db.nodes[src].flags;
        db.nodes[nid].op_tok = db.nodes[src].op_tok;
        if head < 0 { head = nid; } else { db.nodes[tail].next = nid; }
        tail = nid;
        out_c = inc_i32(out_c);
        src = db.nodes[src].next;
    }
    return if head >= 0 { head } else { 0 }, out_c;
}

fn clone_default_call_subst(
    db:     CompilerDb&,
    src_id: i32,
    pnames: const u8[..64][>..]&,
    atexts: const u8[..128][>..]&,
) -> i32 {
    let raw_sp = db.nodes[src_id].span;
    let raw_nm = trim_ascii_ws(text_of(db, raw_sp));
    let ga = db.nodes[src_id].gen_start;
    let src_ty_sp = if db.nodes[src_id].gen_count >= 1 && ga >= 0 && ga < db.nodes.len {
        db.nodes[ga].span
    } else if trim_ascii_ws(text_of(db, db.nodes[src_id].aux_span)).len > 0
        && slice_find(text_of(db, db.nodes[src_id].aux_span), "default<") < 0 {
        db.nodes[src_id].aux_span
    } else if slice_starts_with(raw_nm, "default<") && slice_ends_with(raw_nm, ">()") && raw_nm.len > 11 {
        put_text_at(db, raw_nm[8..sub_i64(raw_nm.len, 3)], raw_sp.file_id, raw_sp.line, raw_sp.col)
    } else {
        db.nodes[src_id].aux_span
    };
    let ty_sp = subst_ty_multi(db, src_ty_sp, pnames, atexts);
    let ty_txt = trim_ascii_ws(text_of(db, ty_sp));
    var full: u8[>..] = [];
    full.append("default<");
    full.append(ty_txt);
    full.append(">()");
    let fsp = put_text_at(db, full[..], raw_sp.file_id, raw_sp.line, raw_sp.col);
    let nid = new_node(db, AstKind.Ident, fsp);
    db.nodes[nid].aux_span = ty_sp;
    return nid;
}

fn is_default_generic_node(db: const CompilerDb&, src_id: i32) -> bool {
    let sk = db.nodes[src_id].kind;
    let nm = trim_ascii_ws(text_of(db, db.nodes[src_id].span));
    if sk == AstKind.CallExpr && nm == "default" && db.nodes[src_id].gen_count == 1 && db.nodes[src_id].first < 0 {
        return true;
    }
    return sk == AstKind.Ident && slice_starts_with(nm, "default<") && slice_ends_with(nm, ">()") && nm.len > 11;
}

recursive fn clone_subtree_subst(
    db:        CompilerDb&,
    src_id:    i32,
    parent_id: i32,
    pnames:    const u8[..64][>..]&,
    atexts:    const u8[..128][>..]&,
    depth:     i32,
) -> i32 {
    guard src_id >= 0 && src_id < db.nodes.len && depth < 64 else { return -1; }
    let sk = db.nodes[src_id].kind;
    if is_default_generic_node(db, src_id) {
        let did = clone_default_call_subst(db, src_id, pnames, atexts);
        db.nodes[did].parent = parent_id;
        return did;
    }
    var sp = db.nodes[src_id].span;
    var asp = db.nodes[src_id].aux_span;
    if sk == AstKind.ParamDecl || sk == AstKind.LetDecl || sk == AstKind.CastExpr || sk == AstKind.FnDecl {
        asp = subst_ty_multi(db, asp, pnames, atexts);
    } else if sk == AstKind.StructLit {
        sp = subst_ty_multi(db, sp, pnames, atexts);
    }
    let nid = new_node(db, sk, sp);
    db.nodes[nid].val_type = db.nodes[src_id].val_type;
    db.nodes[nid].ty_kind = TyKind.Unknown;
    db.nodes[nid].elem_ty = TyKind.Unknown;
    db.nodes[nid].coerce_ty = TyKind.Unknown;
    db.nodes[nid].cast_mode = db.nodes[src_id].cast_mode;
    db.nodes[nid].op_tok = db.nodes[src_id].op_tok;
    db.nodes[nid].flags = db.nodes[src_id].flags;
    db.nodes[nid].extra_flags = db.nodes[src_id].extra_flags;
    db.nodes[nid].mod_flags = db.nodes[src_id].mod_flags;
    db.nodes[nid].end_line = db.nodes[src_id].end_line;
    db.nodes[nid].const_val = db.nodes[src_id].const_val;
    db.nodes[nid].has_const = db.nodes[src_id].has_const;
    db.nodes[nid].decl_ns_span = db.nodes[src_id].decl_ns_span;
    db.nodes[nid].aux_span = asp;
    db.nodes[nid].parent = parent_id;
    let gs, gc = clone_chain_subst(db, db.nodes[src_id].gen_start, db.nodes[src_id].gen_count, pnames, atexts, true);
    db.nodes[nid].gen_start = gs;
    db.nodes[nid].gen_count = gc;
    let rs, rc = clone_chain_subst(db, db.nodes[src_id].ret_start, db.nodes[src_id].ret_count, pnames, atexts, true);
    db.nodes[nid].ret_start = rs;
    db.nodes[nid].ret_count = rc;
    let es, ec = clone_chain_subst(db, db.nodes[src_id].extra_start, db.nodes[src_id].extra_count, pnames, atexts, sk == AstKind.ForStmt);
    db.nodes[nid].extra_start = es;
    db.nodes[nid].extra_count = ec;
    var ch = db.nodes[src_id].first;
    for step in db.nodes.len {
        guard ch >= 0 && ch < db.nodes.len else { break; }
        let nxt_ch = db.nodes[ch].next;
        let cloned_ch = clone_subtree_subst(db, ch, nid, pnames, atexts, inc_i32(depth));
        if cloned_ch >= 0 { append_child(db, nid, cloned_ch); }
        ch = nxt_ch;
    }
    return nid;
}

// The generic function a call with type arguments calls: of the call's
// overload set as goose looks it up (call_candidates, goose_spec.md
// §11.1), the one generic function with at least as many type parameters
// that takes as many arguments, written type arguments binding the leading
// ones (§7.7). -1 where there is none, several, or one with more type
// parameters than written (the rest inferred, which hiss does not do here):
// the caller is then skipped (generic_call_problem).
fn explicit_template(db: const CompilerDb&, call_n: i32, caller: i32) -> i32 {
    var cands: i32[>..] = [];
    call_candidates(db, call_n, caller, cands);
    let argc = count_call_args(db, call_n);
    var found: i32 = -1;
    for c in cands {
        guard db.nodes[c].gen_count >= db.nodes[call_n].gen_count && fn_accepts_argc(db, c, argc) else { continue; }
        guard found < 0 else { return -1; }
        found = c;
    }
    guard found >= 0 && db.nodes[found].gen_count == db.nodes[call_n].gen_count else { return -1; }
    return found;
}

// The instances of generic functions made so far, an entry each: its
// template, the key that tells instances apart (mono_key_of), its name,
// node and symbol.
struct MonoTables {
    templates: i32[>..]&,
    nodes:     i32[>..]&,
    keys:      u8[..640][>..]&,
    names:     u8[..128][>..]&,
    syms:      i32[>..]&,
}

fn find_mono_text<B>(xs: const B[>..]&, target: const u8[:]) -> i32 {
    for i in xs.len {
        if xs[i][..] == target { return i as i32; }
    }
    return -1;
}

// The key of a template's instance: the template and its type arguments
// as texts, every one of them. A name mangled from those (build_mono_name)
// does not tell `u8[4]` from `u8[..4]`, nor one namespace's template from
// another's.
fn mono_key_of(tmpl: i32, texts: const u8[..128][>..]&, out: u8[..640]&) -> bool {
    out.clear();
    var num: u8[>..] = [];
    format_int(num, tmpl);
    var ok = append_bounded_str_checked(out, num[..]);
    for t in texts {
        ok = ok && append_bounded_str_checked(out, ";") && append_bounded_str_checked(out, t[..]);
    }
    return ok;
}

// The name a concrete function would take as a type overload of others of
// its name (set_overload_mono_name): `f__u32_Key`.
fn type_overload_name(db: const CompilerDb&, fn_n: i32, out: u8[..128]&) {
    copy_bounded_str(out, strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[fn_n].span))));
    let _ = append_bounded_str_checked(out, "__");
    var p = db.nodes[fn_n].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { break; }
        append_type_mangle(out, db, parse_type_desc(db, text_of(db, db.nodes[p].aux_span), db.nodes[p].aux_span.file_id));
        let _ = append_bounded_str_checked(out, "_");
        p = db.nodes[p].next;
    }
    if out.len > 0 && out[dec_i64(out.len)] == '_' { out.pop(); }
}

// Whether an instance's name is taken: by another instance, or by a
// concrete overload of the template's name as a type overload (`g__Key`
// for both `g(k: Key)` and g<K>'s instance at a global struct Key).
fn mono_name_taken(db: const CompilerDb&, mt: const MonoTables&, tmpl: i32, name: const u8[:]) -> bool {
    guard find_mono_text(mt.names, name) < 0 else { return true; }
    let bare = strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[tmpl].span)));
    for i in db.symbols.len {
        guard db.symbols[i].kind == SymKind.FnSym && trim_ascii_ws(text_of(db, db.symbols[i].name_span)) == bare else { continue; }
        let d = db.symbols[i].decl_node;
        guard d >= 0 && d < db.nodes.len && db.nodes[d].kind == AstKind.FnDecl && !is_generic_template(db, d) else { continue; }
        var on: u8[..128] = [];
        type_overload_name(db, d, on);
        if on[..] == name { return true; }
    }
    return false;
}

// A new instance's name: the template's and its mangled type arguments,
// with a number after them where that name is taken (mono_name_taken).
fn unique_mono_name(db: const CompilerDb&, mt: const MonoTables&, tmpl: i32, texts: const u8[..128][>..]&, out: u8[..128]&) {
    build_mono_name(trim_ascii_ws(text_of(db, db.nodes[tmpl].span)), texts, out);
    guard mono_name_taken(db, mt, tmpl, out[..]) else { return; }
    var base: u8[..120] = [];
    copy_bounded_str(base, out[..]);
    for n in 1000 {
        var num: u8[>..] = [];
        format_int(num, add_i64(n, 2));
        copy_bounded_str(out, base[..]);
        let _ = append_bounded_str_checked(out, "_") && append_bounded_str_checked(out, num[..]);
        if !mono_name_taken(db, mt, tmpl, out[..]) { return; }
    }
}

// An untyped parameter of an instance takes its argument's type (goose_spec.md
// §7.1): the instance's untyped parameters, in order, get `utexts`.
fn type_untyped_params(db: CompilerDb&, clone_id: i32, utexts: const u8[..128][>..]&) {
    var ui: i64 = 0;
    var p = db.nodes[clone_id].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && ui < utexts.len else { break; }
        let sp = db.nodes[p].aux_span;
        if db.nodes[p].kind == AstKind.ParamDecl && trim_ascii_ws(text_of(db, sp)).len == 0 {
            db.nodes[p].aux_span = put_text_at(db, utexts[ui][..], db.nodes[p].span.file_id, db.nodes[p].span.line, db.nodes[p].span.col);
            ui = inc_i64(ui);
        }
        p = db.nodes[p].next;
    }
}

// Points a call at instance (texts, utexts) of tmpl, made now where there is
// none; its names resolved as a function's are (process_fn_decl). False
// where the template has `limit` instances already: then, if `diag`, a
// diagnostic says so.
fn use_instance(
    db:     CompilerDb&,
    call_n: i32,
    tmpl:   i32,
    texts:  const u8[..128][>..]&,
    utexts: const u8[..128][>..]&,
    mt:     MonoTables&,
    limit:  i32,
    diag:   bool,
) -> bool {
    var all: u8[..128][>..] = [];
    for t in texts { all.push(t); }
    for t in utexts { all.push(t); }
    var key: u8[..640] = [];
    guard mono_key_of(tmpl, all, key) else { return false; }
    let existing = find_mono_text(mt.keys, key[..]);
    var mname: u8[..128] = [];
    var sym:   i32       = -1;
    if existing >= 0 {
        copy_bounded_str(mname, mt.names[existing][..]);
        sym = mt.syms[existing];
    } else {
        if count_tmpl_insts(mt.templates, tmpl) >= limit {
            if diag { record_diag(db, db.nodes[call_n].span, "generic instantiation limit exceeded (16)"); }
            return false;
        }
        var pnames: u8[..64][>..] = [];
        collect_gen_param_names(db, tmpl, pnames);
        unique_mono_name(db, mt, tmpl, all, mname);
        let cid, csym = register_mono_clone(db, tmpl, mname[..], pnames, texts);
        guard cid >= 0 else { return false; }
        type_untyped_params(db, cid, utexts);
        process_fn_decl(db, cid, false);
        mt.keys.push(key);
        mt.names.push(mname);
        mt.nodes.push(cid);
        mt.syms.push(csym);
        mt.templates.push(tmpl);
        sym = csym;
    }
    db.nodes[call_n].span = put_text_at(db, mname[..], db.nodes[call_n].span.file_id, db.nodes[call_n].span.line, db.nodes[call_n].span.col);
    db.nodes[call_n].ref_sym = sym;
    db.nodes[call_n].gen_start = 0;
    db.nodes[call_n].gen_count = 0;
    return true;
}

fn register_mono_clone(
    db:        CompilerDb&,
    tmpl_fn:   i32,
    mono_name: const u8[:],
    pnames:    const u8[..64][>..]&,
    atexts:    const u8[..128][>..]&,
) -> i32, i32 {
    let mod_id = db.nodes[tmpl_fn].parent;
    let clone_id = clone_subtree_subst(db, tmpl_fn, mod_id, pnames, atexts, 0);
    guard clone_id >= 0 else { return -1, -1; }
    let msp = put_text_at(db, mono_name, db.nodes[tmpl_fn].span.file_id, db.nodes[tmpl_fn].span.line, db.nodes[tmpl_fn].span.col);
    db.nodes[clone_id].span = msp;
    db.nodes[clone_id].flags = db.nodes[clone_id].flags & (255 ^ FN_FLAG_GENERIC);
    db.nodes[clone_id].mod_flags = db.nodes[clone_id].mod_flags & (65535 ^ FN_MOD_GENERIC);
    db.nodes[clone_id].gen_start = 0;
    db.nodes[clone_id].gen_count = 0;
    let fid = db.nodes[tmpl_fn].span.file_id;
    let ns = if fid >= 0 && fid < db.files.len { trim_ascii_ws(text_of(db, db.files[fid].ns_span)) } else { "" };
    var qbuf: u8[>..] = [];
    if ns.len > 0 {
        qbuf.append(ns);
        qbuf.append("::");
    }
    qbuf.append(mono_name);
    let qsp = put_text_at(db, qbuf[..], fid, msp.line, msp.col);
    let sym_id = add_symbol(db, Symbol {
        kind:      SymKind.FnSym,
        name_span: msp,
        qual_span: qsp,
        type_span: db.nodes[clone_id].aux_span,
        decl_node: clone_id,
        mod_flags: db.nodes[clone_id].mod_flags,
        span:      msp,
        ..
    });
    db.nodes[clone_id].ref_sym = sym_id;
    if mod_id >= 0 && mod_id < db.nodes.len {
        append_child(db, mod_id, clone_id);
    }
    return clone_id, sym_id;
}

fn collect_gen_param_names(db: const CompilerDb&, tmpl_fn: i32, out: u8[..64][>..]&) {
    out.clear();
    var gp = db.nodes[tmpl_fn].gen_start;
    for step in db.nodes[tmpl_fn].gen_count {
        guard gp >= 0 && gp < db.nodes.len else { break; }
        var b: u8[..64] = [];
        copy_bounded_str(b, trim_ascii_ws(text_of(db, db.nodes[gp].span)));
        out.push(b);
        gp = db.nodes[gp].next;
    }
}

fn collect_gen_arg_texts(db: const CompilerDb&, call_n: i32, out: u8[..128][>..]&) {
    out.clear();
    var ga = db.nodes[call_n].gen_start;
    for step in db.nodes[call_n].gen_count {
        guard ga >= 0 && ga < db.nodes.len else { break; }
        var b: u8[..128] = [];
        copy_bounded_str(b, trim_ascii_ws(text_of(db, db.nodes[ga].span)));
        out.push(b);
        ga = db.nodes[ga].next;
    }
}

fn count_tmpl_insts(tmpls: const i32[>..]&, tmpl_fn: i32) -> i32 {
    var c: i32 = 0;
    for x in tmpls {
        if x == tmpl_fn { c = inc_i32(c); }
    }
    return c;
}

fn specialize_call_site(db: CompilerDb&, call_n: i32, caller: i32, mt: MonoTables&) {
    let cname = trim_ascii_ws(text_of(db, db.nodes[call_n].span));
    if cname == "default" || is_scalar_builtin_name(cname) { return; }
    let tmpl_fn = explicit_template(db, call_n, caller);
    guard tmpl_fn >= 0 else { return; }
    var pnames: u8[..64][>..]  = [];
    var atexts: u8[..128][>..] = [];
    collect_gen_param_names(db, tmpl_fn, pnames);
    collect_gen_arg_texts(db, call_n, atexts);
    guard pnames.len > 0 && pnames.len == atexts.len else { return; }
    var none: u8[..128][>..] = [];
    let _ = use_instance(db, call_n, tmpl_fn, atexts, none, mt, 16, true);
}

fn try_specialize_single_byte_buf_fn(db: CompilerDb&, fn_n: i32) -> bool {
    guard db.nodes[fn_n].gen_count == 1 else { return false; }
    let mflags = db.nodes[fn_n].mod_flags;
    guard (mflags & FN_MOD_EXTERN) == 0 else { return false; }
    let gp = db.nodes[fn_n].gen_start;
    guard gp >= 0 && gp < db.nodes.len && db.nodes[gp].extra_flags == 0 else { return false; }
    let gname = trim_ascii_ws(text_of(db, db.nodes[gp].span));
    guard gname.len > 0 else { return false; }
    var probe: u8[>..] = [];
    let ret_raw = trim_ascii_ws(text_of(db, db.nodes[fn_n].aux_span));
    subst_ty_ident(ret_raw, gname, "__X__", probe);
    if probe[..] != ret_raw { return false; }
    var target_p:  i32      = -1;
    var target_nm: u8[..64] = [];
    var matches:   i32      = 0;
    var child = db.nodes[fn_n].first;
    var body: i32 = -1;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.ParamDecl {
            let pt = trim_ascii_ws(text_of(db, db.nodes[child].aux_span));
            var want: u8[..80] = [];
            copy_bounded_str(want, gname);
            if want.len < want.cap { want.push('&'); }
            if pt == want[..] {
                target_p = child;
                copy_bounded_str(target_nm, trim_ascii_ws(text_of(db, db.nodes[child].span)));
                matches = inc_i32(matches);
            } else {
                subst_ty_ident(pt, gname, "__X__", probe);
                if probe[..] != pt { return false; }
            }
        } else if db.nodes[child].kind == AstKind.Block {
            body = child;
        }
        child = db.nodes[child].next;
    }
    guard target_p >= 0 && matches == 1 && body >= 0 else { return false; }
    var uses_buf_method = false;
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.UfcsCallExpr && is_buf_ufcs_name(trim_ascii_ws(text_of(db, db.nodes[cur].span))) {
            let recv = db.nodes[cur].first;
            if recv >= 0 && db.nodes[recv].kind == AstKind.Ident
                && trim_ascii_ws(text_of(db, db.nodes[recv].span)) == target_nm[..] {
                uses_buf_method = true;
            }
        }
        cur = advance_preorder(db, body, cur);
    }
    guard uses_buf_method else { return false; }
    db.nodes[target_p].aux_span = put_text_at(db, "u8[>..]&", db.nodes[target_p].aux_span.file_id, db.nodes[target_p].aux_span.line, db.nodes[target_p].aux_span.col);
    db.nodes[fn_n].flags = db.nodes[fn_n].flags & (255 ^ FN_FLAG_GENERIC);
    db.nodes[fn_n].mod_flags = db.nodes[fn_n].mod_flags & (65535 ^ FN_MOD_GENERIC);
    db.nodes[fn_n].gen_start = 0;
    db.nodes[fn_n].gen_count = 0;
    return true;
}

// The functions without type parameters of every module, in order: what
// the calls instantiating generic functions are looked for in.
fn plain_fns(db: const CompilerDb&, out: i32[>..]&, typed_only: bool) {
    out.clear();
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl && db.nodes[cur].gen_count == 0 && (!typed_only || !is_generic_template(db, cur)) {
                out.push(cur);
            }
            cur = db.nodes[cur].next;
        }
    }
}

// Instantiates the generic functions that calls with type arguments call,
// round by round: an instance may call another.
fn monomorphize_explicit(db: CompilerDb&, mt: MonoTables&) {
    var fns: i32[>..] = [];
    for round in 16 {
        let before = mt.nodes.len;
        plain_fns(db, fns, false);
        for fn_n in fns {
            var cur = fn_n;
            for step in db.nodes.len {
                guard cur >= 0 && cur < db.nodes.len else { break; }
                let k = db.nodes[cur].kind;
                if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && db.nodes[cur].gen_count > 0 {
                    specialize_call_site(db, cur, fn_n, mt);
                }
                cur = advance_preorder(db, fn_n, cur);
            }
        }
        if mt.nodes.len == before { break; }
    }
}

// The names of the generic functions, by hash: a call by another name is
// no generic call.
fn generic_fn_names(db: const CompilerDb&, out: dictionary<u64, i32>&) {
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl && is_generic_template(db, cur) {
                out.insert(hash(strip_ns_prefix(text_of(db, db.nodes[cur].span))), 1);
            }
            cur = db.nodes[cur].next;
        }
    }
}

// The instance a decided call calls (infer_generic_call): its type
// arguments, then its untyped parameters' types.
fn instantiate_choice(db: CompilerDb&, call_n: i32, gc: const GenericChoice&, mt: MonoTables&) -> bool {
    let ng: i64 = db.nodes[gc.tmpl].gen_count;
    var texts:  u8[..128][>..] = [];
    var utexts: u8[..128][>..] = [];
    for i in gc.texts.len {
        var b: u8[..128] = [];
        guard copy_bounded_str_checked(b, gc.texts[i][..]) else { return false; }
        if i < ng { texts.push(b); } else { utexts.push(b); }
    }
    return use_instance(db, call_n, gc.tmpl, texts, utexts, mt, 64, false);
}

// Where goose calls a concrete overload, not the generic one hiss's name
// lookup found, the call is pointed at it.
fn point_at_concrete(db: CompilerDb&, call_n: i32, concrete: i32) {
    let s = db.nodes[call_n].ref_sym;
    guard s >= 0 && s < db.symbols.len && db.symbols[s].kind == SymKind.FnSym && is_generic_template(db, db.symbols[s].decl_node) else { return; }
    db.nodes[call_n].ref_sym = db.nodes[concrete].ref_sym;
}

// A call that may be generic and that hiss refuses is pointed at a generic
// function of its overload set: its caller is skipped, with the reason
// (check_call_node), where hiss's own overload pick might have taken a
// concrete function goose does not call.
fn point_at_generic(db: CompilerDb&, call_n: i32, generic: i32) {
    let sym = db.nodes[generic].ref_sym;
    if sym >= 0 && sym < db.symbols.len { db.nodes[call_n].ref_sym = sym; }
}

// --- Function values and blocks (goose_spec.md §7.6) --------------------
//
// A call passing a generic function a block, `g(args) { ps => body }`, is
// written as a call of an instance of g made for that call alone, whose
// every `F(...)` calls a function lifted from the block: the block's body,
// in the caller's module, its parameters the block's and then the
// caller's variables the body names (sema/blocks.goose, block_captures).
// The instance takes those variables as parameters after g's written
// ones, the call hands them on, and each `F(...)` hands them to the lifted
// function: a variable the caller may write is passed by reference, so
// the existing return-and-rebind threads what the block writes back.
// Each `F(...)` stays one call, so the block runs as often, and in the
// order, that g calls it. A named function passed as a value instead is
// called by name wherever g calls F; its instance is shared by calls
// passing the same function.

// Removes a child from its parent's list.
fn unlink_child(db: CompilerDb&, parent: i32, child: i32) {
    let p = db.nodes[child].prev;
    let n = db.nodes[child].next;
    if p >= 0 { db.nodes[p].next = n; } else { db.nodes[parent].first = n; }
    if n >= 0 { db.nodes[n].prev = p; } else { db.nodes[parent].last = p; }
    db.nodes[child].prev = -1;
    db.nodes[child].next = -1;
    db.nodes[child].parent = -1;
}

// Inserts child after `after` among parent's children; first where
// `after` is -1.
fn insert_child_after(db: CompilerDb&, parent: i32, after: i32, child: i32) {
    let n = if after >= 0 { db.nodes[after].next } else { db.nodes[parent].first };
    db.nodes[child].parent = parent;
    db.nodes[child].prev = after;
    db.nodes[child].next = n;
    if after >= 0 { db.nodes[after].next = child; } else { db.nodes[parent].first = child; }
    if n >= 0 { db.nodes[n].prev = child; } else { db.nodes[parent].last = child; }
}

// The k-th parameter of a function, or -1 (k = -1 too).
fn nth_param(db: const CompilerDb&, fn_n: i32, k: i32) -> i32 {
    var seen: i32 = 0;
    var p = db.nodes[fn_n].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.ParamDecl else { return -1; }
        if seen == k { return p; }
        seen = inc_i32(seen);
        p = db.nodes[p].next;
    }
    return -1;
}

// Whether any text of a subtree (a span or an aux span, of its nodes and
// of their binder, target and pattern lists) holds s.
fn subtree_mentions(db: const CompilerDb&, root: i32, s: const u8[:]) -> bool {
    var cur = root;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if slice_find(text_of(db, db.nodes[cur].span), s) >= 0 || slice_find(text_of(db, db.nodes[cur].aux_span), s) >= 0 { return true; }
        var x = db.nodes[cur].extra_start;
        for k in db.nodes[cur].extra_count {
            guard x >= 0 && x < db.nodes.len else { break; }
            if slice_find(text_of(db, db.nodes[x].span), s) >= 0 || slice_find(text_of(db, db.nodes[x].aux_span), s) >= 0 { return true; }
            x = db.nodes[x].next;
        }
        cur = advance_preorder(db, root, cur);
    }
    return false;
}

// A name for an instance's parameter that takes the caller's variable
// `base`: `base__c`, numbered where the instance's text holds it.
fn fresh_param_name(db: const CompilerDb&, root: i32, base: const u8[:], taken: const u8[..64][>..]&, out: u8[..64]&) -> bool {
    for n in 100 {
        var cand: u8[..64] = [];
        var num:  u8[>..]  = [];
        if n > 0 { format_int(num, n); }
        guard copy_bounded_str_checked(cand, base) && append_bounded_str_checked(cand, "__c") && append_bounded_str_checked(cand, num[..]) else { return false; }
        if !subtree_mentions(db, root, cand[..]) && !name_listed(taken, cand[..]) {
            copy_bounded_str(out, cand[..]);
            return true;
        }
    }
    return false;
}

// Whether a function or other global of the program has the bare name s.
fn symbol_named(db: const CompilerDb&, s: const u8[:]) -> bool {
    for i in db.symbols.len {
        if strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[i].name_span))) == s { return true; }
    }
    return false;
}

// The name of the function lifted from a block of `caller`'s:
// `blk__caller`, numbered where taken.
fn lifted_name(db: const CompilerDb&, caller: i32, mt: const MonoTables&, out: u8[..128]&) {
    var base: u8[..120] = [];
    let _ = append_bounded_str_checked(base, "blk__") && append_bounded_str_checked(base, strip_ns_prefix(trim_ascii_ws(text_of(db, db.nodes[caller].span))));
    for n in 1000 {
        var num: u8[>..] = [];
        if n > 0 {
            num.push('_');
            format_int(num, add_i64(n, 1));
        }
        copy_bounded_str(out, base[..]);
        let _ = append_bounded_str_checked(out, num[..]);
        if !symbol_named(db, out[..]) && find_mono_text(mt.names, out[..]) < 0 { return; }
    }
}

// A function value's name as a call in another file and namespace takes
// it: qualified, `::f` for a global one (goose_spec.md §11.1).
fn fv_call_text(db: const CompilerDb&, sym: i32, out: u8[..256]&) -> bool {
    let q = trim_ascii_ws(text_of(db, db.symbols[sym].qual_span));
    out.clear();
    if slice_find(q, "::") < 0 && !append_bounded_str_checked(out, "::") { return false; }
    return append_bounded_str_checked(out, q);
}

// Writes each use of function value `fname` in an instance as the named
// function: its calls call it, an identifier handing F on names it.
fn rewrite_named_fv(db: CompilerDb&, inst: i32, fname: const u8[:], sym: i32) -> bool {
    var calls:  i32[>..] = [];
    var passed: i32[>..] = [];
    guard fv_uses(db, inst, fname, calls, passed).len == 0 else { return false; }
    var t: u8[..256] = [];
    guard fv_call_text(db, sym, t) else { return false; }
    for c in calls {
        db.nodes[c].span = put_text_at(db, t[..], db.nodes[c].span.file_id, db.nodes[c].span.line, db.nodes[c].span.col);
        db.nodes[c].ref_sym = sym;
    }
    for p in passed {
        db.nodes[p].span = put_text_at(db, t[..], db.nodes[p].span.file_id, db.nodes[p].span.line, db.nodes[p].span.col);
        db.nodes[p].ref_sym = sym;
    }
    return true;
}

// A copy of template tmpl, its type parameters `pnames` bound to `texts`
// and its untyped parameters typed `utexts`, named `name`, outside any
// module: what an instance starts from (attach_fn adds it).
fn detached_clone(
    db:     CompilerDb&,
    tmpl:   i32,
    name:   const u8[:],
    pnames: const u8[..64][>..]&,
    texts:  const u8[..128][>..]&,
    utexts: const u8[..128][>..]&,
) -> i32 {
    let cid = clone_subtree_subst(db, tmpl, db.nodes[tmpl].parent, pnames, texts, 0);
    guard cid >= 0 else { return -1; }
    db.nodes[cid].span = put_text_at(db, name, db.nodes[tmpl].span.file_id, db.nodes[tmpl].span.line, db.nodes[tmpl].span.col);
    db.nodes[cid].flags = db.nodes[cid].flags & (255 ^ FN_FLAG_GENERIC);
    db.nodes[cid].mod_flags = db.nodes[cid].mod_flags & (65535 ^ FN_MOD_GENERIC);
    db.nodes[cid].gen_start = 0;
    db.nodes[cid].gen_count = 0;
    type_untyped_params(db, cid, utexts);
    return cid;
}

// Declares a function made outside any module, and appends it to module
// mod_id: its symbol, qualified by the namespace its node's file has, or
// that a written `ns::` declares.
fn attach_fn(db: CompilerDb&, fn_n: i32, mod_id: i32) -> i32 {
    let msp = db.nodes[fn_n].span;
    let fid = msp.file_id;
    let file_ns = if fid >= 0 && fid < db.files.len { trim_ascii_ws(text_of(db, db.files[fid].ns_span)) } else { "" };
    let ns = effective_decl_ns(db, file_ns, fn_n);
    var qbuf: u8[>..] = [];
    if ns.len > 0 {
        qbuf.append(ns);
        qbuf.append("::");
    }
    qbuf.append(trim_ascii_ws(text_of(db, msp)));
    let qsp = put_text_at(db, qbuf[..], fid, msp.line, msp.col);
    let sym_id = add_symbol(db, Symbol {
        kind:      SymKind.FnSym,
        name_span: msp,
        qual_span: qsp,
        type_span: db.nodes[fn_n].aux_span,
        decl_node: fn_n,
        mod_flags: db.nodes[fn_n].mod_flags,
        span:      msp,
        ..
    });
    db.nodes[fn_n].ref_sym = sym_id;
    db.nodes[fn_n].parent = -1;
    append_child(db, mod_id, fn_n);
    return sym_id;
}

// Whether a type is a primitive scalar: a variable of it, which nothing
// writes through, may be copied (`let` binds it for good, §4.4).
fn ty_is_prim_scalar(t: const TyText&) -> bool {
    return t.sfx.len == 0 && t.sym < 0 && t.base.len > 0 && t.base[..] != "void";
}

// The parameter type a caller's variable takes in the lifted function and
// the instance (block_captures): what a `var` holds, by reference (`T&`),
// so that what the block writes is the caller's; a reference or a slice
// as it is; a `let` or a parameter of a primitive type, by value. Other
// variables a block might write through a view of (§9.5) hiss does not
// pass: false.
fn capture_type(db: const CompilerDb&, caller: i32, tb: i32, cap: const Capture&, out: u8[..256]&) -> bool {
    let d = cap.decl;
    let dk = db.nodes[d].kind;
    var t = TyText { .. };
    var writable = false;
    if dk == AstKind.ParamDecl && db.nodes[d].parent == caller {
        let sp = db.nodes[d].aux_span;
        guard ty_parse(db, text_of(db, sp), sp.file_id, t) else { return false; }
        writable = (db.nodes[d].extra_flags & PARAM_FLAG_VAR) != 0;
    } else if dk == AstKind.LetDecl {
        let sp = db.nodes[d].aux_span;
        if trim_ascii_ws(text_of(db, sp)).len > 0 {
            guard ty_parse(db, text_of(db, sp), sp.file_id, t) else { return false; }
        } else {
            var ident = ident_named_in(db, tb, cap.name[..], -1);
            if ident < 0 { ident = ident_named_in(db, caller, cap.name[..], d); }
            guard ident >= 0 else { return false; }
            let a = untyped_local_ty(db, d, ident, 0);
            guard a.kind == ARG_TYPED else { return false; }
            t = a.ty;
        }
        writable = db.nodes[d].op_tok == TOK_VAR;
    } else if dk == AstKind.ParamDecl {
        var ident = ident_named_in(db, tb, cap.name[..], -1);
        if ident < 0 { ident = ident_named_in(db, caller, cap.name[..], d); }
        let for_n = enclosing_for_of(db, tb, d);
        guard ident >= 0 && for_n >= 0 else { return false; }
        let a = if trim_ascii_ws(text_of(db, db.nodes[d].aux_span)).len > 0 { arg_written(db, db.nodes[d].aux_span, true) } else { for_binder_ty(db, for_n, ident) };
        guard a.kind == ARG_TYPED else { return false; }
        t = a.ty;
    } else {
        return false;
    }
    if writable {
        guard !ty_is_ref(t) else { return false; }
        let r = ty_ref_to(t);
        return ty_render(r, out);
    }
    guard ty_is_ref(t) || ty_is_slice(t) || ty_is_prim_scalar(t) else { return false; }
    return ty_render(t, out);
}

// An identifier under root named s, which the caller's types gave a type
// (for an untyped local's or a loop binder's type): in a block's body, any
// (a name there that the caller's variable has is that variable,
// block_captures); elsewhere in the caller, one that names the variable
// declared by `decl` (its symbol, resolved by the caller's names).
fn ident_named_in(db: const CompilerDb&, root: i32, s: const u8[:], decl: i32) -> i32 {
    let dsym = if decl >= 0 { db.nodes[decl].ref_sym } else { -1 };
    var cur = root;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.Ident && trim_ascii_ws(text_of(db, db.nodes[cur].span)) == s
            && (decl < 0 || (dsym >= 0 && db.nodes[cur].ref_sym == dsym)) {
            return cur;
        }
        cur = advance_preorder(db, root, cur);
    }
    return -1;
}

// The type an untyped block parameter takes from an argument of a call
// of its function value in the instance (goose's NaturalType, and RefArg,
// §4.1, §7.6): a fixed-size value's own (a copy, a reference staying
// one), a temporary's, a non-fixed variable's by reference. False for a
// constant, which goose passes as a literal parameter (§7.7), a non-fixed
// field or element (place arguments are another PR's), or a type hiss
// does not infer or the caller's file would read otherwise.
fn fv_arg_type(db: const CompilerDb&, arg: i32, caller_file: i32, out: u8[..256]&) -> bool {
    let a = arg_ty(db, arg);
    guard a.kind == ARG_TYPED && reads_same_in(db, a.ty, caller_file) else { return false; }
    if ty_fixed_size(db, a.ty, 0) || !a.lvalue { return ty_render(a.ty, out); }
    guard db.nodes[arg].kind == AstKind.Ident else { return false; }
    let r = ty_ref_to(a.ty);
    return ty_render(r, out);
}

// The types of a block's parameters, `out[i]` the i-th's: a written one
// as written, an untyped one what every call of the function value in
// the instance passes (fv_arg_type), which must agree. "" where hiss has
// one, else why not.
fn block_param_types(db: const CompilerDb&, params: const BlockParam[..16]&, arity: i32, calls: const i32[>..]&, caller_file: i32, out: u8[..256][>..]&) -> const u8[:] {
    out.clear();
    for i in arity {
        var t: u8[..256] = [];
        if i < params.len && params[i].typed {
            copy_bounded_str(t, trim_ascii_ws(text_of(db, params[i].ty)));
        } else {
            var have = false;
            for c in calls {
                var ct: u8[..256] = [];
                guard fv_arg_type(db, nth_child(db, c, i), caller_file, ct) else {
                    return "block argument given an argument of a type hiss does not pass to it";
                }
                if have && ct[..] != t[..] { return "block argument given arguments of different types"; }
                t = ct;
                have = true;
            }
            guard have else { return "block argument whose parameter no call types"; }
        }
        out.push(t);
    }
    return "";
}

// What a call of a function value gives its value to, as sema/aborts.goose's
// value_is_used reads it: nothing (FV_DROPPED), something (FV_USED), or the
// end of a block inside the instance, whose own function's use of it the
// block's instance decides in turn (FV_PASSED).
const FV_DROPPED: u8 = 0;
const FV_USED:    u8 = 1;
const FV_PASSED:  u8 = 2;

fn fv_value_use(db: const CompilerDb&, node_id: i32) -> u8 {
    var cur = node_id;
    for step in db.nodes.len {
        let p = db.nodes[cur].parent;
        guard p >= 0 && p < db.nodes.len else { return FV_DROPPED; }
        let pk = db.nodes[p].kind;
        let is_block = db.nodes[cur].kind == AstKind.Block;
        if pk == AstKind.FnDecl {
            let gives = trim_ascii_ws(text_of(db, db.nodes[p].aux_span)) != "void" || db.nodes[p].ret_count > 0;
            return if gives { FV_USED } else { FV_DROPPED };
        }
        if pk == AstKind.TrailingBlock { return FV_PASSED; }
        if pk == AstKind.Block {
            guard db.nodes[cur].next < 0 else { return FV_DROPPED; }
        } else if pk == AstKind.ForStmt || pk == AstKind.WhileStmt || pk == AstKind.LoopStmt || pk == AstKind.DeferStmt
            || pk == AstKind.GuardStmt {
            return if is_block { FV_DROPPED } else { FV_USED };
        } else if pk == AstKind.LetDecl {
            return if trim_ascii_ws(text_of(db, db.nodes[p].span)) != "_" { FV_USED } else { FV_DROPPED };
        } else if pk == AstKind.IfStmt || pk == AstKind.IfExpr || pk == AstKind.MatchStmt {
            guard db.nodes[p].first != cur else { return FV_USED; }
        } else if pk != AstKind.MatchArm && pk != AstKind.BlockExpr {
            return FV_USED;
        }
        cur = p;
    }
    return FV_DROPPED;
}

// The result type of the function lifted from a block (blk, typed as
// giving nothing), from what the calls of the function value give their
// value to (`use`, the most of fv_value_use's): where its body ends in a
// value, that value's type; where no call takes it, none, if the value is
// a call (written as a statement), a name or a literal, whose dropping
// changes nothing. "" for none. False where that type is none hiss
// writes: a constant, which goose adapts at each call (§7.6), a type it
// does not infer, or not of a fixed size.
fn block_result_type(db: const CompilerDb&, blk: i32, use: u8, caller_file: i32, out: u8[..256]&) -> bool {
    out.clear();
    let body = db.nodes[blk].last;
    let tail = if body >= 0 && body < db.nodes.len { db.nodes[body].last } else { -1 };
    guard tail >= 0 && tail < db.nodes.len && !is_stmt_kind(db.nodes[tail].kind) else { return use != FV_USED; }
    let k = db.nodes[tail].kind;
    let a = arg_ty(db, tail);
    let typed = a.kind == ARG_TYPED && ty_fixed_size(db, a.ty, 0) && reads_same_in(db, a.ty, caller_file);
    let droppable = k == AstKind.CallExpr || k == AstKind.UfcsCallExpr || k == AstKind.Ident || is_lit_kind(k);
    if use != FV_USED && droppable && !(use == FV_PASSED && typed) { return true; }
    guard typed else { return false; }
    var t = a.ty;
    t.cq = false;
    return ty_render(t, out);
}

// Why an instance whose template has no written result and ends in a
// call of a function value is left out (sema/generics.goose,
// body_gives_value): that call gives a value, which goose takes for the
// template's result, where hiss would write it as giving none. A lifted
// function's result is `res`; a named one's is its own.
fn fv_tail_problem(db: const CompilerDb&, inst: i32, fvnames: const u8[..64][>..]&, extras: const i32[>..]&, res: const u8[:]) -> bool {
    guard db.nodes[inst].ret_count == 0 && trim_ascii_ws(text_of(db, db.nodes[inst].aux_span)) == "void" else { return false; }
    let body = db.nodes[inst].last;
    let tail = if body >= 0 && body < db.nodes.len && db.nodes[body].kind == AstKind.Block { db.nodes[body].last } else { -1 };
    guard tail >= 0 && tail < db.nodes.len && db.nodes[tail].kind == AstKind.CallExpr else { return false; }
    let t = trim_ascii_ws(text_of(db, db.nodes[tail].span));
    for k in fvnames.len {
        guard fvnames[k][..] == t else { continue; }
        guard db.nodes[extras[k]].kind != AstKind.TrailingBlock else { return res.len > 0; }
        let s = named_fv_sym(db, extras[k]);
        guard s >= 0 else { return true; }
        let d = db.symbols[s].decl_node;
        return db.nodes[d].ret_count > 0 || trim_ascii_ws(text_of(db, db.nodes[d].aux_span)) != "void";
    }
    return false;
}

// What instance and lifted function a call passing a block is written as,
// computed before either is made (plan_block_call).
// The lists it holds besides (BlockLists): its parameters' names and
// types, the captured variables and their types.
struct BlockPlan {
    tb:     i32              = -1,
    arity:  i32              = 0,
    params: BlockParam[..16] = [],
}

struct BlockLists {
    pnames:    u8[..64][>..]&,
    ptypes:    u8[..256][>..]&,
    caps:      Capture[>..]&,
    cap_types: u8[..256][>..]&,
}

// Leaves a reason on a call's trailing block, which keeps its caller out
// (sema/blocks.goose, fv_note): false.
fn refuse_fv_call(db: CompilerDb&, call_n: i32, why: const u8[:]) -> bool {
    let tb = call_trailing_block(db, call_n);
    if tb >= 0 {
        var w: u8[>..] = [];
        w.append(why);
        db.nodes[tb].aux_span = put_text_at(db, w[..], db.nodes[tb].span.file_id, db.nodes[tb].span.line, db.nodes[tb].span.col);
    }
    return false;
}

// The function lifted from a block, outside any module: named `name`, in
// the caller's file and namespace, its parameters the block's and then
// the captured variables, its body a copy of the block's.
fn make_lifted_fn(db: CompilerDb&, caller: i32, plan: const BlockPlan&, bl: const BlockLists&, name: const u8[:]) -> i32 {
    let tsp = db.nodes[plan.tb].span;
    let csp = db.nodes[caller].span;
    let fid = csp.file_id;
    let line = if tsp.line > 0 { tsp.line } else { csp.line };
    let blk = new_node(db, AstKind.FnDecl, put_text_at(db, name, fid, line, csp.col));
    db.nodes[blk].decl_ns_span = db.nodes[caller].decl_ns_span;
    db.nodes[blk].extra_flags = db.nodes[caller].extra_flags & IDENT_FLAG_GLOBAL_QUAL;
    db.nodes[blk].aux_span = put_text(db, "void");
    db.nodes[blk].end_line = db.nodes[caller].end_line;
    for i in bl.pnames.len {
        let p = new_node(db, AstKind.ParamDecl, put_text_at(db, bl.pnames[i][..], fid, line, csp.col));
        db.nodes[p].aux_span = put_text_at(db, bl.ptypes[i][..], fid, line, csp.col);
        append_child(db, blk, p);
    }
    for i in bl.caps.len {
        let p = new_node(db, AstKind.ParamDecl, put_text_at(db, bl.caps[i].name[..], fid, line, csp.col));
        db.nodes[p].aux_span = put_text_at(db, bl.cap_types[i][..], fid, line, csp.col);
        append_child(db, blk, p);
    }
    var none_n: u8[..64][>..]  = [];
    var none_t: u8[..128][>..] = [];
    let body = clone_subtree_subst(db, db.nodes[plan.tb].first, blk, none_n, none_t, 0);
    guard body >= 0 else { return -1; }
    append_child(db, blk, body);
    return blk;
}

// What a call passing a block needs (BlockPlan), or why hiss leaves it
// out: the block's parameters and captured variables, and their types,
// which the instance `inst` (typed, its calls of F unchanged) shows.
fn plan_block_call(db: CompilerDb&, call_n: i32, caller: i32, inst: i32, fname: const u8[:], plan: BlockPlan&, bl: BlockLists&, calls: i32[>..]&) -> const u8[:] {
    var passed: i32[>..] = [];
    guard fv_uses(db, inst, fname, calls, passed).len == 0 && passed.len == 0 else { return "block argument its function passes on"; }
    plan.arity = calls_arity(db, calls);
    guard block_params(db, plan.tb, plan.params) else { return "block argument whose parameters hiss does not read"; }
    block_param_names(plan.params, plan.arity, bl.pnames);
    let cw = block_captures(db, call_n, caller, plan.tb, bl.pnames, bl.caps);
    guard cw.len == 0 else { return cw; }
    let cfile = db.nodes[caller].span.file_id;
    for c in bl.caps {
        var t: u8[..256] = [];
        guard capture_type(db, caller, plan.tb, c, t) else { return "block argument naming a variable hiss does not pass to it"; }
        bl.cap_types.push(t);
    }
    return block_param_types(db, plan.params, plan.arity, calls, cfile, bl.ptypes);
}

// Points a call passing function values at its instance: the function
// values left out, the captured variables (`caps`, named in the caller)
// handed on after the written arguments.
fn point_fv_call(db: CompilerDb&, call_n: i32, extras: const i32[>..]&, written: i32, caps: const Capture[>..]&, name: const u8[:], sym: i32) {
    for x in extras { unlink_child(db, call_n, x); }
    let sp = db.nodes[call_n].span;
    var after = if written > 0 { nth_child(db, call_n, dec_i32(written)) } else { -1 };
    for c in caps {
        let id = new_node(db, AstKind.Ident, put_text_at(db, c.name[..], sp.file_id, sp.line, sp.col));
        db.nodes[id].ref_sym = db.nodes[c.decl].ref_sym;
        insert_child_after(db, call_n, after, id);
        after = id;
    }
    db.nodes[call_n].span = put_text_at(db, name, sp.file_id, sp.line, sp.col);
    db.nodes[call_n].ref_sym = sym;
    db.nodes[call_n].gen_start = 0;
    db.nodes[call_n].gen_count = 0;
}

// Each call of function value F in the instance calls the lifted function
// `bname`, handing it the instance's parameters `cnames` after F's own
// arguments; the instance takes those parameters after its written ones.
fn rewrite_block_calls(
    db:      CompilerDb&,
    inst:    i32,
    calls:   const i32[>..]&,
    bname:   const u8[:],
    bsym:    i32,
    plan:    const BlockPlan&,
    bl:      const BlockLists&,
    cnames:  const u8[..64][>..]&,
    written: i32,
) {
    for c in calls {
        let sp = db.nodes[c].span;
        db.nodes[c].span = put_text_at(db, bname, sp.file_id, sp.line, sp.col);
        db.nodes[c].ref_sym = bsym;
        for nm in cnames {
            append_child(db, c, new_node(db, AstKind.Ident, put_text_at(db, nm[..], sp.file_id, sp.line, sp.col)));
        }
    }
    let isp = db.nodes[inst].span;
    let cfile = db.nodes[plan.tb].span.file_id;
    var after = nth_param(db, inst, dec_i32(written));
    for i in cnames.len {
        let p = new_node(db, AstKind.ParamDecl, put_text_at(db, cnames[i][..], isp.file_id, isp.line, isp.col));
        db.nodes[p].aux_span = put_text_at(db, bl.cap_types[i][..], cfile, isp.line, isp.col);
        insert_child_after(db, inst, after, p);
        after = p;
    }
}

// The key of an instance for a call passing function values: its
// template's type arguments, then each function value, a named one by its
// qualified name, a block by its call (an instance of its own). Also the
// texts its name is mangled from.
fn fv_instance_key(
    db:     const CompilerDb&,
    call_n: i32,
    tmpl:   i32,
    texts:  const u8[..128][>..]&,
    utexts: const u8[..128][>..]&,
    extras: const i32[>..]&,
    key:    u8[..640]&,
    ntexts: u8[..128][>..]&,
) -> bool {
    var all: u8[..128][>..] = [];
    ntexts.clear();
    for t in texts { all.push(t); ntexts.push(t); }
    for t in utexts { all.push(t); ntexts.push(t); }
    for x in extras {
        var b: u8[..128] = [];
        if db.nodes[x].kind == AstKind.TrailingBlock {
            var num: u8[>..] = [];
            format_int(num, call_n);
            guard append_bounded_str_checked(b, "block@") && append_bounded_str_checked(b, num[..]) else { return false; }
            all.push(b);
            var nb: u8[..128] = [];
            copy_bounded_str(nb, "blk");
            ntexts.push(nb);
        } else {
            let s = named_fv_sym(db, x);
            guard s >= 0 && append_bounded_str_checked(b, "fn ") && append_bounded_str_checked(b, trim_ascii_ws(text_of(db, db.symbols[s].qual_span))) else { return false; }
            all.push(b);
            var nb: u8[..128] = [];
            copy_bounded_str(nb, strip_ns_prefix(trim_ascii_ws(text_of(db, db.symbols[s].name_span))));
            ntexts.push(nb);
        }
    }
    return mono_key_of(tmpl, all, key);
}

// Instantiates a call passing function values that infer_generic_call
// decided (gc.fvs): true where it now calls an instance; false, with a
// note on its trailing block, where hiss leaves it out (the caller is
// skipped). The instance's names and types are those of the template's
// with gc's type arguments; each use of a named function value calls it
// by name (rewrite_named_fv); a block is lifted (make_lifted_fn).
// Whether a function is an instance of template tmpl (MonoTables).
fn is_instance_of(mt: const MonoTables&, fn_n: i32, tmpl: i32) -> bool {
    for k in mt.nodes.len {
        if mt.nodes[k] == fn_n && mt.templates[k] == tmpl { return true; }
    }
    return false;
}

// The type parameters of a call's template that its type arguments bind
// (`pnames`, with `texts`; its untyped parameters' types `utexts`) and
// those its function values take (`fvnames`), from infer_generic_call's
// choice. False where a text is too long.
fn fv_choice_names(
    db:      const CompilerDb&,
    gc:      const GenericChoice&,
    pnames:  u8[..64][>..]&,
    fvnames: u8[..64][>..]&,
    texts:   u8[..128][>..]&,
    utexts:  u8[..128][>..]&,
) -> bool {
    var gnames: u8[..64][>..] = [];
    collect_gen_param_names(db, gc.tmpl, gnames);
    for i in gnames.len {
        if fv_param_listed(gc.fvs, i as i32) { fvnames.push(gnames[i]); } else { pnames.push(gnames[i]); }
    }
    for i in gc.texts.len {
        var b: u8[..128] = [];
        guard copy_bounded_str_checked(b, gc.texts[i][..]) else { return false; }
        if i < pnames.len { texts.push(b); } else { utexts.push(b); }
    }
    return true;
}

// Lifts a call's trailing block into the caller's module and points each
// call of its function value in the instance `inst` (named, typed, its
// calls of F unchanged) at it, with the captured variables (bl); "", or
// why hiss leaves the call out, before anything is changed.
fn lift_block(
    db:      CompilerDb&,
    call_n:  i32,
    caller:  i32,
    inst:    i32,
    fvnames: const u8[..64][>..]&,
    extras:  const i32[>..]&,
    written: i32,
    mt:      const MonoTables&,
    bl:      BlockLists&,
) -> const u8[:] {
    type_check_function(db, inst);
    var plan = BlockPlan { .. };
    plan.tb = extras[dec_i64(extras.len)];
    var calls: i32[>..] = [];
    let pw = plan_block_call(db, call_n, caller, inst, fvnames[dec_i64(fvnames.len)][..], plan, bl, calls);
    guard pw.len == 0 else { return pw; }
    var cnames: u8[..64][>..] = [];
    for c in bl.caps {
        var nm: u8[..64] = [];
        guard fresh_param_name(db, inst, c.name[..], cnames, nm) else { return "block argument naming a variable hiss does not pass to it"; }
        cnames.push(nm);
    }
    var bname: u8[..128] = [];
    lifted_name(db, caller, mt, bname);
    let blk = make_lifted_fn(db, caller, plan, bl, bname[..]);
    guard blk >= 0 else { return "block argument hiss does not lift"; }
    process_fn_decl(db, blk, false);
    type_check_function(db, blk);
    var use = FV_DROPPED;
    for c in calls {
        let u = fv_value_use(db, c);
        if u == FV_USED || (u == FV_PASSED && use == FV_DROPPED) { use = u; }
    }
    var res: u8[..256] = [];
    let cfile = db.nodes[caller].span.file_id;
    guard block_result_type(db, blk, use, cfile, res) else { return "block argument whose value hiss does not type"; }
    if res.len > 0 { db.nodes[blk].aux_span = put_text_at(db, res[..], cfile, db.nodes[blk].span.line, db.nodes[blk].span.col); }
    guard !fv_tail_problem(db, inst, fvnames, extras, res[..]) else { return "generic call of a function whose result type goose infers"; }
    let bsym = attach_fn(db, blk, db.nodes[caller].parent);
    rewrite_block_calls(db, inst, calls, bname[..], bsym, plan, bl, cnames, written);
    process_fn_decl(db, inst, false);
    return "";
}

fn instantiate_fv_call(db: CompilerDb&, call_n: i32, caller: i32, gc: const GenericChoice&, mt: MonoTables&) -> bool {
    let tmpl = gc.tmpl;
    // A call in an instance of its own template: each round would make
    // another (goose rejects the program, §7.7).
    guard !is_instance_of(mt, caller, tmpl) else { return refuse_fv_call(db, call_n, "block argument to its own function's instance, recursively"); }
    var pnames:  u8[..64][>..]  = [];
    var fvnames: u8[..64][>..]  = [];
    var texts:   u8[..128][>..] = [];
    var utexts:  u8[..128][>..] = [];
    guard fv_choice_names(db, gc, pnames, fvnames, texts, utexts) else { return refuse_fv_call(db, call_n, "generic call with a type argument too long for hiss"); }
    var extras: i32[>..] = [];
    call_extra_nodes(db, call_n, gc.fvs.len as i32, extras);
    guard extras.len == fvnames.len else { return refuse_fv_call(db, call_n, "generic call hiss does not instantiate"); }
    let written = sub_i32(count_call_args(db, call_n), extras.len as i32);
    let tb = call_trailing_block(db, call_n);
    var key:    u8[..640]      = [];
    var ntexts: u8[..128][>..] = [];
    guard fv_instance_key(db, call_n, tmpl, texts, utexts, extras, key, ntexts) else { return refuse_fv_call(db, call_n, "generic call with a type argument too long for hiss"); }
    var none: Capture[>..] = [];
    let existing = find_mono_text(mt.keys, key[..]);
    if existing >= 0 && tb < 0 {
        point_fv_call(db, call_n, extras, written, none, mt.names[existing][..], mt.syms[existing]);
        return true;
    }
    guard count_tmpl_insts(mt.templates, tmpl) < 512 else { return refuse_fv_call(db, call_n, "generic instantiation limit exceeded (512)"); }
    var mname: u8[..128] = [];
    unique_mono_name(db, mt, tmpl, ntexts, mname);
    let inst = detached_clone(db, tmpl, mname[..], pnames, texts, utexts);
    guard inst >= 0 else { return refuse_fv_call(db, call_n, "generic call hiss does not instantiate"); }
    guard tb >= 0 || !fv_tail_problem(db, inst, fvnames, extras, "") else { return refuse_fv_call(db, call_n, "generic call of a function whose result type goose infers"); }
    for k in extras.len {
        guard db.nodes[extras[k]].kind != AstKind.TrailingBlock else { continue; }
        guard rewrite_named_fv(db, inst, fvnames[k][..], named_fv_sym(db, extras[k])) else { return refuse_fv_call(db, call_n, "function value hiss does not resolve"); }
    }
    process_fn_decl(db, inst, false);
    var pnames_b:  u8[..64][>..]  = [];
    var ptypes:    u8[..256][>..] = [];
    var caps:      Capture[>..]   = [];
    var cap_types: u8[..256][>..] = [];
    var bl = BlockLists { pnames: pnames_b, ptypes: ptypes, caps: caps, cap_types: cap_types };
    if tb >= 0 {
        let why = lift_block(db, call_n, caller, inst, fvnames, extras, written, mt, bl);
        guard why.len == 0 else { return refuse_fv_call(db, call_n, why); }
    }
    let isym = attach_fn(db, inst, db.nodes[tmpl].parent);
    mt.keys.push(key);
    mt.names.push(mname);
    mt.nodes.push(inst);
    mt.syms.push(isym);
    mt.templates.push(tmpl);
    point_fv_call(db, call_n, extras, written, bl.caps, mname[..], isym);
    return true;
}

// One round of instantiating the generic functions that calls without type
// arguments call (sema/generics.goose decides each call), in every function
// but a generic one. How many calls it pointed at an instance.
fn infer_round(db: CompilerDb&, mt: MonoTables&) -> i32 {
    var names = dictionary<u64, i32> {};
    generic_fn_names(db, names);
    var fns: i32[>..] = [];
    plain_fns(db, fns, true);
    var made:    i32      = 0;
    var sites:   i32[>..] = [];
    var callers: i32[>..] = [];
    for fn_n in fns {
        var cur = fn_n;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            let k = db.nodes[cur].kind;
            let named = names.get(hash(strip_ns_prefix(text_of(db, db.nodes[cur].span)))) != null;
            if (k == AstKind.CallExpr || k == AstKind.UfcsCallExpr) && db.nodes[cur].gen_count == 0 && named {
                let gc = infer_generic_call(db, cur, fn_n);
                if gc.tmpl >= 0 && gc.fvs.len > 0 {
                    sites.push(cur);
                    callers.push(fn_n);
                }
                else if gc.tmpl >= 0 && instantiate_choice(db, cur, gc, mt) { made = inc_i32(made); }
                else if gc.concrete >= 0 { point_at_concrete(db, cur, gc.concrete); }
                else if gc.why.len > 0 { point_at_generic(db, cur, gc.generic); }
            }
            cur = advance_preorder(db, fn_n, cur);
        }
    }
    // Calls passing function values change their callers' trees: once the
    // walk is done.
    for i in sites.len {
        let gc = infer_generic_call(db, sites[i], callers[i]);
        let g = if gc.tmpl >= 0 { gc.tmpl } else { gc.generic };
        if gc.tmpl >= 0 && gc.fvs.len > 0 && instantiate_fv_call(db, sites[i], callers[i], gc, mt) { made = inc_i32(made); }
        else if g >= 0 { point_at_generic(db, sites[i], g); }
    }
    return made;
}

// The generic functions no call instantiated, as far as the byte buffer
// specialization takes them (try_specialize_single_byte_buf_fn). True if
// it took one.
fn specialize_byte_buf_templates(db: CompilerDb&, mt: const MonoTables&) -> bool {
    var changed = false;
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if db.nodes[cur].kind == AstKind.FnDecl && db.nodes[cur].gen_count == 1 && !i32_in_slice(mt.templates[..], cur) {
                if try_specialize_single_byte_buf_fn(db, cur) { changed = true; }
            }
            cur = db.nodes[cur].next;
        }
    }
    return changed;
}

// Instantiates the generic functions the program calls, and types every
// function: first those calls with type arguments call, then those whose
// type arguments goose infers from the arguments, round by round, each
// typed again (an instance's calls, and calls of instances, type the
// next). What none instantiated, the byte buffer specialization may take.
fn monomorphize_generics(db: CompilerDb&, mono_templates: i32[>..]&, mono_nodes: i32[>..]&) {
    var keys:  u8[..640][>..] = [];
    var names: u8[..128][>..] = [];
    var syms:  i32[>..]       = [];
    var mt = MonoTables { templates: mono_templates, nodes: mono_nodes, keys: keys, names: names, syms: syms };
    monomorphize_explicit(db, mt);
    type_check_all_functions(db);
    for round in 16 {
        guard infer_round(db, mt) > 0 else { break; }
        monomorphize_explicit(db, mt);
        retype_all_functions(db);
    }
    if specialize_byte_buf_templates(db, mt) { retype_all_functions(db); }
}

// Types every function again, as the first time: the coercions an earlier
// pass marked against what a call meant then are dropped first (a call
// pointed at an instance since takes its arguments at other types).
fn retype_all_functions(db: CompilerDb&) {
    for i in db.nodes.len { db.nodes[i].coerce_ty = TyKind.Unknown; }
    type_check_all_functions(db);
}

fn is_import_diag_msg(msg: const u8[:]) -> bool {
    return slice_starts_with(msg, "imported module not found") || msg == "circular import cycle detected";
}

fn emit_frontend_diag(db: const CompilerDb&, node_id: i32, out: u8[>..]&) -> bool {
    let sp = db.nodes[node_id].span;
    let msg = text_of(db, db.nodes[node_id].aux_span);
    let fid = sp.file_id;
    let is_targ = fid >= 0 && fid < db.files.len && db.files[fid].is_target;
    let is_imp = is_import_diag_msg(msg);
    if !is_targ && is_imp {
        return false;
    }
    let fatal = is_targ && !is_imp;
    out.append(file_path_of(db, fid));
    out.append(":");
    format_int(out, sp.line);
    out.append(":");
    format_int(out, sp.col);
    out.append(if fatal { ": hiss: error: " } else { ": hiss: warning: " });
    out.append(msg);
    out.append("\n");
    return fatal;
}

fn format_frontend_diags(db: const CompilerDb&, out: u8[>..]&) -> bool {
    var has_err = false;
    for i in db.nodes.len {
        let k = db.nodes[i].kind;
        if k == AstKind.DiagNote {
            if emit_frontend_diag(db, i as i32, out) {
                has_err = true;
            }
        } else if k == AstKind.UnresolvedHazard {
            let p = db.nodes[i].parent;
            if p >= 0 && p < db.nodes.len && db.nodes[p].kind == AstKind.Module {
                if emit_frontend_diag(db, i as i32, out) {
                    has_err = true;
                }
            }
        }
    }
    return has_err;
}

fn prepare_and_analyze_db(
    cdb:  CompilerDb&,
    opts: const EmitOptions&,
    st:   AnalysisState&,
) -> bool {
    var cfg = default_config();
    cfg.debug_mode = opts.debug_mode;
    cfg.follow_imports = opts.follow_imports;
    cfg.bounded_loops = opts.bounded_loops;
    // Where hiss read every module the program imports, a call of a
    // function it does not declare may be one into std.
    st.closed_world = program_reads_all_imports(cdb);
    if st.closed_world { add_std_decls(cdb); }
    build_hir(cdb, cfg);
    var mono_templates: i32[>..] = [];
    var mono_nodes:     i32[>..] = [];
    monomorphize_generics(cdb, mono_templates, mono_nodes);
    classify_consts(cdb, opts.debug_mode);
    analyze_functions_mono(cdb, st, opts.fn_filter[..], mono_templates[..], mono_nodes[..]);
    settle_emit_skips(cdb, st);
    // A call constant with a call that call_const_problem refuses is left
    // out, and the functions naming it skipped, which may leave out more.
    for round in inc_i64(cdb.symbols.len) {
        guard settle_call_consts(cdb, st) else { break; }
        finish_analysis(cdb, st);
        settle_emit_skips(cdb, st);
    }
    return !config_has_overflow(cfg);
}

// What translating or checking a file found. all_translated: nothing left
// out, no function and no other declaration, which --strict requires.
// has_errors: the source has an error (a declaration hiss does not parse,
// say), which the CLI exits 1 on; a skipped function is none. The counts
// are what the CLI's summary line says (write_run_summary).
struct RunResult {
    io_ok:          bool = false,
    all_translated: bool = false,
    has_errors:     bool = false,
    fns:            i32  = 0,
    fns_translated: i32  = 0,
    // Of those translated, the extern fns declared opaque.
    fns_opaque: i32 = 0,
    // Extern fns whose calls are a Hiss builtin: not declared, not left out.
    builtin_externs: i32 = 0,
    structs_left:    i32 = 0,
    enums_left:      i32 = 0,
    aliases_left:    i32 = 0,
    consts_left:     i32 = 0,
    globals_left:    i32 = 0,
}

// Counts the functions selected and translated, and the declarations left
// out by kind (collect_decl_skips), into `r`. An extern fn declared opaque
// is a function translated, one skipped (with effects, without --io) a
// function left out, and one whose calls are a Hiss builtin is counted on
// its own.
fn tally_run(db: const CompilerDb&, st: const AnalysisState&, decls: const DeclSkip[:], r: RunResult&) {
    for i in st.plans.len {
        if st.plans[i].builtin_extern { r.builtin_externs = inc_i32(r.builtin_externs); }
        // std's declarations (add_std_decls) are no functions of the program.
        guard st.plans[i].selected && !st.plans[i].std_decl else { continue; }
        r.fns = inc_i32(r.fns);
        guard !st.plans[i].skipped else { continue; }
        r.fns_translated = inc_i32(r.fns_translated);
        if is_extern_fn(db, st.plans[i].fn_node) { r.fns_opaque = inc_i32(r.fns_opaque); }
    }
    for d in decls {
        let k = d.kind[..];
        if k == "struct" { r.structs_left = inc_i32(r.structs_left); }
        else if k == "enum" { r.enums_left = inc_i32(r.enums_left); }
        else if k == "type" { r.aliases_left = inc_i32(r.aliases_left); }
        else if k == "var" { r.globals_left = inc_i32(r.globals_left); }
        else { r.consts_left = inc_i32(r.consts_left); }
    }
}

fn append_left_count(out: u8[>..]&, n: i32, one: const u8[:], many: const u8[:], parts: i32&) {
    guard n > 0 else { return; }
    out.append(if parts == 0 { "; left out " } else { ", " });
    format_int(out, n);
    out.append(" ");
    out.append(if n == 1 { one } else { many });
    parts = inc_i32(parts);
}

// The line the CLI writes last on stderr for `hiss lean` and `hiss check`:
// "hiss: translated 3 of 8 functions; left out 5 functions, 1 struct, 1
// type alias, 1 global", or "...; nothing left out". Extern fns declared
// opaque are named among those translated, "(2 opaque externs)", and those
// written as a builtin at the end, "; 1 builtin extern fn".
fn write_run_summary(r: const RunResult&, out: u8[>..]&) {
    out.append("hiss: translated ");
    format_int(out, r.fns_translated);
    out.append(" of ");
    format_int(out, r.fns);
    out.append(if r.fns == 1 { " function" } else { " functions" });
    if r.fns_opaque > 0 {
        out.append(" (");
        format_int(out, r.fns_opaque);
        out.append(if r.fns_opaque == 1 { " opaque extern)" } else { " opaque externs)" });
    }
    var parts: i32 = 0;
    append_left_count(out, sub_i32(r.fns, r.fns_translated), "function", "functions", parts);
    append_left_count(out, r.structs_left, "struct", "structs", parts);
    append_left_count(out, r.enums_left, "enum", "enums", parts);
    append_left_count(out, r.aliases_left, "type alias", "type aliases", parts);
    append_left_count(out, r.consts_left, "constant", "constants", parts);
    append_left_count(out, r.globals_left, "global", "globals", parts);
    if parts == 0 { out.append("; nothing left out"); }
    if r.builtin_externs > 0 {
        out.append("; ");
        format_int(out, r.builtin_externs);
        out.append(if r.builtin_externs == 1 { " builtin extern fn" } else { " builtin extern fns" });
    }
    out.append("\n");
}

fn run_pipeline_on_db(
    cdb:       CompilerDb&,
    opts:      const EmitOptions&,
    norm_path: const u8[:],
    out:       u8[>..]&,
    diags:     u8[>..]&,
) -> RunResult {
    var plans:       FnPlan[>..]    = [];
    var callees:     i32[>..]       = [];
    var callee_via:  i32[>..]       = [];
    var topo:        i32[>..]       = [];
    var used_types:  i32[>..]       = [];
    var used_consts: i32[>..]       = [];
    var sym_to_plan: i32[>..]       = [];
    var node_abort:  u8[>..]        = [];
    var views:       ViewLocal[>..] = [];
    var node_view:   i32[>..]       = [];
    var gvars:       GlobalVar[>..] = [];
    var g_uses:      u64[>..]       = [];
    var g_writes:    u64[>..]       = [];
    var st = AnalysisState {
        plans:         plans,
        callees:       callees,
        callee_via:    callee_via,
        topo:          topo,
        used_types:    used_types,
        used_consts:   used_consts,
        sym_to_plan:   sym_to_plan,
        node_abort:    node_abort,
        views:         views,
        node_view:     node_view,
        gvars:         gvars,
        g_uses:        g_uses,
        g_writes:      g_writes,
        debug_mode:    opts.debug_mode,
        bounded_loops: opts.bounded_loops,
        allow_io:      opts.allow_io,
    };
    let cfg_ok = prepare_and_analyze_db(cdb, opts, st);
    var decls: DeclSkip[>..] = [];
    collect_decl_skips(cdb, st, decls);
    let clean = emit_lean_module(cdb, st, decls[..], VERSION, norm_path, opts.ns[..], out, diags);
    let has_fe_err = format_frontend_diags(cdb, diags);
    if !cfg_ok { diags.append("hiss: warning: config buffer overflow\n"); }
    var r = RunResult { io_ok: true, all_translated: clean && !has_fe_err && cfg_ok, has_errors: has_fe_err, .. };
    tally_run(cdb, st, decls[..], r);
    return r;
}

// Translates an in-memory Goose source string with explicit options.
fn lean_of_source_opts(
    path:  const u8[:],
    src:   const u8[:],
    opts:  const EmitOptions&,
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool {
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var cdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    var norm_path: u8[>..] = [];
    norm_slashes(path, norm_path);
    add_source_text(cdb, norm_path[..], src, true);
    let r = run_pipeline_on_db(cdb, opts, norm_path[..], out, diags);
    return r.all_translated;
}

// Translates an in-memory Goose source string into a Lean 4 module (release mode).
fn lean_of_source(
    path:  const u8[:],
    src:   const u8[:],
    ns:    const u8[:],
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool {
    var opts = default_emit_options();
    guard copy_bounded_str_checked(opts.ns, ns) else {
        diags.clear();
        diags.append("hiss: error: namespace exceeds 128-byte buffer\n");
        return false;
    }
    return lean_of_source_opts(path, src, opts, out, diags);
}

fn allow_name_parts(allow: u8[..64][>..]&, name: const u8[:]) {
    guard name.len > 0 else { return; }
    push_umbrella_allow(allow, name);
    var first_us: i64 = -1;
    for i in name.len {
        if name[i] == '_' { first_us = i; break; }
    }
    if first_us > 0 {
        push_umbrella_allow(allow, name[..first_us]);
        if inc_i64(first_us) < name.len {
            let tail = name[inc_i64(first_us)..];
            push_umbrella_allow(allow, tail);
            let sub, _, has_us = split_at_str(tail, "_");
            if has_us && sub.len > 0 {
                push_umbrella_allow(allow, sub);
            }
        }
    }
}

fn collect_umbrella_allow(db: const CompilerDb&, fid: i32, allow: u8[..64][>..]&) {
    guard fid >= 0 && fid < db.files.len else { return; }
    let disp = text_of(db, db.files[fid].path_span);
    let top_dir, _, has_slash = split_at_str(disp, "/");
    if has_slash && top_dir.len > 0 {
        push_umbrella_allow(allow, top_dir);
    }
    allow_name_parts(allow, trim_ascii_ws(text_of(db, db.files[fid].ns_span)));
    let mod_id = db.files[fid].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        let k = db.nodes[child].kind;
        if k == AstKind.Namespace && db.nodes[child].aux_span.len > 0 {
            allow_name_parts(allow, trim_ascii_ws(text_of(db, db.nodes[child].span)));
            allow_name_parts(allow, trim_ascii_ws(text_of(db, db.nodes[child].aux_span)));
        } else if k == AstKind.Import {
            let imp = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let first_seg, _, _ = split_at_str(imp, ".");
            if first_seg.len > 0 && !is_stdlib_import(first_seg) {
                push_umbrella_allow(allow, first_seg);
            }
        }
        child = db.nodes[child].next;
    }
}

fn preload_pkg_from_name(db: CompilerDb&, root_dir: const u8[:], name: const u8[:]) {
    guard name.len > 0 else { return; }
    try_preload_named_mod(db, root_dir, name);
    var last_dash: i64 = -1;
    var first_us:  i64 = -1;
    for i in name.len {
        if name[i] == '-' { last_dash = i; }
        if name[i] == '_' && first_us < 0 { first_us = i; }
    }
    if last_dash >= 0 && inc_i64(last_dash) < name.len {
        try_preload_named_mod_kind(db, root_dir, name[inc_i64(last_dash)..], true);
    }
    if first_us > 0 {
        try_preload_named_mod_kind(db, root_dir, name[..first_us], true);
    }
}

fn preload_target_alias_aggregators(db: CompilerDb&, root_dir: const u8[:], fid: i32) {
    var root_nm: u8[..128] = [];
    copy_bounded_str(root_nm, base_name_of_path(root_dir));
    preload_pkg_from_name(db, root_dir, root_nm[..]);
    guard fid >= 0 && fid < db.files.len else { return; }
    var ns_buf: u8[..128] = [];
    copy_bounded_str(ns_buf, trim_ascii_ws(text_of(db, db.files[fid].ns_span)));
    preload_pkg_from_name(db, root_dir, ns_buf[..]);
    let mod_id = db.files[fid].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var child = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.Namespace && db.nodes[child].aux_span.len > 0 {
            var a_buf: u8[..128] = [];
            var t_buf: u8[..128] = [];
            copy_bounded_str(a_buf, trim_ascii_ws(text_of(db, db.nodes[child].span)));
            copy_bounded_str(t_buf, trim_ascii_ws(text_of(db, db.nodes[child].aux_span)));
            preload_pkg_from_name(db, root_dir, a_buf[..]);
            preload_pkg_from_name(db, root_dir, t_buf[..]);
        }
        child = db.nodes[child].next;
    }
}

fn load_file_into_db(
    cdb:       CompilerDb&,
    path:      const u8[:],
    opts:      const EmitOptions&,
    norm_path: u8[>..]&,
) -> bool {
    norm_slashes(path, norm_path);
    if !opts.follow_imports {
        var src: u8[>..] = [];
        guard read_file(path, src) else { return false; }
        add_source_text(cdb, norm_path[..], src[..], true);
        return true;
    }
    var cfg = default_config();
    cfg.follow_imports = true;
    copy_bounded_str(cfg.pkg_map, opts.pkg_map[..]);
    copy_bounded_str(cfg.cache_dir, opts.cache_dir[..]);
    var root_buf: u8[>..] = [];
    if opts.root_dir.len > 0 {
        norm_dir_clean(opts.root_dir[..], root_buf);
    } else {
        norm_dir_clean(dir_of_path(norm_path[..]), root_buf);
    }
    let fid = load_and_parse_file(cdb, root_buf[..], norm_path[..], true);
    guard fid >= 0 else { return false; }
    preload_target_pkg_aggregators(cdb, root_buf[..], norm_path[..]);
    preload_target_alias_aggregators(cdb, root_buf[..], fid);
    var pkgs:  DeclaredPkg[>..] = [];
    var allow: u8[..64][>..]    = [];
    populate_pkg_map_entries(opts.pkg_map[..], pkgs);
    collect_umbrella_allow(cdb, fid, allow);
    var env = ImportEnv {
        root_dir:       root_buf[..],
        pkg_map:        cfg.pkg_map[..],
        cache_dir:      cfg.cache_dir[..],
        pkgs:           pkgs,
        umbrella_allow: allow,
    };
    let initial_count = cdb.files.len;
    for i in initial_count {
        collect_sourced_pkgs_in_file(cdb, env, i as i32);
    }
    for i in initial_count {
        visit_file_imports_env(cdb, cfg, env, i as i32);
    }
    // What a program compiling these files loads besides their imports.
    load_needed_type_files(cdb, cfg, env);
    return true;
}

// Translates a Goose source file on disk with explicit options.
// Returns (io_ok, all_translated).
fn lean_of_file_opts(
    path:  const u8[:],
    opts:  const EmitOptions&,
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool, bool {
    let r = lean_of_file_run(path, opts, out, diags);
    return r.io_ok, r.all_translated;
}

// Translates a Goose source file on disk with explicit options: what
// lean_of_file_opts returns, and whether the source has errors.
fn lean_of_file_run(
    path:  const u8[:],
    opts:  const EmitOptions&,
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> RunResult {
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var cdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    var norm_path: u8[>..] = [];
    guard load_file_into_db(cdb, path, opts, norm_path) else {
        diags.clear();
        diags.append(path);
        diags.append(": error: failed to read file\n");
        return RunResult { .. };
    }
    return run_pipeline_on_db(cdb, opts, norm_path[..], out, diags);
}

// Translates a Goose source file on disk into a Lean 4 module (release mode).
// Returns (io_ok, all_translated).
fn lean_of_file(
    path:  const u8[:],
    ns:    const u8[:],
    out:   u8[>..]&,
    diags: u8[>..]&,
) -> bool, bool {
    var opts = default_emit_options();
    guard copy_bounded_str_checked(opts.ns, ns) else {
        diags.clear();
        diags.append("hiss: error: namespace exceeds 128-byte buffer\n");
        return false, false;
    }
    return lean_of_file_opts(path, opts, out, diags);
}

// Reports translatable and skipped functions for a Goose source file with options.
// Returns (io_ok, all_translated).
fn check_file_opts(path: const u8[:], opts: const EmitOptions&, report: u8[>..]&) -> bool, bool {
    let r = check_file_run(path, opts, report);
    return r.io_ok, r.all_translated;
}

// An extern fn, which has no body to translate: `opaque (pure)` or
// `opaque (io)`, declared opaque (emit/lean.goose write_extern_decl), or
// `builtin`, whose calls are a Hiss builtin; with its C symbol.
fn report_extern(cdb: const CompilerDb&, p: const FnPlan, name: const u8[:], report: u8[>..]&) {
    if p.builtin_extern {
        report.append("builtin ");
    } else {
        report.append(if p.uses_io { "opaque (io) " } else { "opaque (pure) " });
    }
    report.append(name);
    report.append(" = \"");
    report.append(extern_c_symbol(cdb, p.fn_node));
    report.append("\"");
    if p.builtin_extern {
        report.append(" (");
        report.append(lean_scalar_builtin_name(name));
        report.append(")");
    }
    report.append("\n");
}

// Reports translatable and skipped functions, then the other declarations
// left out: what check_file_opts returns, whether the source has errors,
// and the counts.
fn check_file_run(path: const u8[:], opts: const EmitOptions&, report: u8[>..]&) -> RunResult {
    report.clear();
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var cdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    var norm_path: u8[>..] = [];
    guard load_file_into_db(cdb, path, opts, norm_path) else {
        report.append(path);
        report.append(": error: failed to read file\n");
        return RunResult { .. };
    }
    var plans:       FnPlan[>..]    = [];
    var callees:     i32[>..]       = [];
    var callee_via:  i32[>..]       = [];
    var topo:        i32[>..]       = [];
    var used_types:  i32[>..]       = [];
    var used_consts: i32[>..]       = [];
    var sym_to_plan: i32[>..]       = [];
    var node_abort:  u8[>..]        = [];
    var views:       ViewLocal[>..] = [];
    var node_view:   i32[>..]       = [];
    var gvars:       GlobalVar[>..] = [];
    var g_uses:      u64[>..]       = [];
    var g_writes:    u64[>..]       = [];
    var st = AnalysisState {
        plans:         plans,
        callees:       callees,
        callee_via:    callee_via,
        topo:          topo,
        used_types:    used_types,
        used_consts:   used_consts,
        sym_to_plan:   sym_to_plan,
        node_abort:    node_abort,
        views:         views,
        node_view:     node_view,
        gvars:         gvars,
        g_uses:        g_uses,
        g_writes:      g_writes,
        debug_mode:    opts.debug_mode,
        bounded_loops: opts.bounded_loops,
        allow_io:      opts.allow_io,
    };
    let cfg_ok = prepare_and_analyze_db(cdb, opts, st);
    let has_err = format_frontend_diags(cdb, report);
    var all_ok = cfg_ok && !has_err;
    for i in st.plans.len {
        let p = st.plans[i];
        let name = if p.mono_name.len > 0 { p.mono_name[..] } else { trim_ascii_ws(text_of(cdb, cdb.nodes[p.fn_node].span)) };
        if p.builtin_extern || (p.selected && !p.skipped && is_extern_fn(cdb, p.fn_node)) {
            report_extern(cdb, p, name, report);
            continue;
        }
        if !p.selected { continue; }
        if p.skipped {
            all_ok = false;
            report.append("skip ");
            report.append(name);
            report.append(": unsupported ");
            report.append(p.skip_reason[..]);
            report.append(" (");
            report.append(file_path_of(cdb, p.file_id));
            report.append(":");
            format_int(report, p.skip_line);
            report.append(":");
            format_int(report, p.skip_col);
            report.append(")\n");
        } else {
            report.append(if p.may_abort { "ok (abort) " } else { "ok (pure) " });
            report.append(name);
            report.append("\n");
        }
    }
    var decls: DeclSkip[>..] = [];
    collect_decl_skips(cdb, st, decls);
    write_check_decl_lines(cdb, decls[..], report);
    var r = RunResult { io_ok: true, all_translated: all_ok && decls.len == 0, has_errors: has_err, .. };
    tally_run(cdb, st, decls[..], r);
    return r;
}

// `hiss check`'s line for each declaration left out, after the functions':
// "skip struct Opt: unsupported field Opt.a: i64? (f.goose:1:15)".
fn write_check_decl_lines(db: const CompilerDb&, decls: const DeclSkip[:], report: u8[>..]&) {
    for d in decls {
        report.append("skip ");
        report.append(d.kind[..]);
        report.append(" ");
        report.append(trim_ascii_ws(text_of(db, d.name)));
        report.append(": unsupported ");
        report.append(d.reason[..]);
        report.append(" (");
        report.append(file_path_of(db, d.file_id));
        report.append(":");
        format_int(report, d.line);
        report.append(":");
        format_int(report, d.col);
        report.append(")\n");
    }
}

// Reports translatable and skipped functions for a Goose source file on disk.
fn check_file(path: const u8[:], report: u8[>..]&) -> bool, bool {
    var opts = default_emit_options();
    return check_file_opts(path, opts, report);
}

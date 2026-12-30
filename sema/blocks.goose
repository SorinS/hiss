// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Calls that pass a generic function a block or a named function as a
// function value (goose_spec.md §7.6). goose checks a block's body inline
// at each call `F(...)` of the value, as text of the function the block is
// written in, its parameters bound as an untyped parameter or an
// un-annotated `let` binds (§4.1), the caller's variables reached through
// (§7.5). hiss writes the block as a function lifted into the caller's
// module, whose parameters are the block's and then the caller's variables
// it names, and an instance of the generic function per call site, whose
// every `F(...)` calls the lifted function, handing it those variables
// (hiss.goose, instantiate_fv_call). This module reads what such a call
// is: a block's parameters, the variables it captures, the calls of a
// function value in a body, and why hiss leaves a call out where a lifted
// function would not mean what the block does.

import std;
import model.db;
import config.loader;

// A parameter of a trailing block, as written before its `=>`: a name, a
// type where one is written (a span of the block's text, in the caller's
// file), `var`.
struct BlockParam {
    name:   u8[..64] = [],
    ty:     Span,
    typed:  bool = false,
    is_var: bool = false,
}

// A variable of the caller that a block names: its name and declaration
// (var_decl_at).
struct Capture {
    name: u8[..64] = [],
    decl: i32      = -1,
}

fn blk_ident_byte(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_';
}

// Whether a text is one identifier, as goose writes a variable's name.
fn is_plain_name(s: const u8[:]) -> bool {
    guard s.len > 0 && !(s[0] >= '0' && s[0] <= '9') else { return false; }
    for b in s {
        if !blk_ident_byte(b) { return false; }
    }
    return true;
}

// The identifier a text starts with (an assignment's root variable: `p`
// of `p.n`, `xs` of `xs[i]`).
fn leading_name(s: const u8[:]) -> const u8[:] {
    let t = trim_ascii_ws(s);
    var n: i64 = 0;
    for b in t {
        if !blk_ident_byte(b) { break; }
        n = inc_i64(n);
    }
    return t[..n];
}

fn name_listed(xs: const u8[..64][>..]&, n: const u8[:]) -> bool {
    for x in xs {
        if x[..] == n { return true; }
    }
    return false;
}

fn push_name_once(xs: u8[..64][>..]&, n: const u8[:]) {
    guard n.len > 0 && n.len <= 64 && !name_listed(xs, n) else { return; }
    var b: u8[..64] = [];
    copy_bounded_str(b, n);
    xs.push(b);
}

// The trailing block a call passes, its last child, or -1.
fn call_trailing_block(db: const CompilerDb&, call_n: i32) -> i32 {
    let last = db.nodes[call_n].last;
    guard last >= 0 && last < db.nodes.len && db.nodes[last].kind == AstKind.TrailingBlock else { return -1; }
    return last;
}

// The written parameters of a trailing block, from the text before its
// `=>`: names, each with an optional `var` and `: type`. False where hiss
// does not read them (a type with `<` or a nested list, a name that is no
// identifier, more than 16). No text, no `=>`: none written (`it`, §7.6).
fn block_params(db: const CompilerDb&, tb: i32, out: BlockParam[..16]&) -> bool {
    out.clear();
    let sp = db.nodes[tb].span;
    let text = text_of(db, sp);
    guard trim_ascii_ws(text).len > 0 else { return true; }
    var start: i64 = 0;
    var depth: i32 = 0;
    for i in add_i64(text.len, 1) {
        let at_end = i == text.len;
        if !at_end {
            let b = text[i];
            if b == '<' || b == '{' { return false; }
            if b == '(' || b == '[' { depth = inc_i32(depth); }
            if b == ')' || b == ']' { depth = dec_i32(depth); }
            guard b == ',' && depth == 0 else { continue; }
        }
        guard out.len < out.cap && block_param_at(db, sp, start, i, out) else { return false; }
        start = inc_i64(i);
    }
    return true;
}

// One parameter, text[s..e] of a block's parameter span.
fn block_param_at(db: const CompilerDb&, sp: Span, s: i64, e: i64, out: BlockParam[..16]&) -> bool {
    let text = text_of(db, sp);
    var a = s;
    for step in sub_i64(e, s) {
        guard a < e && is_ws_char(text[a]) else { break; }
        a = inc_i64(a);
    }
    var p = BlockParam { ty: Span { .. }, .. };
    if sub_i64(e, a) > 4 && text[a..add_i64(a, 4)] == "var " {
        p.is_var = true;
        a = add_i64(a, 4);
        for step in sub_i64(e, a) {
            guard a < e && is_ws_char(text[a]) else { break; }
            a = inc_i64(a);
        }
    }
    let name = leading_name(text[a..e]);
    guard is_plain_name(name) && copy_bounded_str_checked(p.name, name) else { return false; }
    let rest_at = add_i64(a, name.len);
    let rest = trim_ascii_ws(text[rest_at..e]);
    if rest.len > 0 {
        guard rest[0] == ':' && trim_ascii_ws(rest[1..]).len > 0 else { return false; }
        var ts = rest_at;
        for step in sub_i64(e, rest_at) {
            guard ts < e && (is_ws_char(text[ts]) || text[ts] == ':') else { break; }
            ts = inc_i64(ts);
        }
        var te = e;
        for step in sub_i64(e, ts) {
            guard te > ts && is_ws_char(text[dec_i64(te)]) else { break; }
            te = dec_i64(te);
        }
        p.ty = Span { file_id: sp.file_id, at: add_i32(sp.at, ts as i32), len: sub_i64(te, ts) as i32, line: sp.line, col: sp.col };
        p.typed = true;
    }
    out.push(p);
    return true;
}

// The names a `let` declares: its text's, `a` or `a, b`.
fn let_decl_names(db: const CompilerDb&, decl: i32, out: u8[..64][>..]&) {
    let lhs = text_of(db, db.nodes[decl].span);
    var s: i64 = 0;
    for i in add_i64(lhs.len, 1) {
        guard i == lhs.len || lhs[i] == ',' else { continue; }
        push_name_once(out, trim_ascii_ws(lhs[s..i]));
        s = inc_i64(i);
    }
}

fn let_declares(db: const CompilerDb&, decl: i32, name: const u8[:]) -> bool {
    var names: u8[..64][>..] = [];
    let_decl_names(db, decl, names);
    return name_listed(names, name);
}

// The binders a loop declares: the ParamDecls of its binder list.
fn for_binder_named(db: const CompilerDb&, for_n: i32, name: const u8[:]) -> i32 {
    var b = db.nodes[for_n].extra_start;
    for step in db.nodes[for_n].extra_count {
        guard b >= 0 && b < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[b].span)) == name { return b; }
        b = db.nodes[b].next;
    }
    return -1;
}

// A match arm's binder named `name`: a PatVariant of its patterns.
recursive fn pat_binder_named(db: const CompilerDb&, pat: i32, name: const u8[:], depth: i32) -> i32 {
    guard pat >= 0 && pat < db.nodes.len && depth < 32 else { return -1; }
    if db.nodes[pat].kind == AstKind.PatVariant && trim_ascii_ws(text_of(db, db.nodes[pat].aux_span)) == name { return pat; }
    var c = db.nodes[pat].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        let r = pat_binder_named(db, c, name, inc_i32(depth));
        if r >= 0 { return r; }
        c = db.nodes[c].next;
    }
    return -1;
}

fn arm_binder_named(db: const CompilerDb&, arm: i32, name: const u8[:]) -> i32 {
    var pat = db.nodes[arm].extra_start;
    for step in db.nodes[arm].extra_count {
        guard pat >= 0 && pat < db.nodes.len else { break; }
        let r = pat_binder_named(db, pat, name, 0);
        if r >= 0 { return r; }
        pat = db.nodes[pat].next;
    }
    return -1;
}

fn param_named(db: const CompilerDb&, fn_n: i32, name: const u8[:]) -> i32 {
    var p = db.nodes[fn_n].first;
    for step in db.nodes.len {
        guard p >= 0 && p < db.nodes.len else { break; }
        if db.nodes[p].kind == AstKind.ParamDecl && trim_ascii_ws(text_of(db, db.nodes[p].span)) == name { return p; }
        p = db.nodes[p].next;
    }
    return -1;
}

// The declaration of the variable `name` names at node `at` of function
// fn_n, innermost first (goose_spec.md §7.5, §11.1): a `let` before `at`
// in a block around it, a binder of a loop whose body holds `at` (a
// ParamDecl of its binder list), a match arm's binder (a PatVariant), a
// block's parameters (the TrailingBlock), a parameter of fn_n (a
// ParamDecl). -1: no variable of fn_n's, a global or a function.
fn var_decl_at(db: const CompilerDb&, fn_n: i32, at: i32, name: const u8[:]) -> i32 {
    var cur = at;
    for step in db.nodes.len {
        let p = db.nodes[cur].parent;
        guard p >= 0 && p < db.nodes.len else { return -1; }
        let pk = db.nodes[p].kind;
        if pk == AstKind.FnDecl { return if p == fn_n { param_named(db, p, name) } else { -1 }; }
        if pk == AstKind.Block {
            var s = db.nodes[cur].prev;
            for k in db.nodes.len {
                guard s >= 0 && s < db.nodes.len else { break; }
                if db.nodes[s].kind == AstKind.LetDecl && let_declares(db, s, name) { return s; }
                s = db.nodes[s].prev;
            }
        } else if pk == AstKind.ForStmt && db.nodes[p].last == cur {
            let b = for_binder_named(db, p, name);
            if b >= 0 { return b; }
        } else if pk == AstKind.MatchArm {
            let b = arm_binder_named(db, p, name);
            if b >= 0 { return b; }
        } else if pk == AstKind.TrailingBlock {
            var ps: BlockParam[..16] = [];
            let ok = block_params(db, p, ps);
            if !ok || (ps.len == 0 && name == "it") { return p; }
            for bp in ps {
                if bp.name[..] == name { return p; }
            }
        }
        cur = p;
    }
    return -1;
}

// Whether a node lies in the subtree of `root`.
fn within_subtree(db: const CompilerDb&, root: i32, n: i32) -> bool {
    var cur = n;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { return false; }
        if cur == root { return true; }
        cur = db.nodes[cur].parent;
    }
    return false;
}

// Whether a `break` or `continue` leaves no loop of the block (nor, for a
// `break`, a `block` expression) on its way out of it.
fn jump_leaves_block(db: const CompilerDb&, tb: i32, n: i32, is_break: bool) -> bool {
    var cur = db.nodes[n].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && cur != tb else { return true; }
        let k = db.nodes[cur].kind;
        if k == AstKind.ForStmt || k == AstKind.WhileStmt || k == AstKind.LoopStmt { return false; }
        if is_break && k == AstKind.BlockExpr && slice_starts_with(trim_ascii_ws(text_of(db, db.nodes[cur].span)), "block") { return false; }
        if k == AstKind.TrailingBlock { return true; }
        cur = db.nodes[cur].parent;
    }
    return true;
}

// The names a block's body refers to (an identifier, an assignment's
// root variable) and declares (a `let`, a loop's binders, a match arm's
// binders, the parameters of a block inside it), each once, in order. Why
// hiss leaves the block out where its body leaves a call of the function
// value otherwise than by its end (goose_spec.md §7.6, §7.9): a `return`,
// which returns from the function the block is written in, through the
// calls between; a `break` or `continue` of no loop inside the block; a
// `yield`; or where it declares a function.
fn block_names(db: const CompilerDb&, tb: i32, refs: u8[..64][>..]&, decls: u8[..64][>..]&) -> const u8[:] {
    refs.clear();
    decls.clear();
    let body = db.nodes[tb].first;
    guard body >= 0 && body < db.nodes.len else { return ""; }
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let why = block_node_names(db, tb, cur, refs, decls);
        if why.len > 0 { return why; }
        cur = advance_preorder(db, body, cur);
    }
    return "";
}

fn block_node_names(db: const CompilerDb&, tb: i32, n: i32, refs: u8[..64][>..]&, decls: u8[..64][>..]&) -> const u8[:] {
    let k = db.nodes[n].kind;
    if k == AstKind.ReturnStmt { return "block argument that returns from the function it is written in"; }
    if k == AstKind.YieldExpr { return "block argument that yields"; }
    if k == AstKind.FnDecl { return "block argument declaring a function"; }
    if (k == AstKind.BreakStmt || k == AstKind.ContinueStmt) && jump_leaves_block(db, tb, n, k == AstKind.BreakStmt) {
        return "block argument whose break or continue leaves it";
    }
    if k == AstKind.Ident {
        let t = trim_ascii_ws(text_of(db, db.nodes[n].span));
        if is_plain_name(t) { push_name_once(refs, t); }
        return "";
    }
    if k == AstKind.AssignStmt {
        if (db.nodes[n].flags & ASSIGN_FLAG_MULTI) != 0 {
            var t = db.nodes[n].extra_start;
            for c in db.nodes[n].extra_count {
                guard t >= 0 && t < db.nodes.len else { break; }
                subtree_ident_names(db, t, refs);
                t = db.nodes[t].next;
            }
        } else {
            push_name_once(refs, leading_name(text_of(db, db.nodes[n].span)));
        }
        return "";
    }
    if k == AstKind.LetDecl {
        let_decl_names(db, n, decls);
        return "";
    }
    if k == AstKind.ForStmt {
        var b = db.nodes[n].extra_start;
        for c in db.nodes[n].extra_count {
            guard b >= 0 && b < db.nodes.len else { break; }
            push_name_once(decls, trim_ascii_ws(text_of(db, db.nodes[b].span)));
            b = db.nodes[b].next;
        }
        return "";
    }
    if k == AstKind.MatchArm {
        var pat = db.nodes[n].extra_start;
        for c in db.nodes[n].extra_count {
            guard pat >= 0 && pat < db.nodes.len else { break; }
            pat_binder_names(db, pat, decls, 0);
            pat = db.nodes[pat].next;
        }
        return "";
    }
    if k == AstKind.TrailingBlock {
        var ps: BlockParam[..16] = [];
        guard block_params(db, n, ps) else { return "block argument whose parameters hiss does not read"; }
        if ps.len == 0 { push_name_once(decls, "it"); }
        for bp in ps { push_name_once(decls, bp.name[..]); }
    }
    return "";
}

recursive fn subtree_ident_names(db: const CompilerDb&, n: i32, refs: u8[..64][>..]&) {
    guard n >= 0 && n < db.nodes.len else { return; }
    if db.nodes[n].kind == AstKind.Ident {
        let t = trim_ascii_ws(text_of(db, db.nodes[n].span));
        if is_plain_name(t) { push_name_once(refs, t); }
    }
    var c = db.nodes[n].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        subtree_ident_names(db, c, refs);
        c = db.nodes[c].next;
    }
}

recursive fn pat_binder_names(db: const CompilerDb&, pat: i32, out: u8[..64][>..]&, depth: i32) {
    guard pat >= 0 && pat < db.nodes.len && depth < 32 else { return; }
    if db.nodes[pat].kind == AstKind.PatVariant { push_name_once(out, trim_ascii_ws(text_of(db, db.nodes[pat].aux_span))); }
    var c = db.nodes[pat].first;
    for step in db.nodes.len {
        guard c >= 0 && c < db.nodes.len else { break; }
        pat_binder_names(db, c, out, inc_i32(depth));
        c = db.nodes[c].next;
    }
}

// Whether a function's body holds a node of kind k: a function it
// declares, whose name a block's might be (§7.5), which the lifted
// function would not see; a construct hiss does not parse, a declaration
// among them (`let x: i64;`), which would hide a variable the block names.
fn body_holds(db: const CompilerDb&, fn_n: i32, k: AstKind) -> bool {
    let body = db.nodes[fn_n].last;
    guard body >= 0 && body < db.nodes.len && db.nodes[body].kind == AstKind.Block else { return false; }
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == k { return true; }
        cur = advance_preorder(db, body, cur);
    }
    return false;
}

// The parameter names a block's body binds: those written, else `it`
// where its function value is called with one argument (§7.6).
fn block_param_names(params: const BlockParam[..16]&, arity: i32, out: u8[..64][>..]&) {
    out.clear();
    if params.len == 0 && arity == 1 { push_name_once(out, "it"); }
    for p in params { push_name_once(out, p.name[..]); }
}

// The variables of the caller a block names, in the order its body first
// names them (block_names): each a name the block neither binds nor
// declares, of a variable in scope at the call (var_decl_at). Why hiss
// leaves the call out: the block declares a name of a variable of the
// caller in scope there, which a name of its body might mean before the
// declaration; a variable hiss does not pass (one several names of a call
// bind, a reference bound by `.=`, a match arm's binder, a `for &x`
// binder, a block's parameter).
fn block_captures(
    db:     const CompilerDb&,
    call_n: i32,
    caller: i32,
    tb:     i32,
    pnames: const u8[..64][>..]&,
    out:    Capture[>..]&,
) -> const u8[:] {
    out.clear();
    var refs:  u8[..64][>..] = [];
    var decls: u8[..64][>..] = [];
    let why = block_names(db, tb, refs, decls);
    guard why.len == 0 else { return why; }
    for d in decls {
        if !name_listed(pnames, d[..]) && var_decl_at(db, caller, call_n, d[..]) >= 0 {
            return "block argument declaring a name of a variable of its caller";
        }
    }
    let cfile = db.nodes[caller].span.file_id;
    for r in refs {
        guard !name_listed(pnames, r[..]) && !name_listed(decls, r[..]) else { continue; }
        let d = var_decl_at(db, caller, call_n, r[..]);
        if d < 0 {
            // Not the caller's: a global, a function, a type, which the
            // lifted function, in the caller's file, names alike.
            guard find_symbol_in_file(db, cfile, r[..]) >= 0 else { return "block argument naming a variable hiss does not see"; }
            continue;
        }
        let dk = db.nodes[d].kind;
        if dk == AstKind.LetDecl && ((db.nodes[d].extra_flags & LET_FLAG_MULTI) != 0 || db.nodes[d].op_tok == TOK_REBIND) {
            return "block argument naming a variable hiss does not pass to it";
        }
        if dk == AstKind.PatVariant || dk == AstKind.TrailingBlock {
            return "block argument naming a variable hiss does not pass to it";
        }
        let dp = db.nodes[d].parent;
        if dk == AstKind.ParamDecl && !(dp >= 0 && dp < db.nodes.len && db.nodes[dp].kind == AstKind.FnDecl) {
            // A loop's binder: of a ForStmt's binder list (its extra chain).
            let for_n = enclosing_for_of(db, call_n, d);
            if for_n < 0 || (db.nodes[for_n].flags & FOR_FLAG_REF) != 0 {
                return "block argument naming a variable hiss does not pass to it";
            }
        }
        var c = Capture { .. };
        copy_bounded_str(c.name, r[..]);
        c.decl = d;
        out.push(c);
    }
    return "";
}

// The loop around node n whose binder list holds binder b, or -1.
fn enclosing_for_of(db: const CompilerDb&, n: i32, b: i32) -> i32 {
    var cur = db.nodes[n].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && db.nodes[cur].kind != AstKind.FnDecl else { return -1; }
        if db.nodes[cur].kind == AstKind.ForStmt {
            var x = db.nodes[cur].extra_start;
            for k in db.nodes[cur].extra_count {
                guard x >= 0 && x < db.nodes.len else { break; }
                if x == b { return cur; }
                x = db.nodes[x].next;
            }
        }
        cur = db.nodes[cur].parent;
    }
    return -1;
}

// The calls of function value `fname` in function fn_n's body, in order,
// and the identifiers naming it otherwise (handed on as a function value);
// why hiss leaves a call of fn_n out where its body names the value as a
// method, declares a variable of its name, or declares a function.
fn fv_uses(db: const CompilerDb&, fn_n: i32, fname: const u8[:], calls: i32[>..]&, passed: i32[>..]&) -> const u8[:] {
    calls.clear();
    passed.clear();
    let body = db.nodes[fn_n].last;
    guard body >= 0 && body < db.nodes.len && db.nodes[body].kind == AstKind.Block else { return ""; }
    var cur = body;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        let t = trim_ascii_ws(text_of(db, db.nodes[cur].span));
        if k == AstKind.CallExpr && t == fname { calls.push(cur); }
        if k == AstKind.UfcsCallExpr && t == fname { return "function value called as a method"; }
        if k == AstKind.Ident && t == fname { passed.push(cur); }
        if k == AstKind.FnDecl { return "function value of a function that declares a function"; }
        if (k == AstKind.LetDecl && let_declares(db, cur, fname)) || (k == AstKind.AssignStmt && leading_name(t) == fname) {
            return "function value whose name a variable takes";
        }
        if k == AstKind.ForStmt && for_binder_named(db, cur, fname) >= 0 { return "function value whose name a variable takes"; }
        cur = advance_preorder(db, body, cur);
    }
    return "";
}

// Whether a call lies inside a trailing block of its function: it is
// instantiated once that block is lifted (its function, a plain one, is
// walked then).
fn call_in_block(db: const CompilerDb&, call_n: i32, caller: i32) -> bool {
    var cur = db.nodes[call_n].parent;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len && cur != caller else { return false; }
        if db.nodes[cur].kind == AstKind.TrailingBlock { return true; }
        cur = db.nodes[cur].parent;
    }
    return false;
}

// Whether a subtree holds a `guard` whose else does not end by leaving
// (`return`, `break`, `continue`), or that has none: one that skips the
// rest of its block, which hiss on this base writes as an `if` the rest
// runs after either way (fixed by fix/guard-rest-of-block). A block or a
// function with one is left out: its lifted function or its instance
// would mean otherwise.
fn has_guard_that_stays(db: const CompilerDb&, root: i32) -> bool {
    var cur = root;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        if db.nodes[cur].kind == AstKind.GuardStmt {
            let cond = db.nodes[cur].first;
            let els = if cond >= 0 { db.nodes[cond].next } else { -1 };
            guard els >= 0 && els < db.nodes.len else { return true; }
            let last = db.nodes[els].last;
            guard last >= 0 && last < db.nodes.len else { return true; }
            let lk = db.nodes[last].kind;
            if lk != AstKind.ReturnStmt && lk != AstKind.BreakStmt && lk != AstKind.ContinueStmt { return true; }
        }
        cur = advance_preorder(db, root, cur);
    }
    return false;
}

// The arity every call of a function value has, or -1 where they differ.
fn calls_arity(db: const CompilerDb&, calls: const i32[>..]&) -> i32 {
    var arity: i32 = -2;
    for c in calls {
        let n = count_call_args(db, c);
        if arity == -2 { arity = n; } else if arity != n { return -1; }
    }
    return if arity == -2 { 0 } else { arity };
}

// Why hiss leaves out a call of generic function tmpl that passes it a
// block (its last extra argument), the leftover type parameter `fname`
// taking it (sema/generics.goose), where the block's function would not
// mean what the block does; "" where it is instantiated.
fn block_call_problem(db: const CompilerDb&, call_n: i32, caller: i32, tmpl: i32, fname: const u8[:], tb: i32) -> const u8[:] {
    var calls:  i32[>..] = [];
    var passed: i32[>..] = [];
    let uw = fv_uses(db, tmpl, fname, calls, passed);
    guard uw.len == 0 else { return uw; }
    guard passed.len == 0 else { return "block argument its function passes on"; }
    let arity = calls_arity(db, calls);
    guard arity >= 0 else { return "block argument called with different numbers of arguments"; }
    var params: BlockParam[..16] = [];
    guard block_params(db, tb, params) else { return "block argument whose parameters hiss does not read"; }
    if params.len > 0 && params.len != arity { return "block argument whose parameters its calls do not match"; }
    if params.len == 0 && arity > 1 { return "block argument whose parameters its calls do not match"; }
    for p in params {
        if p.is_var { return "block argument with a var parameter"; }
    }
    guard !has_guard_that_stays(db, tb) else { return "block argument with a guard that does not leave"; }
    guard !has_guard_that_stays(db, tmpl) else { return "block argument to a function with a guard that does not leave"; }
    guard !call_in_block(db, call_n, caller) else { return "block argument inside another block argument"; }
    guard !body_holds(db, caller, AstKind.FnDecl) else { return "block argument in a function that declares a function"; }
    guard !body_holds(db, caller, AstKind.UnresolvedHazard) else { return "block argument in a function hiss does not parse whole"; }
    // A recursive caller may be called back through the block: a call cycle
    // of the caller, the instance and the lifted function, which this base
    // writes as definitions in an order Lean rejects (fix/mutual-recursion
    // writes a cycle as one mutual block).
    guard (db.nodes[caller].mod_flags & FN_MOD_RECURSIVE) == 0 else { return "block argument in a recursive function"; }
    var pnames: u8[..64][>..] = [];
    block_param_names(params, arity, pnames);
    var caps: Capture[>..] = [];
    return block_captures(db, call_n, caller, tb, pnames, caps);
}

// Why hiss leaves out a call passing named function `fv` (an identifier
// naming a function) to generic function tmpl as the value of its type
// parameter `fname`: a function declared inside another, whose variables
// it reaches (§7.5).
fn named_fv_problem(db: const CompilerDb&, tmpl: i32, fname: const u8[:], fv: i32) -> const u8[:] {
    var calls:  i32[>..] = [];
    var passed: i32[>..] = [];
    let uw = fv_uses(db, tmpl, fname, calls, passed);
    guard uw.len == 0 else { return uw; }
    let sym = named_fv_sym(db, fv);
    guard sym >= 0 else { return "function value hiss does not resolve"; }
    guard !has_guard_that_stays(db, tmpl) else { return "function value to a function with a guard that does not leave"; }
    let d = db.symbols[sym].decl_node;
    let dp = if d >= 0 && d < db.nodes.len { db.nodes[d].parent } else { -1 };
    guard dp >= 0 && dp < db.nodes.len && db.nodes[dp].kind == AstKind.Module else {
        return "function value of a nested function";
    }
    return "";
}

// The function an identifier passed as a function value names.
fn named_fv_sym(db: const CompilerDb&, fv: i32) -> i32 {
    var sym = db.nodes[fv].ref_sym;
    if sym < 0 || sym >= db.symbols.len {
        sym = find_symbol_in_file(db, db.nodes[fv].span.file_id, trim_ascii_ws(text_of(db, db.nodes[fv].span)));
    }
    guard sym >= 0 && sym < db.symbols.len && db.symbols[sym].kind == SymKind.FnSym else { return -1; }
    return sym;
}

// A note on a call hiss left out after looking at its instance (a type it
// does not infer, a limit): on its trailing block, which keeps the call's
// caller out with that reason (generic_call_problem).
fn fv_note(db: const CompilerDb&, call_n: i32) -> const u8[:] {
    let tb = call_trailing_block(db, call_n);
    guard tb >= 0 else { return ""; }
    return text_of(db, db.nodes[tb].aux_span);
}

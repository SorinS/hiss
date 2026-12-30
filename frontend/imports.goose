// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Multi-root namespace, external package, and import graph resolver with 3-state cycle detection.

import std;
import os;
import model.db;
import config.loader;
import .lexer;
import .parser;

struct DeclaredPkg {
    name: u8[..128] = [],
    root: u8[..512] = [],
}

struct ImportEnv {
    root_dir:       const u8[:],
    pkg_map:        const u8[:],
    cache_dir:      const u8[:],
    pkgs:           DeclaredPkg[>..]&,
    umbrella_allow: u8[..64][>..]&,
}

fn is_stdlib_import(name: const u8[:]) -> bool {
    if name == "std" || name == "os" || name == "json" || name == "math" { return true; }
    if name == "io" || name == "random" || name == "threads" { return true; }
    if name == "dictionary" || name == "slot_pool" || name == "slice_pool" { return true; }
    if name == "base64" || name == "binary" || name == "csv" || name == "exception" { return true; }
    if name == "ffi" || name == "mat" || name == "path" || name == "quat" { return true; }
    return name == "regex" || name == "time" || name == "vec";
}

fn norm_slashes(raw: const u8[:], out: u8[>..]&) {
    out.clear();
    for i in raw.len {
        let b = raw[i];
        out.push(if b == '\\' { '/' } else { b });
    }
}

fn strip_trailing_slashes(s: const u8[:]) -> const u8[:] {
    var cur = s;
    for step in s.len {
        guard cur.len > 1 && cur[dec_i64(cur.len)] == '/' else { break; }
        if cur.len == 3 && cur[1] == ':' { break; }
        cur = cur[..dec_i64(cur.len)];
    }
    return cur;
}

fn norm_dir_clean(raw: const u8[:], out: u8[>..]&) {
    var tmp: u8[>..] = [];
    norm_slashes(raw, tmp);
    let cleaned = strip_trailing_slashes(tmp[..]);
    out.clear();
    out.append(cleaned);
}

fn clean_display_path(raw: const u8[:], root_dir: const u8[:], out: u8[>..]&) {
    var norm: u8[>..] = [];
    norm_slashes(raw, norm);
    var s: const u8[:] = norm[..];
    if slice_starts_with(s, "./") { s = s[2..]; }
    if root_dir.len > 0 && root_dir != "." {
        var rbuf: u8[>..] = [];
        norm_dir_clean(root_dir, rbuf);
        if slice_starts_with(s, rbuf[..]) && s.len > rbuf.len && s[rbuf.len] == '/' {
            s = s[inc_i64(rbuf.len)..];
        }
    }
    for step in 4 {
        if slice_starts_with(s, "../") {
            s = s[3..];
        } else if slice_starts_with(s, "./") {
            s = s[2..];
        } else {
            break;
        }
    }
    out.clear();
    out.append(s);
}

fn dir_of_path(path: const u8[:]) -> const u8[:] {
    var last_slash: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' {
            last_slash = i;
        }
    }
    guard last_slash > 0 && last_slash <= path.len else { return "."; }
    return path[..last_slash];
}

fn parent_of_dir(dir: const u8[:]) -> const u8[:] {
    if dir == "." || dir.len == 0 { return ".."; }
    if slice_ends_with(dir, "/..") || dir == ".." { return "../.."; }
    let parent = dir_of_path(dir);
    return if parent == dir { ".." } else { parent };
}

fn is_abs_path(s: const u8[:]) -> bool {
    if s.len == 0 { return false; }
    if s[0] == '/' || s[0] == '\\' { return true; }
    return s.len > 1 && s[1] == ':';
}

fn is_path_source(s: const u8[:]) -> bool {
    if s == "." || s == ".." { return true; }
    if slice_starts_with(s, "./") || slice_starts_with(s, "../") { return true; }
    if slice_starts_with(s, ".\\") || slice_starts_with(s, "..\\") { return true; }
    return is_abs_path(s);
}

fn join_path_2(dir: const u8[:], rel: const u8[:], out: u8[>..]&) {
    out.clear();
    if is_abs_path(rel) || dir.len == 0 || dir == "." {
        norm_slashes(rel, out);
        return;
    }
    var base: u8[>..] = [];
    norm_dir_clean(dir, base);
    var rbuf: u8[>..] = [];
    norm_slashes(rel, rbuf);
    var bs_end: i64 = base.len;
    var rs_off: i64 = 0;
    for step in 16 {
        let rs = rbuf[rs_off..];
        let bs = base[..bs_end];
        if slice_starts_with(rs, "./") {
            rs_off = add_i64(rs_off, 2);
        } else if rs == "." {
            rs_off = rbuf.len;
            break;
        } else if (slice_starts_with(rs, "../") || rs == "..") && bs.len > 0 && bs != "." && bs != ".." && !slice_ends_with(bs, "/..") {
            let ls = last_byte_idx(bs, '/');
            bs_end = if ls > 0 { ls } else { 0 };
            rs_off = if rs == ".." { rbuf.len } else { add_i64(rs_off, 3) };
        } else {
            break;
        }
    }
    let bs = base[..bs_end];
    let rs = rbuf[rs_off..];
    if bs.len == 0 {
        out.append(if rs.len > 0 { rs } else { "." });
        return;
    }
    out.append(bs);
    if rs.len > 0 {
        if out.len > 0 && out[dec_i64(out.len)] != '/' {
            out.push('/');
        }
        out.append(rs);
    }
}

fn find_existing_file(db: const CompilerDb&, disp_path: const u8[:], disk_path: const u8[:]) -> i32 {
    for i in db.files.len {
        let fid = i as i32;
        if text_of(db, db.files[fid].path_span) == disp_path {
            return fid;
        }
        if text_of(db, db.files[fid].disk_span) == disk_path {
            return fid;
        }
    }
    return -1;
}

fn add_source_text(db: CompilerDb&, disp_path: const u8[:], src: const u8[:], is_target: bool) -> i32 {
    let text_start = db.text.len as i32;
    db.text.append(src);
    let text_len = sub_i32(db.text.len as i32, text_start);
    let path_sp = put_text(db, disp_path);
    let fid = db.files.len as i32;
    db.files.push(SourceFile {
        path_span:   path_sp,
        disk_span:   path_sp,
        text_start:  text_start,
        text_len:    text_len,
        is_target:   is_target,
        visit_state: VisitState.Unvisited,
        ..
    });
    tokenize_file(db, fid);
    parse_module(db, fid);
    db.tokens.clear();
    db.files[fid].tok_start = 0;
    db.files[fid].tok_count = 0;
    return fid;
}

fn load_and_parse_file_pkg(
    db:          CompilerDb&,
    root_dir:    const u8[:],
    disk_path:   const u8[:],
    pkg_root:    const u8[:],
    is_target:   bool,
    is_umbrella: bool,
) -> i32 {
    var norm_disk: u8[>..] = [];
    norm_slashes(disk_path, norm_disk);
    var disp: u8[>..] = [];
    clean_display_path(norm_disk[..], root_dir, disp);
    let existing = find_existing_file(db, disp[..], norm_disk[..]);
    if existing >= 0 {
        if is_target {
            db.files[existing].is_target = true;
            db.files[existing].is_umbrella = false;
        } else if !is_umbrella && db.files[existing].is_umbrella {
            db.files[existing].is_umbrella = false;
            db.files[existing].visit_state = VisitState.Unvisited;
        }
        return existing;
    }
    let text_start = db.text.len;
    guard text_start <= 2147483647 else { return -1; }
    if !read_file(norm_disk[..], db.text) {
        db.text.resize(text_start);
        return -1;
    }
    let text_len = sub_i32(db.text.len as i32, text_start as i32);
    let path_sp = put_text(db, disp[..]);
    let disk_sp = put_text(db, norm_disk[..]);
    var norm_pkg: u8[>..] = [];
    norm_dir_clean(if pkg_root.len > 0 { pkg_root } else { root_dir }, norm_pkg);
    let pkg_sp = put_text(db, norm_pkg[..]);

    let fid = db.files.len as i32;
    db.files.push(SourceFile {
        path_span:     path_sp,
        disk_span:     disk_sp,
        pkg_root_span: pkg_sp,
        text_start:    text_start as i32,
        text_len:      text_len,
        is_target:     is_target,
        is_umbrella:   is_umbrella,
        visit_state:   VisitState.Unvisited,
        ..
    });
    tokenize_file(db, fid);
    parse_module(db, fid);
    db.tokens.clear();
    db.files[fid].tok_start = 0;
    db.files[fid].tok_count = 0;
    return fid;
}

fn load_and_parse_file(
    db:        CompilerDb&,
    root_dir:  const u8[:],
    disk_path: const u8[:],
    is_target: bool,
) -> i32 {
    return load_and_parse_file_pkg(db, root_dir, disk_path, root_dir, is_target, false);
}

fn try_pkg_candidates(base_dir: const u8[:], pkg: const u8[:], out: u8[>..]&) -> bool {
    var rel1: u8[>..] = [];
    rel1.append(pkg);
    rel1.append(".goose");
    join_path_2(base_dir, rel1[..], out);
    if file_exists(out[..]) { return true; }

    var rel2: u8[>..] = [];
    rel2.append(pkg);
    rel2.push('/');
    rel2.append(pkg);
    rel2.append(".goose");
    join_path_2(base_dir, rel2[..], out);
    return file_exists(out[..]);
}

// A package's entry, `<base>/<pkg>.goose`, its root `base` (goose's
// PackageRoot): goose looks in no `<base>/<pkg>/`.
fn try_pkg_candidates_with_root(
    base_dir: const u8[:],
    pkg:      const u8[:],
    pkg_out:  u8[>..]&,
    file_out: u8[>..]&,
) -> bool {
    var rel1: u8[>..] = [];
    rel1.append(pkg);
    rel1.append(".goose");
    join_path_2(base_dir, rel1[..], file_out);
    guard file_exists(file_out[..]) else { return false; }
    norm_dir_clean(base_dir, pkg_out);
    return true;
}

fn dotted_to_slash(dotted: const u8[:], slash_out: u8[>..]&, last_out: u8[>..]&) {
    slash_out.clear();
    last_out.clear();
    var last_dot: i64 = -1;
    for i in dotted.len {
        let b = dotted[i];
        if b == '.' {
            slash_out.push('/');
            last_dot = i;
        } else {
            slash_out.push(b);
        }
    }
    let tail_start = inc_i64(last_dot);
    if tail_start >= 0 && tail_start <= dotted.len {
        last_out.append(dotted[tail_start..]);
    }
}

// The module `a.b` under `base_dir`: `<base>/a/b.goose`, the one file goose
// looks for (goose_spec.md §11.1), and no `a/b/b.goose` or `a/b/mod.goose`.
fn try_dotted_in_base(base_dir: const u8[:], slash_rel: const u8[:], out: u8[>..]&) -> bool {
    var c1: u8[>..] = [];
    c1.append(slash_rel);
    c1.append(".goose");
    join_path_2(base_dir, c1[..], out);
    return file_exists(out[..]);
}

fn last_byte_idx(s: const u8[:], needle: u8) -> i64 {
    var pos: i64 = -1;
    for i in s.len {
        if s[i] == needle { pos = i; }
    }
    return pos;
}

fn is_ascii_alnum(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9');
}

fn is_commit_hash(ref_str: const u8[:]) -> bool {
    guard ref_str.len >= 7 && ref_str.len <= 40 else { return false; }
    for b in ref_str {
        guard is_hex_byte(b) else { return false; }
    }
    return true;
}

fn append_hex8_fnv1a(s: const u8[:], out: u8[>..]&) {
    var h: u64 = 14695981039346656037;
    for b in s {
        h = (h ^ b) * 1099511628211;
    }
    let hi:  u32         = (h >> 32) as! u32;
    let hex: const u8[:] = "0123456789abcdef";
    var shift: u32 = 28;
    for step in 8 {
        let nib = (hi >> shift) & 15;
        out.push(hex[nib]);
        if shift >= 4 { shift = shift - 4; }
    }
}

fn parse_git_source(text: const u8[:], url_out: u8[>..]&, ref_out: u8[>..]&) -> bool {
    url_out.clear();
    ref_out.clear();
    guard text.len > 0 && !is_path_source(text) else { return false; }
    let at = last_byte_idx(text, '@');
    guard at > 0 && inc_i64(at) < text.len else { return false; }
    let ref_part = text[inc_i64(at)..];
    let repo = text[..at];
    guard slice_find(ref_part, ":") < 0 else { return false; }
    guard repo.len > 0 && ref_part.len > 0 else { return false; }
    guard repo[0] != '-' && ref_part[0] != '-' && ref_part[0] != '.' else { return false; }
    if slice_find(repo, "://") >= 0 || slice_find(repo, "@") >= 0 {
        url_out.append(repo);
    } else {
        var slashes: i32 = 0;
        for b in repo {
            if b == '/' { slashes = inc_i32(slashes); }
        }
        if slashes == 1 {
            url_out.append("https://github.com/");
            url_out.append(repo);
        } else if slashes >= 2 {
            url_out.append("https://");
            url_out.append(repo);
        } else {
            return false;
        }
    }
    guard url_out.len > 0 && url_out[0] != '-' else { return false; }
    ref_out.append(ref_part);
    return true;
}

fn is_safe_cache_key(key: const u8[:]) -> bool {
    guard key.len > 0 && key[0] != '/' else { return false; }
    var slashes: i32 = 0;
    for b in key {
        if b == '/' {
            slashes = inc_i32(slashes);
        } else if !(is_ascii_alnum(b) || b == '.' || b == '_' || b == '-') {
            return false;
        }
    }
    guard slashes == 2 else { return false; }
    var wrapped: u8[>..] = [];
    wrapped.push('/');
    wrapped.append(key);
    wrapped.push('/');
    return slice_find(wrapped[..], "/./") < 0 && slice_find(wrapped[..], "/../") < 0;
}

// The repository's part of a git source's directory in goose's cache
// (packages.h GitCacheKey): host/owner/repo for the usual URL, else the
// repository's name and a hash of the URL.
fn append_git_repo_key(url: const u8[:], out: u8[>..]&) {
    var k = url;
    let scheme = slice_find(k, "://");
    if scheme >= 0 && add_i64(scheme, 3) <= k.len {
        k = k[add_i64(scheme, 3)..];
    }
    for step in k.len {
        guard k.len > 0 && k[dec_i64(k.len)] == '/' else { break; }
        k = k[..dec_i64(k.len)];
    }
    if k.len > 4 && slice_ends_with(k, ".git") {
        k = k[..sub_i64(k.len, 4)];
    }
    if is_safe_cache_key(k) {
        out.append(k);
    } else {
        let ls = last_byte_idx(k, '/');
        let raw_repo = if ls >= 0 && inc_i64(ls) <= k.len { k[inc_i64(ls)..] } else { k };
        if raw_repo.len == 0 {
            out.append("repo");
        } else {
            for b in raw_repo {
                out.push(if is_ascii_alnum(b) || b == '.' || b == '_' || b == '-' { b } else { '_' });
            }
        }
        out.push('-');
        append_hex8_fnv1a(url, out);
    }
}

// A git source's directory in the cache goose v2026.6 writes: a commit by
// its first twelve digits, any other ref with its separators made `_`.
fn compute_git_cache_key(url: const u8[:], ref_str: const u8[:], out: u8[>..]&) {
    out.clear();
    append_git_repo_key(url, out);
    out.push('/');
    let eff_ref = if is_commit_hash(ref_str) && ref_str.len > 12 { ref_str[..12] } else { ref_str };
    for b in eff_ref {
        out.push(if b == '/' || b == '\\' { '_' } else { b });
    }
}

// The same in the cache of goose after v2026.6 (goose 55c1b442): a ref that
// is no commit keeps its lower-case letters, digits and `-`, and a `.`
// unless it is the last byte or the rest is `.tmp` or `.lock`; any other
// byte is `~` and its two hex digits (`V1` is `~561`, `release/v1`
// `release~2fv1`).
fn compute_git_cache_key_escaped(url: const u8[:], ref_str: const u8[:], out: u8[>..]&) {
    out.clear();
    append_git_repo_key(url, out);
    out.push('/');
    if is_commit_hash(ref_str) {
        out.append(if ref_str.len > 12 { ref_str[..12] } else { ref_str });
        return;
    }
    let hex: const u8[:] = "0123456789abcdef";
    for i in ref_str.len {
        let c = ref_str[i];
        let tail = ref_str[i..];
        let dot = c == '.' && inc_i64(i) < ref_str.len && tail != ".tmp" && tail != ".lock";
        if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '-' || dot {
            out.push(c);
        } else {
            out.push('~');
            out.push(hex[c >> 4]);
            out.push(hex[c & 15]);
        }
    }
}

fn try_cache_dir_pkg(
    dir:      const u8[:],
    key:      const u8[:],
    imp_text: const u8[:],
    pkg_out:  u8[>..]&,
    file_out: u8[>..]&,
) -> bool {
    var pkg_dir: u8[>..] = [];
    join_path_2(dir, key, pkg_dir);
    return try_pkg_candidates_with_root(pkg_dir[..], imp_text, pkg_out, file_out);
}

// A git source's checkout under one cache base: in the directory goose
// after v2026.6 writes, else in the one goose v2026.6 wrote.
fn try_cache_base_pkg(
    base:      const u8[:],
    sub_pkg:   bool,
    cache_key: const u8[:],
    old_key:   const u8[:],
    imp_text:  const u8[:],
    pkg_out:   u8[>..]&,
    file_out:  u8[>..]&,
) -> bool {
    guard base.len > 0 else { return false; }
    var dir1: u8[>..] = [];
    if sub_pkg {
        join_path_2(base, "pkg", dir1);
    } else {
        norm_dir_clean(base, dir1);
    }
    if try_cache_dir_pkg(dir1[..], cache_key, imp_text, pkg_out, file_out) { return true; }
    return old_key != cache_key && try_cache_dir_pkg(dir1[..], old_key, imp_text, pkg_out, file_out);
}

fn locate_git_cached_pkg(
    cache_dir: const u8[:],
    cache_key: const u8[:],
    old_key:   const u8[:],
    imp_text:  const u8[:],
    pkg_out:   u8[>..]&,
    file_out:  u8[>..]&,
) -> bool {
    if cache_dir.len > 0 {
        if try_cache_base_pkg(cache_dir, false, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
        if try_cache_base_pkg(cache_dir, true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    var env_val: u8[>..] = [];
    if env("GOOSE_CACHE", env_val) && env_val.len > 0 {
        if try_cache_base_pkg(env_val[..], false, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
        if try_cache_base_pkg(env_val[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    env_val.clear();
    if env("GOOSE_HOME", env_val) && env_val.len > 0 {
        if try_cache_base_pkg(env_val[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    env_val.clear();
    if env("USERPROFILE", env_val) && env_val.len > 0 {
        var gh: u8[>..] = [];
        join_path_2(env_val[..], ".goose", gh);
        if try_cache_base_pkg(gh[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    env_val.clear();
    if env("HOME", env_val) && env_val.len > 0 {
        var gh: u8[>..] = [];
        join_path_2(env_val[..], ".goose", gh);
        if try_cache_base_pkg(gh[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    return false;
}

fn lookup_pkg_map(pkg_map: const u8[:], key: const u8[:], out: u8[>..]&) -> bool {
    guard pkg_map.len > 0 && key.len > 0 else { return false; }
    var rest = pkg_map;
    for step in inc_i64(pkg_map.len) {
        guard rest.len > 0 else { break; }
        let line, tail, has_nl = split_at_str(rest, "\n");
        let eq = slice_find(line, "=");
        if eq > 0 && inc_i64(eq) < line.len {
            let k = trim_ascii_ws(line[..eq]);
            if k == key {
                norm_dir_clean(trim_ascii_ws(line[inc_i64(eq)..]), out);
                return true;
            }
        }
        if !has_nl { break; }
        rest = tail;
    }
    return false;
}

fn register_declared_pkg(pkgs: DeclaredPkg[>..]&, name: const u8[:], root: const u8[:]) {
    guard name.len > 0 && root.len > 0 else { return; }
    for i in pkgs.len {
        if pkgs[i].name[..] == name {
            copy_bounded_str(pkgs[i].root, root);
            return;
        }
    }
    var item = DeclaredPkg { .. };
    copy_bounded_str(item.name, name);
    copy_bounded_str(item.root, root);
    pkgs.push(item);
}

fn populate_pkg_map_entries(pkg_map: const u8[:], pkgs: DeclaredPkg[>..]&) {
    guard pkg_map.len > 0 else { return; }
    var rest = pkg_map;
    for step in inc_i64(pkg_map.len) {
        guard rest.len > 0 else { break; }
        let line, tail, has_nl = split_at_str(rest, "\n");
        let eq = slice_find(line, "=");
        if eq > 0 && inc_i64(eq) < line.len {
            let k = trim_ascii_ws(line[..eq]);
            var vnorm: u8[>..] = [];
            norm_dir_clean(trim_ascii_ws(line[inc_i64(eq)..]), vnorm);
            if k.len > 0 && vnorm.len > 0 && slice_find(k, "/") < 0 && slice_find(k, "@") < 0 {
                register_declared_pkg(pkgs, k, vnorm[..]);
            }
        }
        if !has_nl { break; }
        rest = tail;
    }
}

fn find_declared_pkg_root(pkgs: const DeclaredPkg[>..]&, name: const u8[:], out: u8[>..]&) -> bool {
    for i in pkgs.len {
        if pkgs[i].name[..] == name {
            out.clear();
            out.append(pkgs[i].root[..]);
            return true;
        }
    }
    return false;
}

fn resolve_sourced_import(
    env:       const ImportEnv&,
    cur_dir:   const u8[:],
    imp_text:  const u8[:],
    from_text: const u8[:],
    pkg_out:   u8[>..]&,
    file_out:  u8[>..]&,
) -> bool {
    var mapped: u8[>..] = [];
    if lookup_pkg_map(env.pkg_map, imp_text, mapped) || lookup_pkg_map(env.pkg_map, from_text, mapped) {
        return try_pkg_candidates_with_root(mapped[..], imp_text, pkg_out, file_out);
    }
    if is_path_source(from_text) {
        var base: u8[>..] = [];
        if from_text == "." {
            norm_dir_clean(cur_dir, base);
        } else if from_text == ".." {
            norm_dir_clean(parent_of_dir(cur_dir), base);
        } else {
            join_path_2(cur_dir, from_text, base);
        }
        return try_pkg_candidates_with_root(base[..], imp_text, pkg_out, file_out);
    }
    var url:     u8[>..] = [];
    var ref_str: u8[>..] = [];
    if parse_git_source(from_text, url, ref_str) {
        var cache_key: u8[>..] = [];
        var old_key:   u8[>..] = [];
        compute_git_cache_key_escaped(url[..], ref_str[..], cache_key);
        compute_git_cache_key(url[..], ref_str[..], old_key);
        return locate_git_cached_pkg(env.cache_dir, cache_key[..], old_key[..], imp_text, pkg_out, file_out);
    }
    // Neither a path nor a git source: goose rejects it.
    return false;
}

// `import a.b;` in a package that declares `a`, which is not the
// importing file's own: the declared package's `b.goose` (`a.goose` for
// `import a;`), as goose resolves it.
fn try_declared_pkg_module(
    ienv:     const ImportEnv&,
    eff_pkg:  const u8[:],
    imp_text: const u8[:],
    pkg_out:  u8[>..]&,
    file_out: u8[>..]&,
) -> bool {
    let first_seg, rest_dot, has_dot = split_at_str(imp_text, ".");
    var dep_root: u8[>..] = [];
    guard find_declared_pkg_root(ienv.pkgs, first_seg, dep_root) && dep_root[..] != eff_pkg else { return false; }
    guard has_dot else { return try_pkg_candidates_with_root(dep_root[..], first_seg, pkg_out, file_out); }
    var sub_slash: u8[>..] = [];
    var sub_last:  u8[>..] = [];
    dotted_to_slash(rest_dot, sub_slash, sub_last);
    guard try_dotted_in_base(dep_root[..], sub_slash[..], file_out) else { return false; }
    norm_dir_clean(dep_root[..], pkg_out);
    return true;
}

// An import without a source, as goose resolves it (ParseProgram): one with
// a leading dot in the importing file's directory; any other in the package
// its first name declares, else under the importing file's package root,
// else in the standard library (GOOSE_STDLIB). Goose looks nowhere else:
// not in the importing file's directory or its parents.
fn resolve_unsourced_import(
    ienv:          const ImportEnv&,
    cur_dir:       const u8[:],
    file_pkg_root: const u8[:],
    imp_text:      const u8[:],
    pkg_out:       u8[>..]&,
    file_out:      u8[>..]&,
) -> bool {
    let eff_pkg = if file_pkg_root.len > 0 { file_pkg_root } else { ienv.root_dir };
    var slash_rel: u8[>..] = [];
    var last_seg:  u8[>..] = [];
    if slice_starts_with(imp_text, ".") {
        dotted_to_slash(imp_text[1..], slash_rel, last_seg);
        guard try_dotted_in_base(cur_dir, slash_rel[..], file_out) else { return false; }
        norm_dir_clean(eff_pkg, pkg_out);
        return true;
    }
    if try_declared_pkg_module(ienv, eff_pkg, imp_text, pkg_out, file_out) { return true; }
    dotted_to_slash(imp_text, slash_rel, last_seg);
    if try_dotted_in_base(eff_pkg, slash_rel[..], file_out) {
        norm_dir_clean(eff_pkg, pkg_out);
        return true;
    }
    var stdlib_dir: u8[>..] = [];
    guard env("GOOSE_STDLIB", stdlib_dir) && stdlib_dir.len > 0 else { return false; }
    guard try_dotted_in_base(stdlib_dir[..], slash_rel[..], file_out) else { return false; }
    norm_dir_clean(stdlib_dir[..], pkg_out);
    return true;
}

fn push_umbrella_allow(allow: u8[..64][>..]&, name: const u8[:]) {
    guard name.len > 0 && name != "." && name != ".." else { return; }
    for i in allow.len {
        if allow[i][..] == name { return; }
    }
    var b: u8[..64] = [];
    copy_bounded_str(b, name);
    allow.push(b);
}

fn umbrella_allows_import(allow: const u8[..64][>..]&, imp_text: const u8[:]) -> bool {
    guard allow.len > 0 else { return true; }
    let first_seg, _, _ = split_at_str(imp_text, ".");
    for i in allow.len {
        if allow[i][..] == first_seg || allow[i][..] == imp_text {
            return true;
        }
    }
    return false;
}

fn should_follow_import(
    db:         const CompilerDb&,
    cfg:        const Config&,
    parent_fid: i32,
    imp_text:   const u8[:],
) -> bool {
    if is_stdlib_import(imp_text) { return false; }
    return cfg.follow_imports;
}

// Whether hiss read every module the program imports, std's aside: each
// import of each file it read was followed and loaded, or names a std
// module (goose_spec.md §11.1, §12). Only then is a call to a function
// hiss cannot resolve one into std: else it may call a function of a
// module hiss did not read.
fn program_reads_all_imports(db: const CompilerDb&) -> bool {
    for fi in db.files.len {
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var child = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard child >= 0 && child < db.nodes.len else { break; }
            if db.nodes[child].kind == AstKind.Import && !import_was_read(db, fi as i32, child) {
                return false;
            }
            child = db.nodes[child].next;
        }
    }
    return true;
}

// The namespace a function declaration names, or its file's (goose_spec.md
// §11.1): `fn ns::f`, `fn ::f` (the global one), or the file's
// `namespace ns;`.
fn fn_decl_ns(db: const CompilerDb&, fn_node: i32) -> const u8[:] {
    let decl_ns = trim_ascii_ws(text_of(db, db.nodes[fn_node].decl_ns_span));
    if decl_ns.len > 0 { return decl_ns; }
    if (db.nodes[fn_node].extra_flags & IDENT_FLAG_GLOBAL_QUAL) != 0 { return ""; }
    let fid = db.nodes[fn_node].span.file_id;
    guard fid >= 0 && fid < db.files.len else { return ""; }
    return trim_ascii_ws(text_of(db, db.files[fid].ns_span));
}

// Whether a call of the program may call std's `bare` of namespace `ns`:
// a global one unqualified, as a method or after `::`; a namespaced one as
// `ns::bare`, a namespace alias resolved.
fn program_calls_std(db: const CompilerDb&, ns: const u8[:], bare: const u8[:]) -> bool {
    for i in db.nodes.len {
        let k = db.nodes[i].kind;
        guard k == AstKind.CallExpr || k == AstKind.UfcsCallExpr else { continue; }
        let raw = trim_ascii_ws(text_of(db, db.nodes[i].span));
        guard strip_ns_prefix(raw) == bare else { continue; }
        if k == AstKind.UfcsCallExpr {
            if ns.len == 0 { return true; }
            continue;
        }
        var resolved: u8[>..] = [];
        let name = if resolve_ns_alias_dyn(db, db.nodes[i].span.file_id, raw, resolved) { resolved[..] } else { raw };
        let at = slice_find(name, "::");
        if (if at >= 0 { trim_ascii_ws(name[..at]) } else { "" }) == ns { return true; }
    }
    return false;
}

// Whether the program declares a function `bare`: for a global function of
// std in any namespace, for a namespaced one in that namespace.
fn program_declares_name(db: const CompilerDb&, ns: const u8[:], bare: const u8[:]) -> bool {
    for i in db.nodes.len {
        guard db.nodes[i].kind == AstKind.FnDecl && trim_ascii_ws(text_of(db, db.nodes[i].span)) == bare else { continue; }
        let fid = db.nodes[i].span.file_id;
        guard fid < 0 || fid >= db.files.len || !db.files[fid].is_std_decls else { continue; }
        if ns.len == 0 || fn_decl_ns(db, i as i32) == ns { return true; }
    }
    return false;
}

// Adds the declarations of std (std_decl) that the program calls and does
// not declare, each in a file of its std module's name, at its line there,
// in its namespace: a call of one is then a call of a declared function,
// checked where it is made (sema/aborts.goose check_std_decl_call). For a
// program that hiss read every module of (program_reads_all_imports): no
// module it did not read declares the name.
fn add_std_decls(db: CompilerDb&) {
    for mi in 4 {
        let module = if mi == 0 { "os" } else if mi == 1 { "math" } else if mi == 2 { "std" } else { "base64" };
        var text: u8[>..] = [];
        var line: i32     = 1;
        for i in STD_DECL_COUNT {
            let m, at, ns, bare, decl = std_decl(i);
            guard m == module && program_calls_std(db, ns, bare) && !program_declares_name(db, ns, bare) else { continue; }
            if text.len == 0 && ns.len > 0 {
                text.append("namespace ");
                text.append(ns);
                text.append(";\n");
                line = 2;
            }
            for step in at {
                if line >= at { break; }
                text.push('\n');
                line = inc_i32(line);
            }
            text.append(decl);
            text.push('\n');
            line = inc_i32(line);
        }
        guard text.len > 0 else { continue; }
        var path: u8[>..] = [];
        path.append("stdlib/");
        path.append(module);
        path.append(".goose");
        let fid = add_source_text(db, path[..], text[..], false);
        db.files[fid].is_std_decls = true;
    }
}

// An import hiss loaded (handle_import_child_env), or one of a std module
// that no module of the importing package shadows: an import resolves in
// the importing file's package first (goose_spec.md §11.1), and hiss
// follows no import of a std module's name. Without the package's root,
// a file of that name in any directory above the importing file shadows it.
fn import_was_read(db: const CompilerDb&, fid: i32, imp: i32) -> bool {
    if db.nodes[imp].ref_sym >= 0 { return true; }
    let name = trim_ascii_ws(text_of(db, db.nodes[imp].span));
    guard is_stdlib_import(name) && db.nodes[imp].aux_span.len == 0 else { return false; }
    var cand: u8[>..] = [];
    let pkg = text_of(db, db.files[fid].pkg_root_span);
    if pkg.len > 0 { return !try_dotted_in_base(pkg, name, cand); }
    var dir: u8[>..] = [];
    dir.append(dir_of_path(text_of(db, db.files[fid].disk_span)));
    for step in 32 {
        if try_dotted_in_base(dir[..], name, cand) { return false; }
        if dir[..] == "." || dir.len == 0 { break; }
        let parent = parent_of_dir(dir[..]);
        if parent == ".." || parent == dir[..] { break; }
        var next: u8[>..] = [];
        next.append(parent);
        dir.clear();
        dir.append(next[..]);
    }
    return true;
}

fn collect_sourced_pkgs_in_file(db: const CompilerDb&, env: ImportEnv&, file_id: i32) {
    guard file_id >= 0 && file_id < db.files.len else { return; }
    let mod_id = db.files[file_id].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var cur_dir_buf: u8[>..] = [];
    cur_dir_buf.append(dir_of_path(text_of(db, db.files[file_id].disk_span)));
    var child = db.nodes[mod_id].first;
    var pkg_dir:  u8[>..] = [];
    var file_buf: u8[>..] = [];
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.Import && db.nodes[child].aux_span.len > 0 {
            let imp_text = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let from_text = trim_ascii_ws(text_of(db, db.nodes[child].aux_span));
            if !is_stdlib_import(imp_text)
                && resolve_sourced_import(env, cur_dir_buf[..], imp_text, from_text, pkg_dir, file_buf) {
                register_declared_pkg(env.pkgs, imp_text, pkg_dir[..]);
            }
        }
        child = db.nodes[child].next;
    }
}

// "imported module not found: crypto (from SorinS/goose-crypto@v1.0.0)".
fn record_import_not_found(db: CompilerDb&, child: i32, imp: const u8[:], from: const u8[:]) {
    var msg: u8[>..] = [];
    msg.append("imported module not found: ");
    msg.append(imp);
    if from.len > 0 {
        msg.append(" (from ");
        msg.append(from);
        msg.append(")");
    }
    record_diag(db, db.nodes[child].span, msg[..]);
}

fn resolve_and_load_dep_env(
    db:      CompilerDb&,
    cfg:     const Config&,
    ienv:    ImportEnv&,
    file_id: i32,
    child:   i32,
) -> i32 {
    var imp_buf:  u8[..256] = [];
    var from_buf: u8[..512] = [];
    copy_bounded_str(imp_buf, trim_ascii_ws(text_of(db, db.nodes[child].span)));
    copy_bounded_str(from_buf, trim_ascii_ws(text_of(db, db.nodes[child].aux_span)));
    guard should_follow_import(db, cfg, file_id, imp_buf[..]) else { return -1; }
    let is_umb = db.files[file_id].is_umbrella;
    var cur_dir_buf: u8[>..] = [];
    cur_dir_buf.append(dir_of_path(text_of(db, db.files[file_id].disk_span)));
    var file_pkg_buf: u8[>..] = [];
    file_pkg_buf.append(text_of(db, db.files[file_id].pkg_root_span));
    var pkg_dir: u8[>..] = [];
    var cand:    u8[>..] = [];
    if from_buf.len > 0 {
        if !resolve_sourced_import(ienv, cur_dir_buf[..], imp_buf[..], from_buf[..], pkg_dir, cand) {
            if !is_umb {
                record_import_not_found(db, child, imp_buf[..], from_buf[..]);
            }
            return -1;
        }
        register_declared_pkg(ienv.pkgs, imp_buf[..], pkg_dir[..]);
        if is_umb && !umbrella_allows_import(ienv.umbrella_allow, imp_buf[..]) {
            return -1;
        }
        return load_and_parse_file_pkg(db, ienv.root_dir, cand[..], pkg_dir[..], false, false);
    }
    if is_umb && !umbrella_allows_import(ienv.umbrella_allow, imp_buf[..]) {
        return -1;
    }
    if !resolve_unsourced_import(ienv, cur_dir_buf[..], file_pkg_buf[..], imp_buf[..], pkg_dir, cand) {
        if !is_umb {
            record_import_not_found(db, child, imp_buf[..], "");
        }
        return -1;
    }
    return load_and_parse_file_pkg(db, ienv.root_dir, cand[..], pkg_dir[..], false, false);
}

recursive fn handle_import_child_env(
    db:      CompilerDb&,
    cfg:     const Config&,
    env:     ImportEnv&,
    file_id: i32,
    mod_id:  i32,
    child:   i32,
) {
    let dep_id = resolve_and_load_dep_env(db, cfg, env, file_id, child);
    guard dep_id >= 0 && dep_id < db.files.len else { return; }
    // The import read (program_reads_all_imports).
    db.nodes[child].ref_sym = dep_id;
    if db.files[dep_id].visit_state == VisitState.Active {
        let haz = new_node(db, AstKind.UnresolvedHazard, db.nodes[child].span);
        db.nodes[haz].aux_span = put_text(db, "circular import cycle detected");
        append_child(db, mod_id, haz);
    } else if db.files[dep_id].visit_state == VisitState.Unvisited {
        visit_file_imports_env(db, cfg, env, dep_id);
    }
}

recursive fn visit_file_imports_env(
    db:      CompilerDb&,
    cfg:     const Config&,
    env:     ImportEnv&,
    file_id: i32,
) {
    guard file_id >= 0 && file_id < db.files.len else { return; }
    guard db.files[file_id].visit_state == VisitState.Unvisited else { return; }
    db.files[file_id].visit_state = VisitState.Active;

    let mod_id = db.files[file_id].root_node;
    var child = if mod_id >= 0 && mod_id < db.nodes.len { db.nodes[mod_id].first } else { -1 };
    let max_nodes = db.nodes.len;
    for step in max_nodes {
        guard child >= 0 && child < db.nodes.len else { break; }
        let next_child = db.nodes[child].next;
        if db.nodes[child].kind == AstKind.Import {
            handle_import_child_env(db, cfg, env, file_id, mod_id, child);
        }
        child = next_child;
    }
    db.files[file_id].visit_state = VisitState.Done;
}

// --- The package's files a program loads to compile a file ---------------
//
// A name resolves over every file a program loads: an import loads a file
// and gives the importing file no names that other files lack (goose_spec.md
// §11.1, docs/design/namespaces.md). So a file that names a type which no
// file it imports declares compiles only in a program that loads that
// declaration some other way: gslib's compress/lzma.goose names xz.goose's
// Sha256 and XzStage and imports compress alone, and every program that
// imports lzma imports xz too. Following imports, hiss reads such a
// declaration where exactly one file of the packages it reads declares it,
// as goose would resolve the name (the file's namespace, then the global
// one; a qualified name in its namespace), and that file is no program (no
// `main`): every program that compiles the file loads it. A name of a type
// of the standard library, which a program may take instead, or one that
// several files declare, is left unresolved.

// A type name that a declaration of a file read names and no file read
// declares: looked for as `ns::name`, and as a global `name` too where the
// file names it unqualified.
struct TypeNeed {
    file_id:   i32       = -1,
    ns:        u8[..128] = [],
    name:      u8[..128] = [],
    global_ok: bool      = false,
}

// A type a file declares, in its namespace ("" the global one).
struct DeclaredType {
    ns:   u8[..128] = [],
    name: u8[..128] = [],
}

// A file of a package hiss has not read, the types it declares
// (DeclaredType, `count` from `first`), and whether it is a program.
struct PkgMember {
    path:    u8[..512] = [],
    pkg:     u8[..512] = [],
    first:   i32       = 0,
    count:   i32       = 0,
    program: bool      = false,
}

// The types goose's standard library declares (stdlib/ of goose v2026.6 and
// after), which hiss does not read, by namespace ("::" the global one): a
// program may take one of these for a name, so hiss never looks for it among
// the package's files.
let STD_TYPES = [
    "::ByteSet", "::dictionary", "::dictionary_slot", "::rng", "::quat", "::slice_pool", "::slot_pool",
    "::vec2", "::vec3", "::vec4", "::int2", "::int3", "::int4", "::float2", "::float3", "::float4",
    "::double2", "::double3", "::double4", "::floatq", "::doubleq", "::float2x2", "::float3x3",
    "::float4x4", "::double2x2", "::double3x3", "::double4x4", "binary::Reader", "json::Node",
    "json::Number", "json::Open", "json::Reader", "json::Value", "json::Writer", "regex::Captures",
    "regex::Dfa", "regex::Frame", "regex::Inst", "regex::Look", "regex::Node", "regex::Place",
    "regex::Prefilter", "regex::Regex", "regex::Skip", "slice_pool_detail::node", "slice_pool_detail::tree",
];

fn is_std_type(ns: const u8[:], name: const u8[:]) -> bool {
    for t in STD_TYPES {
        let tns, tname, _ = split_at_str(t, "::");
        if tns == ns && tname == name { return true; }
    }
    return false;
}

// The namespace a type declaration declares into: a written one (`struct
// ns::T`), the global one for `struct ::T`, else its file's.
fn type_decl_ns(db: const CompilerDb&, file_id: i32, node_id: i32) -> const u8[:] {
    if (db.nodes[node_id].flags & IDENT_FLAG_GLOBAL_QUAL) != 0 { return ""; }
    let explicit_ns = trim_ascii_ws(text_of(db, db.nodes[node_id].decl_ns_span));
    if explicit_ns.len > 0 { return explicit_ns; }
    return trim_ascii_ws(text_of(db, db.files[file_id].ns_span));
}

fn is_type_decl_kind(k: AstKind) -> bool {
    return k == AstKind.StructDecl || k == AstKind.EnumDecl || k == AstKind.TypeAlias;
}

// The types each file of `db` declares, from `from_file` on.
fn collect_declared_types(db: const CompilerDb&, from_file: i32, out: DeclaredType[>..]&) {
    for fi in db.files.len {
        guard fi >= from_file else { continue; }
        let mod_id = db.files[fi].root_node;
        guard mod_id >= 0 && mod_id < db.nodes.len else { continue; }
        var cur = db.nodes[mod_id].first;
        for step in db.nodes.len {
            guard cur >= 0 && cur < db.nodes.len else { break; }
            if is_type_decl_kind(db.nodes[cur].kind) {
                var d = DeclaredType { .. };
                let fits = copy_bounded_str_checked(d.ns, type_decl_ns(db, fi as i32, cur))
                    && copy_bounded_str_checked(d.name, trim_ascii_ws(text_of(db, db.nodes[cur].span)));
                if fits { out.push(d); }
            }
            cur = db.nodes[cur].next;
        }
    }
}

fn declares_type(decls: const DeclaredType[:], ns: const u8[:], name: const u8[:]) -> bool {
    for d in decls {
        if d.name[..] == name && d.ns[..] == ns { return true; }
    }
    return false;
}

// Whether a name is one of a declaration's generic parameters.
fn is_generic_param_of(db: const CompilerDb&, decl: i32, name: const u8[:]) -> bool {
    let gs = db.nodes[decl].gen_start;
    for i in db.nodes[decl].gen_count {
        let g = add_i32(gs, i);
        guard g >= 0 && g < db.nodes.len else { break; }
        if trim_ascii_ws(text_of(db, db.nodes[g].span)) == name { return true; }
    }
    return false;
}

fn is_name_start(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_';
}

fn is_name_byte(b: u8) -> bool {
    return is_name_start(b) || (b >= '0' && b <= '9');
}

// The index after the bracket that closes the one at `at`.
fn skip_bracketed(t: const u8[:], at: i64, open: u8, close: u8) -> i64 {
    var depth: i32 = 0;
    var i = at;
    for step in t.len {
        guard i < t.len else { break; }
        if t[i] == open { depth = inc_i32(depth); }
        else if t[i] == close {
            depth = dec_i32(depth);
            if depth == 0 { return inc_i64(i); }
        }
        i = inc_i64(i);
    }
    return t.len;
}

fn skip_name(t: const u8[:], at: i64) -> i64 {
    var i = at;
    for step in t.len {
        guard i < t.len && is_name_byte(t[i]) else { break; }
        i = inc_i64(i);
    }
    return i;
}

// A name at `at`, qualified or not (`T`, `ns::T`, `::T`): where its last
// segment starts, and where it ends.
fn scan_qualified_name(t: const u8[:], at: i64) -> i64, i64 {
    var i = at;
    var last = at;
    for step in t.len {
        if inc_i64(i) < t.len && t[i] == ':' && t[inc_i64(i)] == ':' {
            i = add_i64(i, 2);
            last = i;
        }
        let e = skip_name(t, i);
        guard e > i else { break; }
        i = e;
        guard inc_i64(i) < t.len && t[i] == ':' && t[inc_i64(i)] == ':' else { break; }
    }
    return last, i;
}

// A word of a type that names no type: a keyword, a builtin type, a generic
// parameter of the declaration or of the function.
fn is_no_type_name(db: const CompilerDb&, decl: i32, fn_decl: i32, word: const u8[:]) -> bool {
    if word == "const" || word == "fn" || word == "distinct" || word == "void" { return true; }
    if ty_kind_from_prim_name_v2(word) != TyKind.Unknown { return true; }
    return is_generic_param_of(db, decl, word) || (fn_decl >= 0 && is_generic_param_of(db, fn_decl, word));
}

// What a name a type names looks for (TypeNeed): a qualified one its
// namespace, an alias resolved; `::T` the global one; any other the file's
// namespace, then the global one. False if it does not fit.
fn type_name_need(db: const CompilerDb&, file_id: i32, word: const u8[:], name: const u8[:], need: TypeNeed&) -> bool {
    need.file_id = file_id;
    guard copy_bounded_str_checked(need.name, name) else { return false; }
    if slice_starts_with(word, "::") {
        need.global_ok = true;
        return true;
    }
    if word.len > name.len {
        var resolved: u8[>..] = [];
        let qual = if resolve_ns_alias_dyn(db, file_id, word, resolved) { resolved[..] } else { word };
        let sep = slice_find(qual, "::");
        return copy_bounded_str_checked(need.ns, if sep > 0 { qual[..sep] } else { "" });
    }
    need.global_ok = true;
    return copy_bounded_str_checked(need.ns, trim_ascii_ws(text_of(db, db.files[file_id].ns_span)));
}

// Each type name a type names (`Sha256`, `ns::T`, the `Bar` of `Foo<Bar>`):
// not a size or count (`u8[..N]`), a pool or array a reference or a bound
// type names (`T&<u32 in pool>`, `u32 upto xs`), a variant (`Shape.Circle`'s
// Circle), a builtin type or a generic parameter (is_no_type_name).
fn need_types_of(db: const CompilerDb&, file_id: i32, decl: i32, fn_decl: i32, t: const u8[:], out: TypeNeed[>..]&) {
    var i:    i64 = 0;
    var prev: u8  = ' ';
    for step in inc_i64(t.len) {
        guard i < t.len else { break; }
        let b = t[i];
        let global = b == ':' && inc_i64(i) < t.len && t[inc_i64(i)] == ':';
        if b == '[' || (b == '<' && prev == '&') {
            i = skip_bracketed(t, i, b, if b == '[' { ']' } else { '>' });
            prev = ']';
            continue;
        }
        if !is_name_start(b) && !global {
            if b != ' ' && b != '\t' && b != '\n' && b != '\r' { prev = b; }
            i = inc_i64(i);
            continue;
        }
        let last, end = scan_qualified_name(t, i);
        let word = t[i..end];
        let name = t[last..end];
        prev = 'a';
        i = if end < t.len && t[end] == '.' { skip_name(t, inc_i64(end)) } else { end };
        if word == "in" || word == "upto" { return; }
        guard name.len > 0 && !is_no_type_name(db, decl, fn_decl, word) else { continue; }
        var need = TypeNeed { .. };
        if type_name_need(db, file_id, word, name, need) { out.push(need); }
    }
}

// The types the members under `parent` name: a struct's fields, an enum
// variant's payload, a function's parameters; for an enum, each variant's.
fn member_type_needs(db: const CompilerDb&, file_id: i32, decl: i32, parent: i32, out: TypeNeed[>..]&) {
    let variants = parent == decl && db.nodes[decl].kind == AstKind.EnumDecl;
    var f = db.nodes[parent].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        let fk = db.nodes[f].kind;
        if variants {
            payload_type_needs(db, file_id, decl, f, out);
        } else if fk == AstKind.FieldDecl || fk == AstKind.ParamDecl {
            need_types_of(db, file_id, decl, -1, text_of(db, db.nodes[f].aux_span), out);
        }
        f = db.nodes[f].next;
    }
}

fn payload_type_needs(db: const CompilerDb&, file_id: i32, decl: i32, variant: i32, out: TypeNeed[>..]&) {
    var f = db.nodes[variant].first;
    for step in db.nodes.len {
        guard f >= 0 && f < db.nodes.len else { break; }
        if db.nodes[f].kind == AstKind.FieldDecl { need_types_of(db, file_id, decl, -1, text_of(db, db.nodes[f].aux_span), out); }
        f = db.nodes[f].next;
    }
}

// The type names the declarations of a file name: its structs' fields, its
// enums' payloads, its type aliases, its functions' parameters and results.
fn file_type_needs(db: const CompilerDb&, file_id: i32, out: TypeNeed[>..]&) {
    let mod_id = db.files[file_id].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var cur = db.nodes[mod_id].first;
    for step in db.nodes.len {
        guard cur >= 0 && cur < db.nodes.len else { break; }
        let k = db.nodes[cur].kind;
        if k == AstKind.TypeAlias || k == AstKind.FnDecl {
            need_types_of(db, file_id, cur, cur, text_of(db, db.nodes[cur].aux_span), out);
        }
        if k == AstKind.StructDecl || k == AstKind.EnumDecl || k == AstKind.FnDecl {
            member_type_needs(db, file_id, cur, cur, out);
        }
        cur = db.nodes[cur].next;
    }
}

// The type names the files read name and declare nowhere, but those std may
// give (is_std_type).
fn collect_type_needs(db: const CompilerDb&, decls: const DeclaredType[:], out: TypeNeed[>..]&) {
    var all: TypeNeed[>..] = [];
    for fi in db.files.len {
        // An aggregator read in part (is_umbrella) asks for nothing.
        guard !db.files[fi].is_std_decls && !db.files[fi].is_umbrella && db.files[fi].pkg_root_span.len > 0 else { continue; }
        file_type_needs(db, fi as i32, all);
    }
    for n in all {
        guard !declares_type(decls, n.ns[..], n.name[..]) && !(n.global_ok && declares_type(decls, "", n.name[..])) else { continue; }
        guard !is_std_type(n.ns[..], n.name[..]) && !(n.global_ok && is_std_type("", n.name[..])) else { continue; }
        var dup = false;
        for o in out {
            if o.ns[..] == n.ns[..] && o.name[..] == n.name[..] && o.global_ok == n.global_ok { dup = true; }
        }
        if !dup { out.push(n); }
    }
}

// A sidecar's text without its `//` comments (outside strings): the
// Goose lexer reads it (docs/packages.md).
fn strip_line_comments(text: const u8[:], out: u8[>..]&) {
    var in_str = false;
    var i: i64 = 0;
    for step in inc_i64(text.len) {
        guard i < text.len else { break; }
        let b = text[i];
        if !in_str && b == '/' && inc_i64(i) < text.len && text[inc_i64(i)] == '/' {
            for k in text.len {
                guard i < text.len && text[i] != '\n' else { break; }
                i = inc_i64(i);
            }
            continue;
        }
        if b == '"' { in_str = !in_str; }
        out.push(b);
        i = inc_i64(i);
    }
}

// The list a sidecar's key is set to: what is between the `[` after `key =`
// and its `]`, "" if the key is not there.
fn sidecar_list(text: const u8[:], key: const u8[:]) -> const u8[:] {
    var i: i64 = 0;
    for step in inc_i64(text.len) {
        guard i < text.len else { break; }
        guard is_name_start(text[i]) else { i = inc_i64(i); continue; }
        let e = skip_name(text, i);
        if text[i..e] == key {
            let rest = trim_ascii_ws(text[e..]);
            guard slice_starts_with(rest, "=") else { return ""; }
            let list = trim_ascii_ws(rest[1..]);
            guard slice_starts_with(list, "[") else { return ""; }
            let close = slice_find(list, "]");
            return if close > 0 { list[1..close] } else { "" };
        }
        i = e;
    }
    return "";
}

// A package's sidecar (`<name>.build` in its root): the directories it
// excludes, each as `<root>/<dir>/`.
fn read_sidecar_excludes(root: const u8[:], name: const u8[:], out: u8[..512][>..]&) {
    var path: u8[>..] = [];
    var file: u8[>..] = [];
    file.append(name);
    file.append(".build");
    join_path_2(root, file[..], path);
    var raw: u8[>..] = [];
    guard file_exists(path[..]) && read_file(path[..], raw) else { return; }
    var text: u8[>..] = [];
    strip_line_comments(raw[..], text);
    var rest = sidecar_list(text[..], "exclude");
    for step in inc_i64(rest.len) {
        let q0 = slice_find(rest, "\"");
        guard q0 >= 0 else { break; }
        let after = rest[inc_i64(q0)..];
        let q1 = slice_find(after, "\"");
        guard q1 >= 0 else { break; }
        var dir: u8[>..] = [];
        join_path_2(root, after[..q1], dir);
        var d: u8[..512] = [];
        if copy_bounded_str_checked(d, dir[..]) && d.len < d.cap {
            d.push('/');
            out.push(d);
        }
        rest = after[inc_i64(q1)..];
    }
}

fn dir_has_sidecar(dir: const u8[:]) -> bool {
    var names: u8[>..] = [];
    guard list_dir(dir, names) else { return false; }
    var rest: const u8[:] = names[..];
    for step in inc_i64(names.len) {
        guard rest.len > 0 else { break; }
        let line, tail, _ = split_at_str(rest, "\n");
        if slice_ends_with(line, ".build") {
            var p: u8[>..] = [];
            join_path_2(dir, line, p);
            if file_exists(p[..]) { return true; }
        }
        rest = tail;
    }
    return false;
}

// The .goose files of a package, as goose counts them (native.h
// PackageExternNames, docs/packages.md): every one under its root, but in
// the directories its sidecar excludes and those below the root that have
// a sidecar of their own.
fn collect_pkg_files(root: const u8[:], excludes: const u8[..512][:], out: u8[..512][>..]&) {
    var dirs: u8[..512][>..] = [];
    var r:    u8[..512]      = [];
    guard copy_bounded_str_checked(r, root) else { return; }
    dirs.push(r);
    var at: i64 = 0;
    for step in 100000 {
        guard at < dirs.len else { break; }
        let dir = dirs[at];
        at = inc_i64(at);
        var names: u8[>..] = [];
        guard list_dir(dir[..], names) else { continue; }
        var rest: const u8[:] = names[..];
        for k in inc_i64(names.len) {
            guard rest.len > 0 else { break; }
            let line, tail, _ = split_at_str(rest, "\n");
            rest = tail;
            guard line.len > 0 else { continue; }
            var p: u8[>..] = [];
            join_path_2(dir[..], line, p);
            if is_dir(p[..]) {
                var slashed: u8[>..] = [];
                slashed.append(p[..]);
                slashed.push('/');
                var excluded = false;
                for e in excludes {
                    if e[..] == slashed[..] { excluded = true; }
                }
                if !excluded && !dir_has_sidecar(p[..]) {
                    var d: u8[..512] = [];
                    if copy_bounded_str_checked(d, p[..]) { dirs.push(d); }
                }
            } else if slice_ends_with(line, ".goose") && file_exists(p[..]) {
                var f: u8[..512] = [];
                if copy_bounded_str_checked(f, p[..]) { out.push(f); }
            }
        }
    }
}

// The name a package root has among the packages declared (its sidecar's
// and entry's), else the root's own name.
fn pkg_name_of_root(env: const ImportEnv&, root: const u8[:]) -> const u8[:] {
    for i in env.pkgs.len {
        var r: u8[>..] = [];
        norm_dir_clean(env.pkgs[i].root[..], r);
        if r[..] == root { return env.pkgs[i].name[..]; }
    }
    let base = base_name_of_path(root);
    return if base.len > 0 { base } else { root };
}

// The files of each package of the files read that hiss has not read, and
// the types they declare (PkgMember).
fn scan_pkg_members(db: const CompilerDb&, env: const ImportEnv&, members: PkgMember[>..]&, decls: DeclaredType[>..]&) {
    var roots: u8[..512][>..] = [];
    for fi in db.files.len {
        guard !db.files[fi].is_std_decls else { continue; }
        let r = text_of(db, db.files[fi].pkg_root_span);
        guard r.len > 0 else { continue; }
        var seen = false;
        for o in roots {
            if o[..] == r { seen = true; }
        }
        if !seen {
            var rb: u8[..512] = [];
            if copy_bounded_str_checked(rb, r) { roots.push(rb); }
        }
    }
    for root in roots {
        var excludes: u8[..512][>..] = [];
        read_sidecar_excludes(root[..], pkg_name_of_root(env, root[..]), excludes);
        var files: u8[..512][>..] = [];
        collect_pkg_files(root[..], excludes[..], files);
        for f in files {
            var disp: u8[>..] = [];
            clean_display_path(f[..], env.root_dir, disp);
            guard find_existing_file(db, disp[..], f[..]) < 0 else { continue; }
            scan_member_file(f[..], root[..], members, decls);
        }
    }
}

// Parses a file hiss has not read on its own, for the types it declares and
// whether it is a program (a global `main`).
fn scan_member_file(path: const u8[:], root: const u8[:], members: PkgMember[>..]&, decls: DeclaredType[>..]&) {
    var src: u8[>..] = [];
    guard read_file(path, src) else { return; }
    var files:   SourceFile[>..]   = [];
    var text:    u8[>..]           = [];
    var tokens:  Token[>..]        = [];
    var nodes:   AstNode[>..]      = [];
    var symbols: Symbol[>..]       = [];
    var funcs:   FunctionMeta[>..] = [];
    var sym_index = dictionary<u64, i32> {};
    var work: i32[>..<] = [];
    var sdb = CompilerDb {
        files:     files,
        text:      text,
        tokens:    tokens,
        nodes:     nodes,
        symbols:   symbols,
        funcs:     funcs,
        sym_index: sym_index,
        work:      work,
    };
    let fid = add_source_text(sdb, path, src[..], false);
    var m = PkgMember { first: decls.len as i32, .. };
    guard copy_bounded_str_checked(m.path, path) && copy_bounded_str_checked(m.pkg, root) else { return; }
    collect_declared_types(sdb, fid, decls);
    m.count = sub_i32(decls.len as i32, m.first);
    let mod_id = sdb.files[fid].root_node;
    var cur = if mod_id >= 0 && mod_id < sdb.nodes.len { sdb.nodes[mod_id].first } else { -1 };
    for step in sdb.nodes.len {
        guard cur >= 0 && cur < sdb.nodes.len else { break; }
        if sdb.nodes[cur].kind == AstKind.FnDecl && trim_ascii_ws(text_of(sdb, sdb.nodes[cur].span)) == "main"
            && type_decl_ns(sdb, fid, cur).len == 0 {
            m.program = true;
        }
        cur = sdb.nodes[cur].next;
    }
    members.push(m);
}

// The one file among the members that declares what a need looks for, or
// -1 where none or several do.
fn sole_declaring_member(members: const PkgMember[:], decls: const DeclaredType[:], n: const TypeNeed) -> i64 {
    var found: i64 = -1;
    for mi in members.len {
        let m = members[mi];
        guard !m.program else { continue; }
        var hit = false;
        for k in m.count {
            let d = decls[add_i32(m.first, k)];
            if d.name[..] == n.name[..] && (d.ns[..] == n.ns[..] || (n.global_ok && d.ns.len == 0)) { hit = true; }
        }
        if hit {
            if found >= 0 { return -1; }
            found = mi;
        }
    }
    return found;
}

// Reads the files of the packages that declare a type a file read names and
// no file read declares (the section's comment), with what they import, until
// there are none.
fn load_needed_type_files(db: CompilerDb&, cfg: const Config&, env: ImportEnv&) {
    var members: PkgMember[>..]    = [];
    var mdecls:  DeclaredType[>..] = [];
    var scanned = false;
    for round in 64 {
        var decls: DeclaredType[>..] = [];
        collect_declared_types(db, 0, decls);
        var needs: TypeNeed[>..] = [];
        collect_type_needs(db, decls[..], needs);
        guard needs.len > 0 else { return; }
        if !scanned {
            scan_pkg_members(db, env, members, mdecls);
            scanned = true;
        }
        var loaded = false;
        for n in needs {
            let mi = sole_declaring_member(members[..], mdecls[..], n);
            guard mi >= 0 else { continue; }
            var disp: u8[>..] = [];
            clean_display_path(members[mi].path[..], env.root_dir, disp);
            guard find_existing_file(db, disp[..], members[mi].path[..]) < 0 else { continue; }
            let fid = load_and_parse_file_pkg(db, env.root_dir, members[mi].path[..], members[mi].pkg[..], false, false);
            guard fid >= 0 else { continue; }
            visit_file_imports_env(db, cfg, env, fid);
            loaded = true;
        }
        if !loaded { return; }
    }
}

fn visit_file_imports(
    db:       CompilerDb&,
    cfg:      const Config&,
    root_dir: const u8[:],
    file_id:  i32,
) {
    var pkgs:  DeclaredPkg[>..] = [];
    var allow: u8[..64][>..]    = [];
    populate_pkg_map_entries(cfg.pkg_map[..], pkgs);
    var env = ImportEnv {
        root_dir:       root_dir,
        pkg_map:        cfg.pkg_map[..],
        cache_dir:      cfg.cache_dir[..],
        pkgs:           pkgs,
        umbrella_allow: allow,
    };
    visit_file_imports_env(db, cfg, env, file_id);
}

fn locate_seed_path(root_dir: const u8[:], raw_path: const u8[:], out: u8[>..]&) -> bool {
    norm_slashes(raw_path, out);
    if file_exists(out[..]) { return true; }
    if root_dir.len > 0 && root_dir != "." {
        join_path_2(root_dir, raw_path, out);
        if file_exists(out[..]) { return true; }
    }
    join_path_2("../..", raw_path, out);
    return file_exists(out[..]);
}

fn base_name_of_path(path: const u8[:]) -> const u8[:] {
    var last_slash: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' {
            last_slash = i;
        }
    }
    let start = inc_i64(last_slash);
    guard start >= 0 && start <= path.len else { return path; }
    return path[start..];
}

fn try_preload_named_mod_kind(
    db:          CompilerDb&,
    root_dir:    const u8[:],
    name:        const u8[:],
    is_umbrella: bool,
) {
    guard name.len > 0 && name != "." && name != ".." else { return; }
    var rfile: u8[>..] = [];
    rfile.append(name);
    rfile.append(".goose");
    var root_mod: u8[>..] = [];
    join_path_2(root_dir, rfile[..], root_mod);
    if file_exists(root_mod[..]) {
        load_and_parse_file_pkg(db, root_dir, root_mod[..], root_dir, false, is_umbrella);
    }
}

fn try_preload_named_mod(db: CompilerDb&, root_dir: const u8[:], name: const u8[:]) {
    try_preload_named_mod_kind(db, root_dir, name, false);
}

fn preload_target_pkg_aggregators(db: CompilerDb&, root_dir: const u8[:], t_disk: const u8[:]) {
    var norm_root: u8[>..] = [];
    norm_dir_clean(root_dir, norm_root);
    var cur_dir: u8[>..] = [];
    cur_dir.append(dir_of_path(t_disk));
    var dir_mod: u8[>..] = [];
    var pbuf:    u8[>..] = [];
    for step in 8 {
        if cur_dir.len == 0 || cur_dir[..] == "." { break; }
        dir_mod.clear();
        dir_mod.append(cur_dir[..]);
        dir_mod.append(".goose");
        if file_exists(dir_mod[..]) {
            load_and_parse_file(db, root_dir, dir_mod[..], false);
        }
        if cur_dir[..] == norm_root[..] { break; }
        let parent = parent_of_dir(cur_dir[..]);
        if parent == cur_dir[..] || parent == ".." || parent == "." || parent.len == 0 {
            break;
        }
        pbuf.clear();
        pbuf.append(parent);
        cur_dir.clear();
        cur_dir.append(pbuf[..]);
    }
    try_preload_named_mod(db, root_dir, base_name_of_path(norm_root[..]));
    let file_count = db.files.len;
    for fi in file_count {
        if db.files[fi].is_target {
            var ns_buf: u8[..128] = [];
            copy_bounded_str(ns_buf, trim_ascii_ws(text_of(db, db.files[fi].ns_span)));
            try_preload_named_mod(db, root_dir, ns_buf[..]);
        }
    }
}

fn resolve_import_graph(
    db:       CompilerDb&,
    cfg:      Config&,
    root_dir: const u8[:],
    targets:  const u8[:][:],
) -> bool {
    var t_disk: u8[>..] = [];
    for t_idx in targets.len {
        let t_raw = targets[t_idx];
        guard locate_seed_path(root_dir, t_raw, t_disk) else { return false; }
        let fid = load_and_parse_file(db, root_dir, t_disk[..], true);
        guard fid >= 0 else { return false; }
        if cfg.follow_imports {
            preload_target_pkg_aggregators(db, root_dir, t_disk[..]);
        }
    }
    var r_disk: u8[>..] = [];
    for r_idx in cfg.roots.len {
        let r_raw = cfg.roots[r_idx][..];
        if r_raw.len > 0 && locate_seed_path(root_dir, r_raw, r_disk) {
            load_and_parse_file(db, root_dir, r_disk[..], false);
        }
    }
    var pkgs:  DeclaredPkg[>..] = [];
    var allow: u8[..64][>..]    = [];
    populate_pkg_map_entries(cfg.pkg_map[..], pkgs);
    var env = ImportEnv {
        root_dir:       root_dir,
        pkg_map:        cfg.pkg_map[..],
        cache_dir:      cfg.cache_dir[..],
        pkgs:           pkgs,
        umbrella_allow: allow,
    };
    let initial_count = db.files.len;
    for i in initial_count {
        collect_sourced_pkgs_in_file(db, env, i as i32);
    }
    for i in initial_count {
        visit_file_imports_env(db, cfg, env, i as i32);
    }
    return true;
}

fn resolve_import_graph(db: CompilerDb&, cfg: Config&, root_dir: const u8[:]) -> bool {
    var empty: const u8[:][..1] = [];
    return resolve_import_graph(db, cfg, root_dir, empty[..]);
}

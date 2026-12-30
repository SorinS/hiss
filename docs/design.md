# hiss Design

## Goals and priority

The primary goal is verifying Goose code in Lean 4, following the functional
model approach of Aeneas (Rust → Lean). Lean → Goose extraction is secondary
and scheduled for Phases 4 and 5 after the Goose → Lean pipeline covers real
Goose packages.

## Semantic model (release default and `--mode debug`)

`lean/Hiss/Prelude.lean` encodes Goose **release-build** semantics
(`docs/goose_spec.md` §6.2, §6.3, §10.4) explicitly via Lean's `Int` operations
(`Int.tdiv`, `Int.emod`, `Int.fdiv`) and `BitVec.ofInt`, plus opt-in checked
helpers for `--mode debug`:

- **Wrapping `+`, `-`, `*`:** signed and unsigned arithmetic wraps modulo
  $2^{\text{width}}$ in release builds (§6.2). Under `--mode debug`, signed
  `+`, `-`, `*`, unary `-`, and `/` switch to `addChecked`, `subChecked`,
  `mulChecked`, `negChecked`, and `divChecked`, returning `.error .overflow` on
  signed overflow.
- **Truncating `/`:** `Hiss.div` aborts with `.divByZero` on a zero divisor. At
  signed 64-bit width, `i64.min / -1` aborts with `.overflow`; at narrower
  signed widths, `MIN / -1` wraps in release builds (§6.2).
- **Euclidean `%`:** `Hiss.emod` aborts with `.divByZero` on a zero divisor and
  returns a value in $[0, |b|)$ for every integer type. `i64.min % -1` yields
  `0` (§6.2).
- **Masked shifts:** `Hiss.shl` and `Hiss.shr` mask the shift count modulo the
  operand bit-width. `shr` uses `Int.fdiv`, producing arithmetic shift for
  signed types (`-7 >> 1 == -4`) and logical shift for unsigned types (§6.2).
- **Integer casts and implicit widening (§6.3):** `sema/types.goose` records
  implicit integer widenings in `AstNode.coerce_ty` and emits `Hiss.cast`.
  Release mode emits wrapping `Hiss.cast` for both `as` and `as!`; `--mode debug`
  emits `Hiss.castChecked` for `as`.
- **Slices, byte builders, and bounds checks (§10.4):** `const u8[:]` and
  `u8[>..]&` lower to `Array UInt8`. `Hiss.len` returns `Int64.ofNat a.size`,
  `Hiss.get` returns `.error .outOfBounds` when `i < 0` or `i >= a.size`, and
  `u8[>..]&` parameters return updated arrays via tuple rebinding at call sites.
  A `u8[>..]` or `u8[>..<]` result, alone or among several, is an `Array UInt8`
  too, as a `T[>..]` result is an `Array T`: a value the caller owns, built in
  its destination (§4.1, §7.3), which nothing aliases and nothing writes back.
  1-arg `.resize(n)` emits `Hiss.resizeShrink` (shrink-only); 2-arg
  `.resize(n, v)` emits `Hiss.resizeFill`; `pop_n` emits `Hiss.popN`; `move_from`
  checks equal lengths and preserves `src` (`Hiss.moveFrom`). Negative slice
  bounds (`val[^k..]`) emit `(Hiss.len base) - k`. Goose has `.cap` only on
  limited arrays (§3.3), and hiss writes it only where the type gives it: `.cap`
  of a `T[..k]` is `(k : Int64)`, its receiver a variable or a field of one,
  whose evaluation has no effect to keep (goose folds such a `.cap` to k as
  well). Skipped: `.cap` of a `T[..]`, whose capacity is chosen where it is
  built; of a `k` hiss does not evaluate (named constants and literals it
  does); of an element or a call's result, whose evaluation may abort; and
  `buf.cap` of a growable array or a slice, which goose refuses. A u64
  compared with a `.len`, a `.cap` or a literal compares unsigned, the other
  operand converted to u64 without changing value (§6.1); a u64 against any
  other signed operand (goose allows a `let` bound to one of those) skips
  its function.
- **Several results (§7.1):** a tuple (`A × B`), which `let a, b = f()` and
  `a, b = f()` receive, `return f()` forwards, and a call standing alone drops.
  Anywhere else one value goes (`let a = f()`, an argument, an operand, a
  body's final expression), Goose takes the first result; hiss would write the
  tuple, so such a call skips its function ("call with several results as a
  value").
- **Limited arrays `T[..k]` (§4.2, §4.4, §5.3):** also an `Array`. Growing one,
  a variable or a field, emits `Hiss.pushBounded`, `Hiss.appendBounded` or
  `Hiss.resizeFillBounded` with its capacity `k`. A value of another kind that
  builds or is assigned one (a `let`, an assignment, a by-value argument, a
  literal's field, a result) and may be longer than `k` is checked with
  `Hiss.toBounded`: `.error .outOfBounds` past the capacity, as Goose aborts. A
  `T[..]` takes its capacity from its first value, which its type does not give:
  assigning one is skipped.
- **Slices and references bound to a variable (§2, §3.8, §3.10, §4.1):** a slice
  views its array and a reference names its referent; "a reference or slice
  retains its address or view, not a snapshot of its contents" (§2). Such a
  local is the copy hiss takes where it is bound (`let s := (← Hiss.slice xs 0
  2)`), which is the same as long as nothing writes the storage before the
  local is read again, and stays so there, so that proofs over such code keep
  their shape. Where the function writes the storage and then reads the local
  (in the order statements run: a branch that returns leaves no write behind,
  a loop runs its body again), a slice is a `Hiss.View`, the bounds it covers,
  read out of the array at each use: `let s := (← Hiss.view xs 0 2)`, `(s.of
  xs)`, `Hiss.View.sub` for a slice of it and `Hiss.View.whole` for a whole
  array; a reference reads as its referent, and `&x` read as a value is `x`.
  A whole array bound to a variable of a slice type (`let s: u8[:] = buf`) is
  a slice of it too: a write through it, or a callee given it to write,
  writes the array, which skips the function ("write through reference
  binding", as for any slice local).
  A resizable array does not shrink while a view of it is live (§5.1, §5.2), so
  the array holds what the view covers. Skipped, the construct named: a view of
  an element or of a construct's value, a limited array that shrinks while
  viewed (its slots keep their values, §5.3, §9.4), a slice assigned another
  while viewed, a slice variable bound to slices of two places, a name declared
  again. A slice stored in a field or an element of a local is a copy hiss
  cannot follow: the array written while that local is live, or written through
  the local and then read, skips the function, as does a write into a
  parameter taken by value that holds a slice, or through a slice in a field of
  a value that is neither a mutable reference parameter (whose writes go back
  to its callers) nor such a local.
- **Arguments that may overlap (§2, §7.1, §9.1):** Goose has no exclusivity
  rule, so a callee that writes through one argument changes what another
  argument viewing the same storage reads, while hiss passes each argument as
  a value of its own. A function's translation thus means what Goose means
  where no argument it writes shares storage with another argument, and hiss
  checks that at each call it translates: a call that may hand a callee
  writing one argument (a mutable reference parameter) another reaching the
  same storage skips the function ("arguments that may overlap, one written
  by the callee", naming both). What an argument reaches is followed, as
  places (`buf`, `p.data`, `xs[`), through the variable its name is declared
  as: slice and reference locals and their assignments, locals holding
  slices and struct values holding one, a variable a callee stores a slice
  of another argument in, names bound together to one call's results, and
  `for` binders. A function's own parameters are taken to be apart, which
  the checks of its callers make true; a write through a holder reaches no
  `const` slice it holds; and a slice a translated function returns views
  no growable buffer it writes (slice_ret_avoids_mut_bufs). A whole slice
  `a[..]` given to a mutable slice parameter is `a`; a field, an element or
  a sub-slice is written back into its place after the call.
  `distinct` before a parameter's type (goose v2026.7; v2026.6 refuses it)
  promises that no other argument reaches that parameter's storage, which
  goose checks at every call: by variable (two fields or two ranges of one
  variable are refused too), and for two parameters of the calling function,
  one of which must be `distinct` there. hiss skips a call goose refuses,
  and a `distinct` parameter whose type holds no reference or slice, and
  translates the function as it would without `distinct`.
- **Global variables (§11.1):** a `var` global is threaded through the
  functions that use it, in their own bodies or in the functions they call
  (sema/aborts.goose, plan_globals). Such a function takes the global as a
  parameter after its own, under the global's name without its namespace;
  one it writes it gives back after its results and mutable references, as
  it gives back a mutable reference parameter, so `return`, loops written as
  a `let rec` and `defer` carry it. A call passes the caller's value after
  its arguments and defaults, and binds what comes back as a statement of
  its own; an operand before it that reads the global, or a call that reads
  it, is read first (Short-circuit and conditional lowering). The module
  declares the value each global starts at, `def counter'init : Int64 :=
  0`, its initializer or its type's default (the prime keeps the name from
  every Goose name), and `main`'s wrapper passes those. A global is threaded where that is Goose's
  value at `main` and the threading is the program's own: its initializer
  is a value hiss writes in a `def` (no call); no global's initializer calls
  a function that writes it, or gives it to a mutable parameter; no
  `thread_fn` uses it (a thread program has globals of its own, §11.2); no
  other declaration has its name; and its type holds no array, slice or
  reference, so nothing views it but a reference argument. A function using
  one hiss does not thread is skipped ("global mutable variable counter:
  initializer: call to seed"), and so is one declaring a variable of a
  global's name it takes, one naming a global with `::` or its namespace,
  and a call giving a global by reference (or a place in it) to a function
  that uses that global, unless both only read it: the global would be two
  values.
- **Assertions and built-ins:** `assert(c)` lowers to `Hiss.assert c : Res Unit`,
  returning `.error .assertFailed` when `c` is false. `min`, `max`, `div_euclid`,
  `rem`, `abort`, and `panic` map to `Hiss` helpers. `print` stays skipped by
  default unless `--io` is passed.
- **Calls into std (§12):** hiss reads no std module. A call of a function the
  program does not declare is written as a `Hiss` model of std's function where
  it reaches std's: hiss read every module the program imports, std's aside;
  the call names std's namespace (`binary::u32be`, `::position`), or,
  unqualified or as a method (`s.ends_with(p)`), a global function of std,
  which neither the caller's namespace (in the program or another std module:
  regex's `find`) nor a nested function declares too (§11.1); and its
  arguments have types the model computes. Models: `rotl`, `rotr` and
  `byte_swap` by width (`Hiss.rotl32`, ...; the count of any integer type,
  modulo the width), `position`, `find`, `rfind`, `starts_with` and `ends_with`
  over arrays of integers or bools, `compare` of byte strings, and binary's
  readers (`Hiss.binary_u32be`, which aborts past the end). Any other call is
  skipped as before.
  For the functions that write a growable byte array or reach the OS, hiss
  adds std's declarations of those a program calls and does not declare
  (`add_std_decls`), each in a file named as its std module (`stdlib/os.goose`)
  at its line there, and the calls are those of a declared function: defaults
  written out, arguments widened, the array written back, effects carried to
  the caller. `random_bytes` and `mul_add` are std's own extern fns, declared
  opaque as any extern is (an `IO` action under `--io`; `noncomputable`, as
  its rounding is the platform's). `format_int`, `format_uint` and base64's
  `encode` and `decode`, declared at the instance whose `out` is a growable
  byte array, are calls of `Hiss.format_int` and the like, never declared; an
  `out` that is a limited array, whose capacity Goose checks at each push,
  skips the caller.
- **`extern fn` (§7.10):** a C function, declared `opaque`: a constant of its
  translated type whose value no proof can see, which takes no axiom. Mutable
  parameters are results, as for any function. `extern pure fn` promises no
  effects, so it is a function of its arguments: `noncomputable opaque`, and a
  module declaring one is a `noncomputable section`, which marks its callers
  (`partial def` ones too) noncomputable, so evaluating them is refused rather
  than run with the type's default. Any other extern may have effects, an abort
  or a crash in C among them: under `--io` it is an `IO` action whose
  `@[implemented_by]` throws an error naming it and its C symbol, and its
  callers are `IO`; without `--io` it is skipped, and its callers say `use
  --io`. Its C may write past a reference into the array or struct around the
  referent, so it is never passed a reference parameter or a `for &x` binder
  (an element or a field is refused as a mutable argument already). An extern
  named as a builtin hiss models (`min`, `popcount`, ...) is not declared: its
  calls are the builtin.

## Embedded DSL strategy

`Hiss` serves as the shared embedded DSL inside Lean:

1. Goose → Lean emits definitions against `Hiss.Prelude` (and later array,
   region, and `ExceptT` combinators).
2. Proofs target those emitted definitions directly using Lean core tactics
   (`simp`, `omega`, `decide`, `#guard`).
3. In Phase 4, Lean → Goose will accept this DSL plus a restricted pure Lean
   fragment, making Goose → Lean → Goose round-tripping testable by equality
   modulo formatting.

## Feature mapping roadmap

| Goose feature | Lean encoding | Difficulty |
| --- | --- | --- |
| `i8..u64`, `bool`, `/`, `%`, shifts | `IntN`/`UIntN`, `Bool`, `Hiss.{div,emod,shl,shr}` | Done |
| Multiple returns `-> A, B` | `Prod` (`A × B`) | Done |
| Implicit widening & `--mode debug` | `Hiss.cast`, `Hiss.*Checked` | Done |
| Value `struct`, plain `enum`, scalar `const` | `structure`, `inductive`, `def` | Done |
| `for`, `match`, aborting `&&`/`||`/`if` | `Hiss.rangeCount`, `match`, monadic lowering | Done |
| `const u8[:]`, `u8[>..]&`, `u8[>..]` results, scalar `T&`, `const u8[:][:]` | `Array`, `Hiss.{len,get,resizeShrink,resizeFill}`, tuple rebind | Done |
| `simd`/`inline`, generic fns (type arguments written or inferred), untyped parameters, `default<T>()`, `StringLit` | Monomorphized `def` (`f__u8_128`, `add__u8`), `Array.replicate`, byte `#[...]` | Done |
| Block arguments and named function values (`each(xs) { x => ... }`, `apply(x, f)`) | A `def` lifted from the block (`blk__caller`), an instance per call (`each__blk`), captured variables threaded | Done |
| Recursion, overloads, tagged `enum`, tail `match` | `def` with `termination_by` (decreasing recursion), else `partial def`, a call cycle as one `mutual` block; param-type mangling, `inductive` fields | Done |
| Counted `while` loops | `for` over `Hiss.trips` (a counted range), else `let rec` with `termination_by` | Done |
| Block-scoped `defer`, recursive lvalues, `f32`/`f64` | Watermarked LIFO defer, nested updates, `Float32`/`Float` | Done |
| `var` globals of scalars, enums and structs of them | Threaded parameters and results, `def g'init` | Done |
| `const` bool/struct LUTs, `[v; n]` defaults, `val[^1..]` | Unescaped `#[true, false]`, struct lits, `Hiss.len - k` | Done |
| `checkfree` facts, static `CapArray` enforcement | `CapArray` / obligations | Planned (Phase 2) |
| Index types `u32 in pool` | `{i // i < pool.size}` | Planned (Phase 2) |
| `return E from f`, general `T&` aliasing, nested fns | `ExceptT`, region model, state threading | Planned (Phase 3) |
| Coroutines | Lowered state machine | Hard (future) |
| `extern fn`, `extern pure fn`, `extern "lib" { ... }` | `noncomputable opaque`; `opaque ... : IO` (`--io`) | Done |
| `thread_fn`, queues | `opaque` declarations and axioms | Axioms only |
| `to_bytes`/`from_bytes`, `--io` Lean `IO` lowering | `opaque` / `IO` backend | Planned |

## Aliasing strategy (Phase 3)

Goose has no exclusivity rule on mutable references, so Aeneas-style backward
functions do not apply directly everywhere. The Goose compiler already infers
static roots per specialization (`goose --export-facts` exposes `mut_params`).

- Where roots are exact and disjoint, translate mutations cleanly into a
  region-per-root pure return tuple.
- Where roots merge or are inexact, fall back to an explicit memory map keyed
  by region slot.

Until then, each argument is a value of its own, and a call that may hand a
callee writing one argument another sharing its storage skips the function
(Semantic model, "Arguments that may overlap").

Today a reference bound to a variable (`let r = &c`, `let r: const i64& = c`,
or a variable-size variable bound without a written type; §3.8, §4.1) is
written as a copy of what it names, and `&x` read as a value as `x`. The copy
means what Goose means while neither it nor that storage is written, so a
write through the binding ("write through reference binding r"), or to the
storage after the binding in its block ("write to the referent of reference
binding r"), skips the function.

A `let` global is declared as a constant, its initializer's value. A `let`
forbids only assigning it whole (§4.4, §9.5), so where a function of the files
read writes one (a field or element assigned, a buffer method, a mutable
parameter given it, a reference or slice of it written through), that global
and every global initialized from it are not constants: a function reading
one is skipped ("let global the program writes: g"), and the module leaves
the global out, though it declares every other declaration.

## Short-circuit and conditional lowering

Lean's `do` elaborator hoists `(← e)` actions out of `&&`, `||`, and `if`
expression branches, which breaks Goose short-circuit evaluation.
`emit/lean_ctrl.goose` detects aborting operands with `needs_sc_lower` and
lowers `&&`, `||`, `if` expressions, and `while` conditions into explicit
branching `do` blocks using fixed-capacity `u8[..4096]` scratch buffers so
emitted code preserves exact Goose evaluation order. `defer` lowering uses a
growable watermarked stack so nested blocks, `break`, `continue`, `return`, and
tail expressions execute defers LIFO without leaking across sibling branches.

A call that writes a variable through a mutable reference argument, or a
global it threads (Semantic model, "Global variables"), and `xs.pop()`, are
written as statements before the one holding them (`let (_h1, _h0) := f a`
then `a := _h0`). Goose evaluates operands, arguments, fields and
results left to right, and reads a by-value operand before the operands after
it run (§2, §7.3), so an operand to their left that reads the variable is bound
to a temporary first (`let _h0 := a`), as are a compound assignment's old value
and an element assignment's index, and a call to its left whose callee reads
a global that it writes (`let _h0 := peek counter`). A slice or a reference is read where it is
used, as Goose reads it; but a slice keeps the length its array had, so a slice
of a growable or limited array, or a slice expression (which hiss copies),
before an operand that writes the array skips the function.

An element assignment resolves its destination first (§2), so Goose checks
the index before the right-hand side runs, and `Hiss.set` checks it after.
Where the right-hand side may abort otherwise than out of bounds (a division,
`assert`, a call that may abort), the index is checked first
(`Hiss.checkIndex`), and an index out of bounds is the abort reported, as Goose
reports it. Where both can only fail out of bounds, either order gives
`.outOfBounds`, and there is no check.

A place assignment writes through fields and elements: a compound assignment
to an element (`a[i] ^= t`, `s.h[i]++`), or any assignment to a field of a
field or of an element (`s.a.b = v`, `xs[i].f += v`). Goose resolves the place
first, left to right, each index evaluated once and checked, and reads a
compound assignment's old value before the right-hand side runs (§2). hiss
holds an index that reads through `←`, or that a later index or the
right-hand side writes, in a temporary; checks an index before a later index
or a right-hand side that may abort otherwise than out of bounds (a compound
assignment reads each element on the way, and then the old value, which
checks them); and writes the new value back from the place up to its
variable, with `Hiss.set` for an element and `{ s with f := v }` for a field,
reading the arrays and structs on the way as the right-hand side left them,
so that what it wrote elsewhere in them stays. An element assignment whose
array is reached through an element (`xs[i].ys[j] = v`) is written so too. A
growable or limited array on the way that the right-hand side writes skips the
function, as it does for an element assignment, and so does a place reached
through a reference or slice binding, a parameter taken by value, or a slice
held in a local's field.

A place given to a mutable parameter, a field, an element or a sub-slice of a
variable (`f(s.x)`, `f(a[i])`, `f(buf[lo..hi])`), is written back into the
place after the call (§2, §7.2). Goose resolves the place where the argument
is evaluated, so hiss evaluates its indexes and bounds there, once, holding
one that reads through `←` or reads what the call writes (a later argument, a
variable the call writes back), and checks them there where a later argument
may abort otherwise than out of bounds; the value is read at the call, as the
callee sees it. A sub-slice goes back with `Hiss.putRange`, which keeps the
array's length. Two places of one variable, unless two different fields,
skip the function as arguments that may overlap. A place given to an extern
with effects (C may write past it), an index or bound that needs statements
of its own, and a call's result stay skipped.

A `for` over an array iterates it in place (§6.5): each element is read at
its iteration, and a resizable or limited array's length before each
iteration, while Lean's `for x in xs do` iterates the `Array` it starts with.
Where the body writes the array, the loop goes over the indices and reads each
element there (`for _h0 in [0 : (xs).size] do let x := (← Hiss.get xs ...)`).
That needs a variable or field path whose length the body leaves alone; a body
that grows or shrinks the array, or writes an element or a slice expression it
walks, skips the function. A `for &x` loop writes `x` back at the end of each
iteration, where Goose writes through it at once, so a body that names the
array otherwise (but for its length) skips it too.

## Terminating loops and recursion

`sema/terminates.goose` finds the loops and recursive functions whose
termination follows from the code (goose_spec.md §6.4, §7.8), and the emitter
writes them as definitions Lean proves terminating, so that proofs can unfold
them: a `partial def` is opaque to Lean's kernel. A loop or function of any
other shape is written as before.

- A counted `while`: its condition starts with a comparison of an integer
  counter with a bound (`i < n`, `n > i`, `i > lo`, and `<=` or `>=` against
  a literal the counter's type keeps from wrapping when moved by one), the
  bound reads nothing the loop writes and can neither call nor abort, and
  every path round the loop (to its end or a `continue`) steps the counter
  once toward the bound (`i += 1`, `i++`, `i = i + 1`, or down). It stops
  within `Hiss.trips` iterations (the distance as a natural). A `guard`
  without an else, or whose else reaches its end, makes a loop not counted:
  Goose skips the rest of the block there (§6.4), and hiss writes the rest
  after the guard.
  - Exactly a counted range (the comparison is the whole condition; no
    `break`, `continue` or `return`): a `for` over `[0 : Hiss.trips i n]`,
    whose body steps the counter as before. It runs as many times as the
    `while`, in lock step.
  - Otherwise a `let rec _loopN` holding one iteration, which calls itself
    for the next: the variables the loop writes and that are declared
    outside it are its parameters and what it gives back, typed by
    `type_of%`; `break` gives them back, `continue` calls it, a `return`
    gives back `some` of the function's result (`Option`), which the call
    site returns. `termination_by Hiss.trips ...` and `decreasing_by
    all_goals hiss_up` (or `hiss_down`): Lean checks that each call is made
    with fewer trips left, so a shape found wrongly is rejected, not
    translated with another meaning. Not in a `partial def` (where Lean would
    make the `let rec` partial too), under `--io`, beside a `defer`, inside
    a `for &x` loop that writes back, around a call of the function itself,
    or where a step is in a branch that reaches its end: Lean's `do` joins
    the branches after their `if`, passing what they wrote as parameters,
    and the termination proof of the call after the join would not see the
    step.
- A recursive function that calls itself, and nothing that calls back into
  it: one parameter neither written nor declared again in the body, which
  every call back passes as `p - 1` under a guard (`p > lo`, an `if p <= lo`
  that returns, `guard p != 0`, `p == 0` returning first), as `p + 1` under
  a bound above it, or replaced by a remainder by it (`gcd(b, a % b)`):
  `def` with `termination_by Hiss.trips lo p`, `Hiss.trips p hi` or
  `Hiss.bits p` (its bits read unsigned), and `decreasing_by all_goals
  hiss_down` (`hiss_up`, `hiss_to_zero`, `hiss_remainder`). A guard counts
  where it calls nothing and cannot abort, so hiss writes it as the `if`
  Lean's termination proof reads. A function marked `recursive` that calls
  no function of a cycle is a plain `def`; one of a wider cycle stays a
  `partial def`. Under `--io` a function that calls itself stays one too.
- A call cycle of several functions (a strongly connected component of the
  call graph, `find_cycles` in `sema/aborts.goose`, Tarjan's algorithm) is
  one `mutual` block of `partial def`s in declaration order, written where
  its last function comes in topological order: after every function its
  functions call outside it, before every function calling it. Each of its
  functions is recursive, whichever the keyword marks (goose_spec.md §7.8
  marks the cycle's entry); Lean takes no `def` beside a `partial def` in one
  block. Under `--io`, each is in `IO` where one of them prints. Where one
  of them cannot be written, none is ("calls skipped fn").
- The termination proofs are Prelude lemmas (`Hiss.Step`: a step by one
  against a bound lowers `Hiss.trips`, a step down from a value other than
  zero lowers `Hiss.bits`, and so does a remainder by it), proved for the
  eight integer types, closed by the `hiss_compare` tactic from the guard in
  context. A scoped `wf_preprocess` lemma turns each bind of `Res` into
  `Hiss.bindOk` before Lean builds a well-founded definition, so that what an
  operation gave (`Hiss.emod a b = .ok r`) is in the termination proof's
  context; the definition's equations keep the bind.
- What proofs get: the equation lemma (`f.eq_1`, `f._loop0.eq_1`) is one
  step of the recursion or loop, and the functional induction principle
  (`f.induct`) follows its measure (lean/HissTests/TerminatingLoopsProps.lean).
  A counted range is a fold, which `Hiss.forIn_range_inv` reads.

## Blocks that reach their end

`guard` guards the rest of the block it is in (`docs/goose_spec.md` §6.4):
`guard c; rest` is `if c { rest }`, and `guard c else { s } rest` is
`if c { rest } else { s }`. `emit/lean.goose` writes such a guard as that `if`,
the rest of the block in its `then` branch (`write_guard_rest`): a block of its
own for the defers declared in it, and in a `for &x` body each branch writes the
element back. A guard whose else leaves on every path (`return`, `break`,
`continue`, `abort()`, `panic()`, a `loop` no `break` leaves, or an `if` whose
branches all leave; `block_leaves` in `sema/aborts.goose`) is written
`if !(c) then s` with the rest after it, which means the same. `block_leaves`
errs toward "may reach its end" (a `match`, a block and other loops are not
looked into), which costs a level of nesting, never a meaning.

A `loop` reaches its end where a `break` leaves it, rather than a loop or
`block` inside it (`loop_falls`): the block it ends then runs its defers, and a
`for &x` body its write-back, after the loop, and `return default` follows only
a function's last loop that no `break` leaves. Unsure, a loop counts as
reaching its end. A `break` that leaves a `block { }` skips its function: hiss
writes the block's statements in line, where Lean's `break` would leave the
loop around them. So does a `break` with a value, which hiss would drop.

## Constants initialized by a call

A global's initializer may call functions. Goose runs it once, before
`main`, after the globals declared before it, imported files first; naming
a global before its initializer has run is a compile error, also from a
function that initializer calls; and an initializer that aborts ends the
program there, before `main` (`docs/goose_spec.md` §11.1); a `const` of flat
fixed type whose initializer the compiler evaluates is stored in static
data, which changes when it is computed, not what. An initializer that
reads no global variable and does no I/O has no input: it computes the same
in every run. Either it never aborts, and its value is the constant's in
every run, or it always aborts, and no function of the program ever runs.

So where each function an initializer calls is one hiss translates, the
constant is the Lean def of the initializer
(`def TABLE : Array UInt32 := make_table`): the function is not skipped,
does no I/O, writes no reference parameter, has one result that the
constant's type takes as it is (a scalar may widen; an array adapted to
another length or capacity is not written), reads no global variable (whose
value would then depend on the initializers before it), and is in no call
cycle. Where one may abort (`call_init_may_abort`: a function that may, an
argument that must fit a limited parameter), the def is the initializer's
value where it does not abort and the type's default where it does:

```lean
def CRC32_TABLE : Array UInt32 :=
  match (show Res (Array UInt32) from do
    return (← crc32_make_table)) with
  | .ok v => v
  | .error _ => default
```

That is Goose's value in every run that reaches a function, which is every
run where a translated function's behaviour can be observed: when the
initializer aborts, the program ends before `main` and no function runs to
read the default. A type with no Lean default (`Inhabited`) leaves such a
constant out; every type hiss declares has one (structures and inductives
derive it). `classify_consts` takes such a constant as declared
(`SYM_FLAG_CONST_CALL`), and `settle_call_consts` leaves it out once the
functions are analyzed if a call is not one hiss translates
(`call_const_problem`), with each constant naming it; a function naming one
is skipped with the call's reason ("constant TABLE: initializer: call to
make_table, which hiss skips"), and another round of the analysis follows.

A function naming such a constant has the functions its initializer calls
as callees (`record_const_callees`, `AnalysisState.callee_via`): the callee
closure brings them into the module (also from another file, following
imports), they come first in the topological order, and their skip skips
the function, and their aborts do not reach it (the constant is a value,
which no run reads where they abort). `emit_lean_module` writes
the constant right after the last function it needs (`write_ready_consts`),
so before every function naming it, and a constant naming one
(`SYM_FLAG_CONST_DEFER`) after that one. The def is a `def`, never an
`abbrev`: Lean compiles it without evaluating it, so a table a loop builds
costs the module's build nothing; only what runs it (`#eval`, `#guard`,
`decide`) evaluates it.

## Files read following imports

A Goose program is compiled whole: `import a.b;` loads `a/b.goose` into the
program, and a name resolves over every file loaded, an import giving the
importing file no names the other files lack (`docs/goose_spec.md` §11.1,
goose's `docs/design/namespaces.md`). With `--follow-imports` hiss reads the
target and what it imports, as goose resolves each import (the importing
file's package, a declared package's module, std's aside). A file can also
name what none of its imports declares, which then compiles only in a
program loading the declaration some other way: gslib's
`compress/lzma.goose` names `xz.goose`'s `Sha256` and `XzStage` and imports
`compress` alone, and every program importing it imports `compress.xz` too.
So, for each type a declaration of a file read names (a struct field's, an
enum payload's, a type alias's, a function parameter's or result's) that no
file read declares where goose looks (the file's namespace, then the global
one; a qualified name in its namespace), hiss reads the file of the packages
it reads that declares it there, with what that file imports, and looks
again (`load_needed_type_files`): every program compiling the target loads
that file. Only where exactly one file declares it, and that file is no
program (no `main`), counting a package's files as goose does (every
`.goose` under its root but in the directories its sidecar excludes and those
with a sidecar of their own); never for a type the standard library declares
(`STD_TYPES`), which hiss does not read and a program may take instead.
Each file alone, or for a name only a function body uses, nothing more is
read.

## Repository layout for downstream proofs

`hiss` keeps `lean/Hiss/` (core Prelude and tests), `lean/HissTests/` (golden
generated modules including `Gen/Hex.lean`), `lean/HissIcuProofs/`, and a
compact 6-module `lean/HissAnserProofs/` showcase. Downstream packages host
their own proof suites (`goose-wing/lean/WingProofs` and
`anser/lean/AnserWebProofs`) consuming `hiss` via Lake `subDir = "lean"`.

## Monomorphization and unlock results

`hiss.goose` runs a deterministic generic-function monomorphization pass
(depth cap 16) over `GenericParam`/`GenericArg` ranges before typechecking,
substituting `default<T>()` to concrete array types (`default<u8[128]>()`) and
recording canonical mangled names (`encode_blocks__u8_128`,
`decode_blocks__u8_64`). An instance is told apart by its template and its
type arguments as texts, not by its mangled name (`u8[4]` and `u8[..4]`
mangle alike); a name another instance, or a concrete overload's type
overload name, has takes a number (`len_of__u8_4_2`). A call with type
arguments instantiates the generic function of its overload set as goose
looks it up (§11.1), the one with as many type parameters that takes the
arguments; where there are several, or one with more (goose infers the
rest), the call is left to the caller's skip.

Calls that write no type arguments are instantiated after typechecking,
round by round, each round typed again (an instance's own calls, and the
calls of instances, type the next). `sema/generics.goose` decides each call
as goose does (§7.1, §7.7):

- The overload set is the one goose looks the name up in (§11.1): a
  qualified name's namespace, for `x.f()` the namespace of `x`'s struct or
  enum where it declares `f`, else the calling function's namespace, then
  the global one. Sets never merge.
- A candidate binds its type parameters from the typed arguments, in order;
  a constant then adapts to the type they gave (`add(200, x)` with `x: u8`
  is the u8 instance). A parameter's type may mention a type parameter as
  `T`, `T&`, `const T&`, `T[:]`, `const T[:]`, `T[N]` or `T[..N]`: a bare T
  takes the argument's own type (a reference stays one), `T&` the storage an
  lvalue is or what a reference refers to, `T[:]` the elements of a slice or
  of an array viewed whole. An untyped parameter takes its argument's type.
- Candidates rank as goose's TryMatch ranks them: a concrete exact match,
  then a generic exact one, then a coercion (widening, an array viewed as a
  slice, a literal's fit, an f32 converted to an f64); a reference meets a
  value parameter as its pointee. One best is the call; a tie is no call
  goose accepts.
- The type arguments are written into the template's types by their
  canonical texts (`bignum::Aes`, sizes as numbers), and the instance is
  appended to the template's module, whose namespace its names resolve in.

What hiss cannot be sure goose binds the same way it refuses, and the
caller is skipped with the reason ("generic call whose type argument only a
literal gives: store (T)"): a type parameter only a literal binds (a literal
parameter, §7.7); two arguments binding one to two types; a function value
between the arguments; an integer generic parameter; a parameter type that
mentions one otherwise (a generic struct's instance); an argument whose type
hiss does not infer; a non-fixed variable passed to an untyped parameter,
which binds it by reference (§4.1); a function whose result type goose
infers from its body; an overload set hiss does not rank (an integer meeting
a float, a coercion it does not model); a float type argument an f32
destination may narrow (a call meeting a bare `T` the function returns,
§7.7's floating computation context); a type argument the template's file
would read as another type. A refused call keeps pointing at the generic
function, so that hiss's own overload pick does not take a concrete one goose
does not call. The byte-buffer specialization of a single `B&` parameter
applies only to a generic function no call instantiated. A generic function
is written only as its instances, under their own names, so it is no
overload of its name's concrete functions: `fetch` beside `fetch<S>` (the
same parameters and a function value) keeps its name and is not skipped.

A call that passes function values (§7.6) binds them, as goose does, to
the type parameters no parameter's type names, in order: the named
functions written after the arguments, then the trailing block. A named
function is called by name wherever the instance calls the value (`F(x)`
is `dbl(x)`, qualified so that the template's file reads it alike); calls
passing the same function share the instance. A block is lifted into a
function of the caller's module, in its file and namespace, so its names
mean what they meant there (`blk__total`); its parameters are the block's,
typed as each `F(...)` of the instance passes them (a fixed-size value's
own type, a temporary's, a non-fixed variable by reference, §4.1), then the
caller's variables the block names: a `var` by reference, so that what the
block writes is threaded back as any `T&` argument is; a reference or a
slice as it is; a `let` or a parameter of a primitive type by value. The
instance, made for that call alone (`each__blk`), takes the same variables
after its written parameters (before those left to their defaults), the
call hands them on, and each `F(...)` becomes a call of the lifted function
handing them to it: the block runs as often, and in the order, that the
template calls it, in any context (a `while` condition, after `&&`). The
block's value is the lifted function's result. hiss's checks of a call's
arguments then apply to the instance's call: a variable the block reaches
that another argument reaches too, one written, is left out (`bump(k) { v
=> k += v; }`).

`sema/blocks.goose` refuses what the lifted function would not mean, and
the caller is skipped with the reason ("block argument that returns from
the function it is written in: each"): a `return` in the block, which
returns from the function the block is written in (§7.6, §7.9); a `break`
or `continue` of no loop of the block; a `var` parameter; a block declaring
the name of a caller's variable in scope; a variable hiss does not pass (a
`let` struct or array, which a view may write, §9.5; a match binder; a `for
&x` binder); a name of the block's that is neither a variable of the caller
nor a global; a recursive caller, which the block may call back (a cycle
this base writes in an order Lean rejects, until fix/mutual-recursion);
a caller that declares functions, or that has a construct
hiss does not parse (a `let x: i64;` would hide the variable the block
names); a template that passes the value on, or whose instance would pass
a block to it again (each round would make another instance); an argument
of a type hiss does not infer, a constant (a literal
parameter, §7.7), or calls passing different types; a block's value of no
fixed-size type, or a constant, which goose adapts at each call; a template
of no written result ending in a call of a block or function with a value;
a `guard` that does not leave, in the block or in the template, which this
base writes as an `if` the rest runs after (fix/guard-rest-of-block). A
named function nested in another is refused too. `sema/types.goose` keeps binary arithmetic at operand
width before applying implicit widening (`b - '0'` wraps at `u8` before widening
to `UInt32`), skips `buf.cap` on growable buffers and slices, allows returning non-aliasing
`const` input slices alongside mutable buffer params, and types implicit tail
expressions (`stdlib/binary.goose`).

Verified `hiss check` unlock deltas vs `v0.4.1`: `hex.goose` 2/7 → 10/10
(`--strict`), `anser/dom/policy.goose` 4/42 → 45/45,
`anser/css/rule_index.goose` 4/47 → 75/105, `anser/runtime/csp/csp.goose`
8/42 → 38/58, `anser/selector/parser.goose` 9/39 → 29/42,
`anser/storage/wal.goose` 5/42 → 23/42, `stdlib/binary.goose` 33/81 → 63/81,
`goose-wing/h1/wire.goose` 6/64 → 65/121, `goose-wing/core/url/ip.goose`
12/43 → 47/72, `goose-wing/http/headers/chunked_fsm.goose` 13 → 31/34,
`goose-wing/http3/qpack_codec.goose` 9 → 17/20, and
`goose-icu/kernel/utf8.goose` 16/16.

## Findings from `anser` browser verification

Running `hiss` and Lean 4 core (`Std.Tactic.BVDecide`) against 6 `anser`
modules surfaced two real integer-wrap edge cases:

1. `anser/selector/matcher.goose` (`sel_matches_an_plus_b`): with `idx = 1`,
   `a = 1`, and `b = -2147483648`, 32-bit release subtraction wraps
   `diff = 1 - (-2147483648)` to `-2147483647 < 0`, returning `false` even
   though `1 = 1 * 2147483649 + (-2147483648)`. Proven as
   `sel_an_plus_b_i32_wrap_bug` in `lean/HissAnserProofs/SelectorProps.lean`.
2. `anser/storage/wal.goose` (`decode_u32_le`): checks `pos + 4 <= src.len`
   instead of `4 <= src.len - pos`, so `pos + 4` wraps negative near `i64.max`.
   Reflected in the precondition of `decode_u32_le_short` in
   `lean/HissAnserProofs/WalProps.lean`.

## Skip policy

`hiss` translates every top-level declaration of the files it translates,
or reports it:

- Every emitted declaration (`def`, `structure`, `inductive`, `abbrev`) is
  complete and well-typed.
- A function with a `requires` clause is skipped: the clause is an assert
  that runs first in the body (§7.17), which hiss does not write. With
  results it is read as part of their type ("return type"), without them
  as "requires or ensures clause".
- A function with a block of more than 256 statements is skipped ("block
  longer than Lean's do elaborator takes"): Lean's `do` elaborator recurses
  about twice per statement of a block, within a default maxRecDepth of 512,
  and a longer block fails the module holding it.
- The module declares every struct, enum, type alias (an `abbrev`) and
  constant hiss translates, whether a translated function uses it or not, so
  that it mirrors the file and proofs can name them.
- Unsupported functions, and callers of skipped functions, are omitted from the
  generated module body and recorded as header comments:
  `-- hiss: skipped <name>: unsupported <reason> (<file>:<line>:<col>)`.
- Any other declaration hiss leaves out is recorded alike, after the
  functions, with the keyword that declares it:
  `-- hiss: skipped struct Opt: unsupported field Opt.a: i64? (f.goose:1:14)`.
  These are structs and enums of a type hiss does not translate (the field
  or variant why), type aliases of one, constants it cannot declare at their
  type (an initializer a `def` cannot evaluate: an operation that may abort,
  a call of a function that is no pure def), and global variables hiss does
  not thread (Semantic model, "Global variables"). A function using one is
  skipped, naming it.
- An `extern fn` has no body: it is declared opaque and listed in the header
  as `-- hiss: opaque <name>: ...`, or `-- hiss: builtin <name>: ...` when its
  calls are a `Hiss` builtin; `hiss check` reports it as `opaque (pure)`,
  `opaque (io)` or `builtin`, with its C symbol. An opaque one counts as a
  function translated, an extern with effects skipped without `--io` as one
  left out, with its reason, and a builtin one on its own.
- Matching diagnostics are written to stderr. `hiss check` lists a line per
  function (`ok (pure) f`, `opaque (pure) g = "sym"`, `skip f: unsupported
  ...`), then one per other declaration left out (`skip struct Opt:
  unsupported ...`). Both commands end with a summary on stderr: `hiss:
  translated 4 of 8 functions (1 opaque extern); left out 4 functions, 1
  struct, 1 global; 1 builtin extern fn`.
- Under `--fn`, the module holds the selected functions and what they use,
  and only those functions are reported.
- Exit code is `0` when everything is translated or reported; a skip is not
  an error. With `--strict`, anything left out, a function or another
  declaration, yields exit code `1`; an opaque or builtin extern is not left
  out. An error in the source (a declaration hiss does not parse) yields `1`
  without it, and an unreadable input or unwritable output `2`.

## Parser divergence from upstream `goose2rfc`

`frontend/parser.goose` fixes `bin_op_prec` to match Goose/Rust precedence
(`docs/goose_spec.md` §6.1 / Appendix D): `||` (1) < `&&` (2) <
`== != .== .!= ~=` (3) < `< <= > >=` (4) < `|` (5) < `^` (6) < `&` (7) <
`<< >>` (8) < `+ -` (9) < `* / %` (10), with postfix `as`/`as!` binding tighter
than unary `- ! ~ &`. Upstream `goose2rfc` grouped bitwise and shift operators
at the same level.

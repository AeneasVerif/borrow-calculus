#import "@preview/curryst:0.6.0": rule, prooftree

#let llbca = $"LLBC"^alpha$

// ── Proof tree wrapper ─────────────────────────────────────────────────────
// Curryst 0.6.0 places rule names to the right of the inference bar via the
// `name:` parameter, which makes wide rules even wider. This wrapper renders
// the proof tree *without* a name and stacks a smallcaps label centered above
// it instead. Callers pass plain content for `name:` (no need for smallcaps).
// We also bump `vertical-spacing` from the default to 0.5em so that rules with
// tall symbols (subscripts, accents, overlines) don't visually overlap the bar.
#let nrule(name: none, ..args) = {
  let tree = prooftree(rule(..args), vertical-spacing: 0.4em)
  if name != none {
    stack(dir: ttb, spacing: 0.6em, align(center, smallcaps(name)), tree)
  } else {
    tree
  }
}

// ── Helpers ─────────────────────────────────────────────────────────────────

/// Red warning box for important notes / TODOs.
#let warning(body) = block(
  fill: rgb("#ffe0e0"),
  inset: 0.8em,
  radius: 4pt,
  width: 100%,
  text(red, weight: "bold")[⚠ #body]
)

/// Orange todo box for pending work items.
#let todo(body) = block(
  fill: rgb("#fff3e0"),
  inset: 0.8em,
  radius: 4pt,
  width: 100%,
  [🔧 #body]
)

/// Blue remark box for noteworthy observations.
#let remark(body) = block(
  fill: rgb("#e0e8ff"),
  inset: 0.8em,
  radius: 4pt,
  width: 100%,
  text(blue.darken(10%))[💬 #body]
)

/// Green info box for informational notes.
#let info(body) = block(
  fill: rgb("#e0f5e0"),
  inset: 0.8em,
  radius: 4pt,
  width: 100%,
  //text(green.darken(20%))[🌿 #body]
  [🌿 #body]
)

/// Render a keyword in code style.
/// Use inside math mode: $#kw("keyword")$
#let kw(s) = raw(s)

/// Overhead right-arrow accent (sequence / vector notation).
/// Equivalent to LaTeX \vec or \overrightarrow.
/// Use inside math mode: $#ov($tau$)$
#let ov(x) = $accent(#x, arrow.r)$

/// "mut" keyword
#let kmut = kw("mut")

// ── Types (τ) ───────────────────────────────────────────────────────────────
// τ ::= ...

/// bool literal type
#let tbool = kw("bool")

/// Type variable
#let tvar(name) = $#name$

/// uint32 literal type
#let tu32 = kw("u32")

/// int32 literal type
#let ti32 = kw("i32")

/// Remaining integer types
#let tu8 = kw("u8")
#let tu16 = kw("u16")
#let tu64 = kw("u64")
#let tu128 = kw("u128")
#let ti8 = kw("i8")
#let ti16 = kw("i16")
#let ti64 = kw("i64")
#let ti128 = kw("i128")
#let tusize = kw("usize")
#let tisize = kw("isize")

/// width(τ_int), signed(τ_int): bit width and signedness of an integer type
#let pwidth(t) = $#kw("width") (#t)$
#let psigned(t) = $#kw("signed") (#t)$
/// BitVec(w): bit vectors of width w
#let bitvec(w) = $#kw("BitVec") (#w)$

/// Symbolic literal and conditional type; sans-serif distinguishes type syntax.
#let tsymb(s, t) = $#s : #t$
#let tite(s, t0, t1) = $sans("if") thin #s thin sans("then") thin #t0 thin sans("else") thin #t1$
#let pexpand(s, b, t) = $#kw("expand") (#s, #b, #t)$
// `t2 = expand(s, b, t)`, the (relational) symbolic value expansion.
#let jexpand(s, b, t, t2) = $#t2 = #pexpand(s, b, t)$
// The lifetime arguments instantiating every lifetime parameter of a type declaration with ∅.
#let dlftemptyargs(td) = $#ov($emptyset$)$
// The instantiation of the existential lifetimes of a constructor with ∅.
#let dexistsemptyargs(td, n) = $#ov($emptyset$)$
// The free lifetime denoted by a lifetime of a type: an implicit coercion.
#let lftfree(a) = a
#let symbof(t) = $#kw("symbolic_ids") (#t)$

/// Simple mutable borrow: &α mut τ
#let stmutb(l, t) = $\&#l #kmut #t$

/// Mutable borrow with promise/actual: &α mut (τ_promise | τ_actual)
#let tmutb(l, promise, actual) = $\&#l #kmut (#promise | #actual)$

/// Simple shared borrow: &α shr τ
#let stshrb(l, t) = $\&#l thin #t$

/// Shared borrow with promise/actual: &α (τ_promise | τ_actual)
#let tshrbOld(l, promise, actual) = $\&#l (#promise | #actual)$

/// Shared borrow
#let tshrb(l, t) = $\&#l thin #t$

/// Reserved loan: activation lifetime, promised/current types, future lifetime/type.
#let tresl(a, promise, current, b, future) = $floor.l #a thin #kw("res") (#promise | #current) thin #b thin #future floor.r$

/// Reserved borrow: activation lifetime/type and future lifetime/type.
#let tresb(a, promise, b, future) = $\&#a thin #kw("res") thin #promise thin #b thin #future$

/// Mutable loan: ⌊α mut τ⌋
#let tmutl(l, t) = $floor.l #l #kmut #t floor.r$

/// Shared loan: ⌊α τ⌋
#let tshrl(l, t) = $floor.l #l thin #t floor.r$

/// ADT type: T⟨α⃗, τ⃗⟩
#let tadt(adt, l, t) = $#adt chevron.l #l, #t chevron.r$

/// The nth constructor of the type declaration T: T.C_n
/// (shorthand for T.constructors[n])
#let dcons(adt, n) = $#adt.#math.attach($C$, br: n)$

/// Constructor application: T.C_n⟨τ⃗⟩ υ⃗; type arguments record layout only.
#let tcons(adt, n, t, fs) = $#dcons(adt, n) chevron.l #t chevron.r #fs$

/// Set of variants: T⟨τ⃗⟩.{ V(n)‾ }, given the element (e.g. V(n));
/// type arguments record layout only.
#let tvariants(adt, t, elem) = $#adt chevron.l #t chevron.r . {#ov(elem)}$

/// Set of variants with explicit contents: T⟨τ⃗⟩.{ contents }
/// (e.g. {C_n υ⃗, ...}, or {V(m)‾, C_n υ⃗}).
#let tvariantsset(adt, t, content) = $#adt chevron.l #t chevron.r . {#content}$

/// The field types of the n-th constructor in a set of variants V (or none).
#let vlookup(vs, n) = $#vs (#n)$

/// Boxed type: Box τ
#let tbox(t) = $#kw("Box") #t$

/// Simple bottom (invalid) value type
#let stbot = $bot$

/// Boxed type: bottom(τ)
#let tbot(t) = $bot(#t)$

/// Function pointer type: for⟨n⟩ fn(τ⃗) → τ where 𝒞
/// (binds n lifetimes, subject to the lifetime constraints 𝒞)
#let tfnptr(n, c, ts, t) = $#kw("for") chevron.l #n chevron.r thin #kw("fn") (#ts) arrow.r #t thin #kw("where") thin #c$
#let tfnptrnowhere(n, c, ts, t) = $#kw("for") chevron.l #n chevron.r thin #kw("fn") (#ts) arrow.r #t$

/// Bound lifetime: ⟨d, i⟩ (the i-th lifetime of the d-th enclosing binder)
#let lbound(d, i) = $chevron.l #d, #i chevron.r$

/// Opening a binder: replace the lifetimes bound by the outermost binder with
/// the given lifetimes: open(β⃗, τ)
#let topen(bs, t) = $#kw("open") (#bs, #t)$

/// Closing a binder (dual of open): replace the given free lifetimes with the
/// lifetimes bound by a new outermost binder: close(β⃗, τ)
#let tclose(bs, t) = $#kw("close") (#bs, #t)$

/// Freshness of a vector of free lifetimes: fresh(n, β⃗, X)
#let pfreshv(n, bs, x) = $#box[#raw("fresh")$(#n, #bs, #x)$]$

/// The elements of a list are pairwise distinct: nodup(β⃗)
#let pnodup(bs) = $#box[#raw("nodup")$(#bs)$]$

/// Extension of a lifetime context with live lifetimes (no constraints): Γ ∪ {β⃗}
#let laddlivev(g, bs) = $#g union {#bs}$

/// Local closure of a type under a stack of binder arities: closed_in(A⃗, τ)
#let pclosedin(a, t) = $#box[#raw("closed_in")$(#a, #t)$]$

/// Closed type (no dangling bound lifetimes): closed(τ)
#let pclosed(t) = $#box[#raw("closed")$(#t)$]$

/// Extension of a lifetime context with opened lifetimes and constraints: Γ ∪ {β⃗, 𝒞}
#let lextend(g, bs, c) = $#g union {#bs, #c}$
/// Extending a lifetime context with constraints only, rendered Γ ∪ 𝒞
#let lextendc(g, c) = $#g union #c$

/// Γ ∪ {γ} ∪ {γ ≤ α | α ∈ Γ.live}: Γ with a fresh live lifetime γ placed below every live
/// lifetime of Γ (Lean `LftCtx.freshBelow`).
#let lfreshbelow(g, gam) = $#g union {#gam} union {#gam <= alpha | alpha in #g.#kw("live")}$
/// `Γ` extended by the fresh lifetimes `x⃗_m` in turn, each below the live lifetimes before it
/// (Lean `gs.foldl LftCtx.freshBelow Γ`).
#let lfreshbelows(g, x) = $#g union {#ov($#x _m$)} union {#x _m <= alpha | alpha in (#g).#kw("live") union {#x _(m') | m' < m}}$

/// Replacing ∅ and every free lifetime dead in Γ by γ in τ (bound lifetimes
/// are unchanged): replace_dead(Γ, γ, τ)
#let preplacedead(g, c, t) = $#box[#raw("replace_dead")$(#g, #c, #t)$]$

/// Ending the dead lifetimes of a set of lifetime constraints: end_Γ(𝒞)
#let pendc(g, c) = $#kw("end")_(#g) (#c)$

/// Instantiated signature of a function: sig_𝒟(f, γ⃗, α⃗^?, τ⃗)
#let tfnsig(dctx, f, bs, l, t) = $#kw("sig")_(#dctx) (#f, #bs, #l, #t)$


/// Frozen lifetime: frozen(α)
#let lfrozen(lifetime) = $#kw("frozen") (#lifetime)$

/// Type-variable constraint judgement: Δ ⊢ a : K
#let jtyvar(delta, name, capability) = $#delta tack.r #name : #capability$
#let jtycopy(delta, name) = jtyvar(delta, name, kw("Copy"))
#let jtymove(delta, name) = jtyvar(delta, name, kw("Move"))
/// Forgettability constraint: Δ ⊢ a : Forget
#let jtyforget(delta, name) = jtyvar(delta, name, kw("Forget"))

#let tyvarempty = $emptyset$

#let tyvarcontains(delta, name) = $#name in #delta$

/// Optional-lifetime deadness notation: dead(α?)
#let ldead(lifetime) = $#kw("dead") (#lifetime)$

/// Kill an optional lifetime or a set of lifetimes in a lifetime context.
#let lkill(gamma, lifetimes) = $#gamma.#kw("kill") #lifetimes$

/// Remove a single lifetime and its constraints from a lifetime context (without killing shorter lifetimes).
#let lremove(gamma, lifetime) = $#gamma.#kw("remove") #lifetime$

/// Static lifetime
#let lstatic = `'static`

/// Erased lifetime
#let lerased = `'_`

/// Subtyping
#let subtype = $<=$
#let tequiv = $equiv$

/// Shared subtyping
#let ssubtype = $<=^\&$
#let ssupertype = $>=^\&$
#let stequiv = $equiv^\&$
#let jssubtype(dctx, delta, gamma, t1, t2) = $#dctx, #delta, #gamma tack.r #t1 ssubtype #t2$
#let jsequiv(dctx, delta, gamma, t1, t2) = $#dctx, #delta, #gamma tack.r #t1 stequiv #t2$

/// Subtyping modes
#let mregular = kw("regular")
#let mshared = kw("shared")
#let mfnptr = kw("fnptr")
/// share(m): the mode under a shared borrow
#let pshare(m) = $#kw("share") (#m)$
/// adt_mode(T_d, j, m): the mode of the j-th type argument of an ADT
#let padtmode(td, j, m) = $#box[#raw("adt_mode")$(#td, #j, #m)$]$

/// Mode-carrying subtyping: 𝒟, Δ, Γ, Α, m ⊢ τ ≤ τ'
#let jmsubtype(dctx, delta, g, alpha, m, a, b) = $#dctx, #delta, #g, #alpha, #m tack.r #a <= #b$
/// Mode-carrying type equivalence: 𝒟, Δ, Γ, m ⊢ τ ≡ τ'
#let jmequiv(dctx, delta, g, m, a, b) = $#dctx, #delta, #g, #m tack.r #a tequiv #b$

// ── Declarations and variance ───────────────────────────────────────────────

/// Declaration-context lookup: 𝒟[T]. *Partial*: 𝒟[T] = T_d states that T is
/// declared in 𝒟 with declaration T_d, so a rule that reads a declaration
/// carries a lookup premise and needs no separate declaredness premise.
#let dlookup(dctx, adt) = $#dctx [#adt]$

/// Variance annotations: covariant, contravariant, invariant
#let vcovar = $+$
#let vcontra = $-$
#let vinv = $=$

/// Variance reversal, ordering and composition
#let vreverse(v) = $#kw("reverse") (#v)$
#let vcompose(v1, v2) = $#kw("compose") (#v1, #v2)$

/// Variance-indexed subtyping: subtype(𝒟, Δ, Γ, variance, τ, τ')
#let vsubtype(dctx, delta, gamma, v, t1, t2) = $#box[#raw("subtype")$(#dctx, #delta, #gamma, #v, #t1, #t2)$]$

/// Variance-indexed shared subtyping: shared_subtype(𝒟, Δ, Γ, variance, τ, τ')
#let vssubtype(dctx, delta, gamma, v, t1, t2) = $#box[#raw("shared_subtype")$(#dctx, #delta, #gamma, #v, #t1, #t2)$]$

/// Mode-carrying variance-indexed subtyping: subtype(𝒟, Δ, Γ, m, variance, τ, τ')
#let vmsubtype(dctx, delta, gamma, m, v, t1, t2) = $#box[#raw("subtype")$(#dctx, #delta, #gamma, #m, #v, #t1, #t2)$]$

/// Variance-indexed lifetime comparison: lifetime_comp(Γ, variance, α?, β?)
#let vlftcomp(gamma, v, a, b) = $#box[#raw("lifetime_comp")$(#gamma, #v, #a, #b)$]$

/// Type substitution: σ(τ)
#let tsubst(sigma, ..args) = {
  assert(args.pos().len() <= 1, message: "expected at most one substitution argument")
  if args.pos().len() == 0 {
    sigma
  } else {
    $#sigma \(#(args.pos().at(0))\)$
  }
}

/// Field of a type declaration: T_d.field
#let dfield(decl, name) = $#decl.#kw(name)$
/// The lifetime parameters of a declaration: T_d.lifetimes
#let dlifetimes(decl) = $#decl.#kw("lifetimes")$

/// Indexed field of a type declaration: T_d.field[i]
#let dat(decl, name, i) = $#dfield(decl, name)#box[$bracket.l #i bracket.r$]$

/// Field k of the nth constructor of a type declaration: T_d.C_n.fields[k]
#let dconsfield(decl, n, k) = $#dcons(decl, n).#kw("fields")#box[$bracket.l #k bracket.r$]$

/// The declared field types of the nth constructor of a type declaration,
/// instantiated at the given lifetime and type arguments:
/// T_d.field_types n ⃗α? ⃗τ (and optionally the instantiation ⃗γ? of the existential lifetimes)
#let dfieldtypes(decl, n, l, t, ..g) = {
  if g.pos().len() == 0 {
    $#decl.#kw("field_types") thin #n thin #l thin #t$
  } else {
    $#decl.#kw("field_types") thin #n thin #l thin #t thin #(g.pos().at(0))$
  }
}

/// Existential lifetimes of a constructor: T_d.C_n.exists (and its l-th element)
#let dconsexists(decl, n) = $#dcons(decl, n).#kw("exists")$
#let dconsexistsat(decl, n, l) = $#dcons(decl, n).#kw("exists")#box[$bracket.l #l bracket.r$]$
/// Free lifetimes of a declared field type at the positions where existential lifetimes are forbidden
#let prestrictedlfts(t) = $#box[#raw("restricted_lfts")$(#t)$]$
/// The path π (resp. the projections Π in τ) dereferences no shared borrow and enters no shared loan
#let pnoshared(o, pi) = $#box[#raw("no_shared")$(#o, #pi)$]$
/// Fold judgement: 𝒟, Δ, Γ ⊢ τ ↝^fold_γ⃗ τ'
#let jfold(dctx, delta, g, gs, a, b) = $#dctx, #delta, #g tack.r #a arrow.r.squiggly^#kw("fold")_#gs #b$
/// Borrow-free path: no_borrow_loan_path(τ, Π)
#let pnoborrowloanpath(t, pi) = $#box[#raw("no_borrow_loan_path")$(#t, #pi)$]$

/// Boolean disjunction of two `inside` flags.
#let borelse(a, b) = $#a or #b$
#let bandalso(a, b) = $#a and #b$
#let oissome(x) = $#x != emptyset$
#let oisnone(x) = $#x = emptyset$
#let ogetd(x, d) = $#x.#kw("getD") thin #d$
#let iffprop(a, b) = $#a arrow.l.r.double #b$

/// Variance of an indexed binder of a type declaration: T_d.field[i].variance
#let dvariance(decl, name, i) = $#dat(decl, name, i).#kw("variance")$

/// The declared variance of the i-th lifetime / j-th type parameter. The Lean
/// model makes these lookups total (out-of-range yields `invariant`), which
/// well-formedness makes unobservable.
#let dlftvariance(decl, i) = $#dat(decl, "lifetimes", i).#kw("variance")$
#let dtyvariance(decl, j) = $#dat(decl, "typeVars", j).#kw("variance")$

/// Δ(T_d): the type-variable context bound by a declaration
#let dtyvarctx(decl) = $Delta(#decl)$
/// Δ(T_d) ∪ {T_d.κ}: Δ(T_d) extended with the constraints selected by the clause T_d.κ
#let dtyvarctxwith(decl, field) = $Delta(#decl) union {#dfield(decl, field)}$
#let dtyvarctxmove(decl) = dtyvarctxwith(decl, "move")
#let dtyvarctxcopy(decl) = dtyvarctxwith(decl, "copy")

/// wf_variance(𝒟, polarity, T_d, τ)
#let pwfvariance(dctx, polar, decl, t) = $#box[#raw("wf_variance")$(#dctx, #polar, #decl, #t)$]$

/// wf_decl(𝒟, T_d): T_d is a well-formed type declaration
#let pwfdecl(dctx, decl) = $#box[#raw("wf_decl")$(#dctx, #decl)$]$

// ── Statements (s) and blocks (block) ───────────────────────────────────────────
// s ::= ...   block ::= ...

#let sblock = $b l o c k$

/// Assignment: p := rv
#let eassign(p, rv) = $#p := #rv$

/// Abort: stop the execution of the program
#let eabort = kw("abort")

/// Free a box: free p
#let efree(p) = $#kw("free") thin #p$

/// Function call: p := f⟨α⃗, τ⃗⟩(op⃗)
#let ecall(p, f, l, t, ops) = $#p := #f chevron.l #l, #t chevron.r (#ops)$

/// Function pointer call: p := op⟨α⃗⟩(op⃗)
#let ecallptr(p, op, l, ops) = $#p := #op chevron.l #l chevron.r (#ops)$

/// Function exit
#let ereturn = kw("return")

/// Break out of the n-th enclosing loop: break n
#let ebreak(n) = $#kw("break") thin #n$

/// Continue the n-th enclosing loop: continue n
#let econtinue(n) = $#kw("continue") thin #n$

/// No-op
#let enop = kw("nop")

/// Integer switch (includes if-then-else): switch op { branches fallback }
#let eswitch(op, branches, fallback) = $#kw("switch") thin #op thin
  \{ #branches thin #fallback \}$

/// Case analysis: match p { branches }, without a fallback. In BC, Eval-Match-Adt
/// requires every constructor; Eval-Match-Cons requires the selected branch;
/// Eval-Match-Variants requires the constructors of the set.
#let ematch(p, branches) = $#kw("match") thin #p thin \{ #branches \}$

/// Loop: loop { b }
#let eloop(b) = $#kw("loop") thin \{ #b \}$

/// Empty block
#let bnil = $bracket.l bracket.r$

/// Block sequence (cons): s :: b
#let bcons(s, b) = $#s :: #b$

// ── Statement evaluation results (r) and outcomes ───────────────────────────

/// Successful evaluation
#let runit = $()$

/// Return result
#let rreturn = kw("return")

/// Break result: break n
#let rbreak(n) = $#kw("break") thin #n$

/// Continue result: continue n
#let rcontinue(n) = $#kw("continue") thin #n$

/// The abort outcome: it carries no state
#let oabort = kw("abort")

/// The out-of-fuel outcome: it carries no state
#let ooutoffuel = kw("out_of_fuel")

/// An outcome carrying a state: (r, Γ, Ω)
#let ostate(r, g, o) = $(#r, #g, #o)$

/// lift(o): the outcome o seen from outside one loop level (partial)
#let olift(o) = $#kw("lift") thin #o$

/// o is a successful (unit) outcome
#let oisunit(o) = $#o.#kw("isUnit")$

/// o is the abort outcome
#let oisabort(o) = $#o.#kw("isAbort")$

/// o is the out-of-fuel outcome
#let oisoutoffuel(o) = $#o.#kw("isOutOfFuel")$

// ── Rvalues (rv) ────────────────────────────────────────────────────────────
// rv ::= ...

/// Rvalue metavariable
#let krv = $r v$

/// Mutable borrow expression: &mut p
#let embrw(p) = $\& #kmut #p$

/// Immutable (shared) borrow expression: & p
#let ebrw(p) = $\& #p$

/// Reserved (two-phase) borrow expression: &res p
#let erbrw(p) = $\& #kw("res") #p$

/// Alias: two-phase borrow = reserved borrow
#let tpbrw = erbrw

/// New allocation: new op
#let enew(op) = $#kw("new") #op$
/// Cast: op as τ_int
#let ecast(op, t) = $#op thin #kw("as") thin #t$

/// Function pointer creation: for⟨n⟩ f⟨ℓ⃗, τ⃗⟩ (the comma is omitted when τ⃗ is empty)
#let efnptr(f, n, l, t) = {
  let empty = t == [] or (t.func() == math.equation and t.body == [])
  if empty {
    $#kw("for") chevron.l #n chevron.r thin #f chevron.l #l chevron.r$
  } else {
    $#kw("for") chevron.l #n chevron.r thin #f chevron.l #l, #t chevron.r$
  }
}

// ── Operands (op) ───────────────────────────────────────────────────────────
// op ::= ...

/// Operand metavariable
#let kop = $o p$

/// Move: move p
#let emove(p) = $#kw("move") #p$

/// Copy: copy p
#let ecopy(p) = $#kw("copy") #p$

/// Boolean literal constants
#let ktrue = kw("true")
#let kfalse = kw("false")

/// ADT constructor: C(op⃗)
#let econs(C, ops) = $#C (#ops)$

// ── Capabilities (k) ─────────────────────────────────────────────────────────
#let kimmut = $#kw("immut")$
#let knoshrderef = $#kw("no-deref-shared")$
#let kderef(l) = $#kw("deref") (#l)$
#let kderefllbc = $#kw("deref")$

// ── Modifiers ───────────────────────────────────────────────────────────────
#let mcopy = kw("copy")

// ── Predicates ──────────────────────────────────────────────────────────────
/// Copyable predicate: copyable(𝒟, Δ, τ)
#let pcopyable(dctx, delta, t) = $#box[#raw("copyable")$(#dctx, #delta, #t)$]$

/// fn_vars(𝒟, τ): the type variables of τ compared in fnptr mode
#let pfnvars(dctx, t) = $#box[#raw("fn_vars")$(#dctx, #t)$]$
/// type_vars(τ): the type variables occurring in τ
#let ptyvars(t) = $#box[#raw("type_vars")$(#t)$]$


/// Moveable predicate: moveable(𝒟, Δ, τ)
#let pmoveable(dctx, delta, t) = $#box[#raw("moveable")$(#dctx, #delta, #t)$]$

/// LLBC^alpha moveable predicate (takes the environment)
#let pamoveable(dctx, delta, omega, t) = $#box[#raw("moveable")$(#dctx, #delta, #omega, #t)$]$

/// is_shared_loan(v): v is a shared loan
#let pissharedloan(v) = $#box[#raw("is_shared_loan")$(#v)$]$

/// is_fake_mutable_loan(v): v is a fake mutable loan
#let pisfakemutloan(v) = $#box[#raw("is_fake_mutable_loan")$(#v)$]$

// ── Auxiliary functions ─────────────────────────────────────────────────────
/// Strip shared loans from a type
#let strip_shared_loans(t) = $#box[#raw("strip_shared_loans")$(#t)$]$

// ── Environment path projections ────────────────────────────────────────────
/// "dive into a loan" projection
#let ploan = $arrow.b$

/// "dive into a virtual bottom" projection
#let pbot = $arrow.b_(bot)$

#let pif = $arrow.b_(sans("if"))$

/// "dive into a type-variable wrapper" projection
#let pvar = $arrow.b_"var"$

/// "dive into a cyclic mutable borrow" projection
#let pcycle = $*_"cycle"$

/// Empty projection sequence: []
#let pempty = $bracket.l bracket.r$

/// Path concatenation operator: ⧺
#let pconcat = $plus.double$

// ── Judgement helpers ───────────────────────────────────────────────────────

/// Read path in environment: ⊢ Ω[π] = τ
#let jread(omega, path, ty) = $tack.r #omega [#path] = #ty$

/// Read path from type: ⊢ τ[Π] = τ'
#let jreadty(type, path, result) = $tack.r #type [#path] = #result$

/// Write path in environment: ⊢ Ω[π] ← τ = Ω'
#let jwrite(omega, path, ty, omega2) = $tack.r #omega [#path] arrow.l #ty = #omega2$

/// Write path in type: ⊢ τ[Π] ← τ' = τ''
#let jwritety(type, path, value, result) = $tack.r #type [#path] arrow.l #value = #result$

/// Access place: Ω ⊢ p ⇒^k τ, π
#let jplace(omega, place, k, ty, path) = $#omega tack.r #place =>^#k #ty, #path$

/// Access projection on type: ⊢ τ[P] ⇒^k τ', Π
#let jplacety(ty, projs, k, ty2, path) = $tack.r #ty [#projs] =>^#k #ty2, #path$

/// Access place under a lifetime context: Γ, Ω ⊢ p ⇒^k τ, π
#let jplaceg(gamma, omega, place, k, ty, path) = $#gamma, #omega tack.r #place =>^#k #ty, #path$

/// Access projection on type under a lifetime context: Γ ⊢ τ[P] ⇒^k τ', Π
#let jplacetyg(gamma, ty, projs, k, ty2, path) = $#gamma tack.r #ty [#projs] =>^#k #ty2, #path$

/// Evaluate operand/rvalue: Δ, Γ, Ω ⊢ e ⇓ τ, Ω'
#let jeval(dctx, delta, gamma, omega, e, ty, omega2) = $#dctx, #delta, #gamma, #omega tack.r #e arrow.b.double #ty, #omega2$

/// Aborting rvalue evaluation: Δ, Γ, Ω ⊢ rv ⇓ abort
#let jevalabort(dctx, delta, gamma, omega, e) = $#dctx, #delta, #gamma, #omega tack.r #e arrow.b.double #oabort$

/// BC forgettable judgement: 𝒟, Δ, Γ, Α ⊢_inside τ ≤ ⊥.
#let jforgetbc(dctx, delta, gamma, alpha, inside, ty) = $#dctx, #delta, #gamma, #alpha tack.r_#inside #ty <= bot$
/// LLBCα forgettable judgement: 𝒟, Δ, Γ, Α ⊢_inside v ≤ ⊥.
#let jforgetv(dctx, delta, gamma, alpha, inside, value) = $#dctx, #delta, #gamma, #alpha tack.r_#inside #value <= bot$
#let poverwritable(o, v) = $#kw("overwritable") (#o, #v)$

/// Reorganization judgement: 𝒟, Δ ⊢ Γ, Ω ⤳ Γ', Ω'
#let jreorg(dctx, delta, gamma, omega, gamma2, omega2) = $#dctx, #delta tack.r #gamma, #omega arrow.r.triple #gamma2, #omega2$

/// Apply a lifetime substitution.
#let lsubst(sigma, value) = $#sigma \(#value\)$

/// Compatibility judgement: 𝒟 ⊢ τ₀ ∼ τ₁
#let jcompat(dctx, t0, t1) = $#dctx tack.r #t0 ~ #t1$

/// Copy judgement: 𝒟, Δ ⊢ copy(τ) = τ'
#let jcopy(..args) = {
  let a = args.pos()
  let ctx = a.slice(0, a.len() - 2).join($, $)
  $#ctx tack.r #kw("copy") (#a.at(-2)) = #a.at(-1)$
}

// ── Auxiliary predicates (reorganization) ───────────────────────────────────

/// not_inside_shared_borrow(Ω, π): the type at π is not inside a shared borrow
#let pnot_inside_shared(omega, path) = $#box[#raw("not_inside_shared")$(#omega, #path)$]$

/// no_borrow_for(Ω, α): no borrow for lifetime α exists in Ω
#let pno_borrow_for(omega, l) = $#box[#raw("no_borrow_for")$(#omega, #l)$]$

/// alpha_not_in(α, Γ): α does not appear in Γ at all
#let palpha_not_in(l, gamma) = $#l in.not #gamma$

/// no_constraint_for(α, Γ): no constraint about α in Γ
#let pno_constraint(l, gamma) = $#box[#raw("no_constraint")$(#l, #gamma)$]$

/// adt_lft_pending(Γ, α⃗?): at least one of the lifetime arguments an ADT is applied
/// to is dead. Selects whole-ADT forgettability versus recursive type-argument
/// endability.
#let padtlftpending(gamma, l) = $#box[#raw("adt_lft_pending")$(#gamma, #l)$]$

/// adt_lft_forgettable(𝒟, Γ, T⟨α⃗?⟩): the ambient lifetime context entails every
/// lifetime constraint declared by T, at the instantiated lifetime arguments.
#let padtlftforgettable(dctx, gamma, adt, l) = $#box[#raw("adt_lft_forgettable")$(#dctx, #gamma, #adt, #l)$]$

/// no_outlive_frozen(Γ, A): killing the seeds A leaves every frozen lifetime live
#let pnooutlivefrozen(gamma, a) = $#box[#raw("no_outlive_frozen")$(#gamma, #a)$]$

/// well_formed(𝒟, Δ, τ): mutable-borrow promises and currents are recursively
/// compatible, ADTs and constructors have their declared layout, and every type
/// variable is bound by Δ
#let pwellformed(dctx, dvarctx, x) = $#box[#raw("well_formed")$(#dctx, #dvarctx, #x)$]$
#let pwfvarlft(td, a, q) = $#box[#raw("lft_variance")$(#td, #a, #q)$]$

/// endable(𝒟, Δ, Γ, Ω): every borrow dead in Γ can be ended
#let pendable(dctx, delta, gamma, omega) = $#box[#raw("endable")$(#dctx, #delta, #gamma, #omega)$]$

/// strong_endable(𝒟, Δ, Γ, τ): strong endability
#let pstrongendable(dctx, delta, gamma, ty) = $#box[#raw("strong_endable")$(#dctx, #delta, #gamma, #ty)$]$

/// has_dead_borrow(𝒟, Γ, τ): τ may use a lifetime dead in Γ through a borrow or an
/// ADT lifetime argument, or a dead lifetime in a function pointer or in a Call ADT argument
#let phasdeadborrow(dctx, gamma, ty) = $#box[#raw("has_dead_borrow")$(#dctx, #gamma, #ty)$]$

/// strong_endable(𝒟, Δ, Γ, Ω): pointwise strong endability
#let pstrongendableenv(dctx, delta, gamma, omega) = $#box[#raw("strong_endable")$(#dctx, #delta, #gamma, #omega)$]$

/// dead(A): lifetime-ending marker for the concrete seed set A
#let ldeadset(a) = $#ldead($#a$)$

/// 𝒟, Γ ⊢ x ≃ x': end lifetimes dead in the supplied target context Γ.
/// 𝒟 is needed by the Bottom and Cons rules, which may replace an
/// annotation by any compatible type.
#let jend(dctx, gamma, x, x2) = $#dctx, #gamma tack.r #x tilde.eq #x2$
#let jstrongend(dctx, delta, gamma, x, x2) = $#dctx, #delta, #gamma tack.r #x tilde.eq_"s" #x2$

/// Subtyping on environments: 𝒟, Δ, Γ ⊢ Ω ≤ Ω'
#let jsubenv(dctx, delta, gamma, omega, omega2) = $#dctx, #delta, #gamma tack.r #omega <= #omega2$

/// Auxiliary environment-subtyping function carrying the ambient loan set:
/// sub_env(𝒟, Δ, Γ, Λ, Ω, Ω')
#let psubenvaux(dctx, delta, gamma, lambda, omega, omega2) = $#box[#raw("sub_env")$(#dctx, #delta, #gamma, #lambda, #omega, #omega2)$]$

// ── Lean-generated document compatibility ──────────────────────────────────
#let nil = $bracket.l bracket.r$

#let tlit(l) = $#l$

/// Current-frame conversion from LLBCα to BC.
#let tobc(value, sigma: none) = {
  if sigma == none {
    $#value.#kw("toBC")$
  } else {
    $#value.#kw("toBC")_#sigma$
  }
}
#let tobcWithSymbols(sigma, value) = tobc(value, sigma: sigma)
/// sharedCore(v): the BC shared view of an LLBCα value built from initial
/// lifetimes and pinned initial views
#let psharedcore(v) = $#kw("sharedCore") (#v)$

/// Indexed view update: 𝒟, Δ, Γ, Α, Λ ⊢ v ⟨P⟩ ← τ_n ⇒ v'
#let jupdateview(dctx, delta, gamma, alpha, lambda, v, projs, tn, v2) = $#dctx, #delta, #gamma, #alpha, #lambda tack.r #v chevron.l #projs chevron.r arrow.l #tn arrow.r.double #v2$

/// View update at a place: 𝒟, Δ, Γ, Ω ⊢ p ← τ_n ⇒ Ω'
#let jupdateviewp(dctx, delta, gamma, omega, p, tn, omega2) = $#dctx, #delta, #gamma, #omega tack.r #p arrow.l #tn arrow.r.double #omega2$

/// LLBCα environment refinement and its reflexive-transitive closure.
#let jrefine(dctx, delta, gamma, omega, omega2) = $#dctx, #delta, #gamma tack.r #omega arrow.r.double_"refine" #omega2$
#let jrefinestar(dctx, delta, gamma, omega, omega2) = $#dctx, #delta, #gamma tack.r #omega arrow.r.double_"refine"^* #omega2$

#let prawcyclicrepr(dctx, v, v2) = $#dctx tack.r #v approx #v2$

/// Internal checked judgements are not the reference's permissive rules.
#let jcheckedrefine(dctx, delta, gamma, omega, omega2) = $#kw("checked") thin #jrefine(dctx, delta, gamma, omega, omega2)$
#let jcheckedrefinestar(dctx, delta, gamma, omega, omega2) = $#kw("checked") thin #jrefinestar(dctx, delta, gamma, omega, omega2)$
#let jcheckedupdateview(dctx, delta, gamma, alpha, lambda, v, projs, tn, v2) = $#kw("checked") thin #jupdateview(dctx, delta, gamma, alpha, lambda, v, projs, tn, v2)$
#let jcheckedupdateviewp(dctx, delta, gamma, omega, p, tn, omega2) = $#kw("checked") thin #jupdateviewp(dctx, delta, gamma, omega, p, tn, omega2)$

/// Common complete-binding check; all borrow contracts refer to source omega.
#let pcheckbinding(dctx, delta, gamma, omega, i, v) = $#kw("check_binding") (#dctx, #delta, #gamma, #omega, #i, #v)$

/// W, M and Q use the contexts fixed in their canonical definitions.
#let plocalwf(dctx, delta, gamma, alpha, value, allow-dead) = $W_(#gamma, #alpha, #allow-dead)(#value)$
#let pmutborrowlinked(dctx, delta, gamma, omega, value) = $M_(#omega)(#value)$
#let psharedborrowlinked(dctx, delta, gamma, omega, value) = $Q_(#omega)(#value)$
#let pcurrentviewspine(gamma, value, pi, target) = $R_(#gamma)(#value, #pi, #target)$

/// Structural cyclic representation and its shape-preserving list/option lifts.
#let pcyclicrepr(dctx, delta, gamma, value, target) = $#kw("cyclic_repr") (#dctx, #delta, #gamma, #value, #target)$
#let pcyclicreprlist(dctx, delta, gamma, values, targets) = $C_("list", #dctx, #delta, #gamma)(#values, #targets)$
#let pcyclicrepropt(dctx, delta, gamma, value, target) = $C_("opt", #dctx, #delta, #gamma)(#value, #target)$
/// Cyclic-pair typing inside one complete target binding, with no source lookup.
#let pcyclicpairs(dctx, delta, gamma, value) = $#kw("cyclic_pairs") (#dctx, #delta, #gamma, #value)$

/// is_literal_type(τ): τ is one of the literal types
#let pislit(t) = $#box[#raw("is_literal_type")] thin (#t)$

#let vtype(v) = $#kw("type")\(#v\)$

#let ttuple(ts) = $\(#ts\)$

#let avlit(value, ..rest) = {
  let args = rest.pos()
  assert(args.len() <= 1, message: "avlit expects a literal or a tag and payload")
  if args.len() == 0 {
    $#value$
  } else {
    $#kw("Lit") thin #value thin #args.at(0)$
  }
}

#let lvbool(b) = $#b$

#let lvu32(n) = $#n$

#let lvi32(n) = $#n$

#let avml(vis, l, a0, a, t_f, ts) = $#kw("ML") thin #vis thin #l thin #a0 thin #a thin #t_f thin #ts$

#let avvml(a0, a, v, t_f, ts) = $#kw("VML") thin #a0 thin #a thin #v thin #t_f thin #ts$

#let psubtype_sequence(dctx, delta, gamma, alpha, tau, taus) = $#kw("subtypeSequence") (#dctx, #delta, #gamma, #alpha, #tau, #taus)$

#let psubtyped_val_sequence(dctx, delta, gamma, alpha, lambda, v, taus, vf) = $#kw("subtypedValSequence") (#dctx, #delta, #gamma, #alpha, #lambda, #v, #taus, #vf)$

#let platest(tau, taus) = $(#tau :: #taus).#kw("last")$

#let pprefix(taus, taus2) = $#taus #kw("prefixOf") #taus2$

#let avfml(a, v) = $#kw("FML") thin #a thin #v$

#let avmb(l, a0, a, tp0, tp, ..rest) = {
  if rest.pos().len() == 0 {
    $#kw("MB") #l thin #a0 thin #tp0 thin (#a | #tp)$
  } else {
    let vc = rest.pos().at(0)
    $#kw("MB") #l thin #a0 thin #a thin #tp0 thin (#tp | #vc)$
  }
}

// DMB α τ_(p,0) τ_p τ_(c,0) τ_c v^?
#let avdmb(a, tp0, tp, tc0, tc, v) = $#kw("DMB") thin #a thin #tp0 thin #tc0 thin \(#tp | #tc\) thin #v$

#let avcml(vis, l, aa, a, t_f, ts) = $#kw("CML") thin #vis thin #l thin #aa thin #a thin #t_f thin #ts$

// CMB ℓ Α_c α τ_(p,0) τ_p τ_(c,0) τ_c v_c
#let avcmb(l, aa, a, tp0, tp, tc0, tc, vc) = $#kw("CMB") thin #l thin #aa thin #a thin #tp0 thin #tc0 thin \(#tp | #tc\) thin #vc$

// PMB ℓ α_0 β^? τ_(p,0) τ_p τ_c v_c
#let avpmb(l, a0, b, tp0, tp, tc, vc) = $#kw("PMB") thin #l thin #a0 thin #b thin #tp0 thin \(#tp | #tc\) thin #vc$

#let avrl(res, l, a0, a, tp, vc, vis, b0, b, tf, ts) = $#kw("RL") thin #res thin #l thin (#a0, #a) thin (#tp | #vc) thin #vis thin (#b0, #b) thin #tf thin #ts$

#let avrb(res, l, a0, a, tp, ts, b0, b, tf0, tf) = $#kw("RB") thin #res thin #l thin (#a0, #a) thin #tp thin #ts thin (#b0, #b) thin #tf0 thin #tf$

#let avarl(a, tp, tc, b, tf, v) = $#kw("ARL") thin #a thin (#tp | #tc) thin #b thin #tf thin #v$

#let avarb(a, tp, b, tf, v) = $#kw("ARB") thin #a thin #tp thin #b thin #tf thin #v$

#let avcrl(vis, l, aa, b0, b, tf, ts, vc) = $#kw("CRL") thin #vis thin #l thin #aa thin (#b0, #b) thin #tf thin #ts thin #vc$

#let avcrb(l, aa, b0, b, tf0, tf, tp, ts) = $#kw("CRB") thin #l thin #aa thin (#b0, #b) thin #tf0 thin #tf thin #tp thin #ts$

#let avsl(vis, l, a, v) = $#kw("SL") thin #vis thin #l thin #a thin #v$

#let avsb(l, a0, t0, ..rest) = {
  if rest.pos().len() == 0 {
    $#kw("SB") #l thin #a0 thin #t0$
  } else {
    let a = rest.pos().at(0)
    let tc = rest.pos().at(1)
    $#kw("SB") #l thin #a0 thin #t0 thin #a thin #tc$
  }
}

// DSB α τ_0 τ v^?
#let avdsb(a, t0, t, v) = $#kw("DSB") thin #a thin #t0 thin #t thin #v$

/// Adt T n cons α⃗?? τ⃗ υ⃗ η⃗ ζ? φ (η⃗: hidden list, ζ?: fold anchor, φ: folded at forget time)
#let avadt(adt, n, cons, l, t, vs, hs, k, f) = $#kw("Adt") thin #adt thin #n thin #cons thin #l thin #t thin #vs thin #hs thin #k thin #f$
/// LLBCα value fold: 𝒟, Δ, Γ ⊢_ζ? v ↝^fold_γ⃗ v'
#let jfoldv(dctx, delta, g, k, gs, a, b) = $#dctx, #delta, #g tack.r_#k #a arrow.r.squiggly^#kw("fold")_#gs #b$
/// Hidden lifetimes of a value or an environment: hidden(x)
#let phidden(x) = $#box[#raw("hidden")$(#x)$]$
/// Renaming of the lifetimes of an LLBCα environment or value outside layout annotations: ρ · Ω
#let prename(r, x) = $#r dot #x$
/// The renaming {η⃗ ↦ γ⃗} of the lifetimes η⃗ to γ⃗
#let prenamemap(es, gs) = ${#es |-> #gs}$
/// Well-formed hidden lifetimes: hidden_wf(Γ, Ω)
#let phiddenwf(g, o) = $#box[#raw("hidden_wf")$(#g, #o)$]$
/// Well-formedness of upward hidden constraints: up_wf(Γ, Ω)
#let pupwf(g, o) = $#box[#raw("up_wf")$(#g, #o)$]$
/// Upward hidden constraints of an LLBCα environment: Ω.up
#let eup(o) = $#o.#kw("up")$
/// Replace the upward hidden constraints of an LLBCα environment: Ω[up := U]
#let ewithup(o, u) = $#o [#kw("up") := #u]$
#let panchorshidden(v) = $#box[#raw("anchors_hidden")$(#v)$]$
#let pvacollapse(r, g, o) = $#box[#raw("va_collapse")$(#r, #g, #o)$]$
#let panchors(x) = $#box[#raw("anchors")$(#x)$]$
#let preach(o, z) = $#box[#raw("reach")]_(#o) (#z)$
#let pprot(g, o) = $#box[#raw("prot")$(#g, #o)$]$
#let pfrz(g, o) = $#box[#raw("frz")$(#g, #o)$]$
#let pchain(o, a) = $#box[#raw("chain")]_(#o) (#a)$
#let panchorsacyclic(o) = $#box[#raw("anchors_acyclic")$(#o)$]$
/// Dead mutable borrows of named bindings and held values have their give-back typing in every
/// weakening that makes them endable: dead_forms(𝒟, Δ, Γ, H, Ω)
#let pdeadforms(d, delta, g, h, o) = $#box[#raw("dead_forms")$(#d, #delta, #g, #h, #o)$]$
/// Dead mutable borrows of persistent anonymous bindings: dead_forms_anon(𝒟, Δ, Γ, H, Ω)
#let pdeadformsanon(d, delta, g, h, o) = $#box[#raw("dead_forms_anon")$(#d, #delta, #g, #h, #o)$]$
/// Dead mutable borrows outside the current frame: dead_forms_outer(𝒟, Δ, Γ, Ω)
#let pdeadformsouter(d, delta, g, o) = $#box[#raw("dead_forms_outer")$(#d, #delta, #g, #o)$]$
/// Outer non-visible mutable borrows with a hidden, protected, non-frozen-reached
/// initial lifetime or current view lifetime: outer_prot_forms(𝒟, Δ, Γ, Ω)
#let pouterprotforms(d, delta, g, o) = $#box[#raw("outer_prot_forms")$(#d, #delta, #g, #o)$]$
/// Dead mutable borrows lacking their give-back typing: unfit_frozen(𝒟, Δ, Γ, Ω)
#let punfitfrozen(d, delta, g, o) = $#box[#raw("unfit_frozen")$(#d, #delta, #g, #o)$]$
/// Dead mutable borrows in pinned or cyclic mutable-borrow contents: pinned_dead_forms(𝒟, Δ, Γ, Ω)
#let ppinneddeadforms(d, delta, g, o) = $#box[#raw("pinned_dead_forms")$(#d, #delta, #g, #o)$]$
/// Fold anchors below the live pinned mutable borrows are dead: pmb_anchors_hidden(Γ, Ω)
#let ppmbanchorshidden(g, o) = $#box[#raw("pmb_anchors_hidden")$(#g, #o)$]$
/// Forget-MutableBorrow folds hide a lifetime: phi_fold_exists(Ω)
#let pphifoldexists(o) = $#box[#raw("phi_fold_exists")$(#o)$]$
#let lhext(g, o) = $#g^(#o)$
/// Fold anchors dead in Γ during lifetime ending: anchors_dead(Γ, v)
#let panchorsdead(g, v) = $#box[#raw("anchors_dead")$(#g, #v)$]$
/// Fold anchors in container contents dead with the container: anchors_contained(Γ, v)
#let panchorscontained(g, v) = $#box[#raw("anchors_contained")$(#g, #v)$]$
/// hidden_wf during Reorg-EndLifetimes: hidden_wf_end(Γ, Α, Ω)
#let phiddenwfend(g, a, o) = $#box[#raw("hidden_wf_end")$(#g, #a, #o)$]$
/// Initial lifetimes of the borrows and loans that BC sees: init_lfts(v)
#let pinitlfts(v) = $#box[#raw("init_lfts")$(#v)$]$
#let pvariantsvalid(g, v) = $#g tack.r #box[#raw("valid_variants")$(#v)$]$
/// The hidden initial lifetimes that BC sees are protected: hidden_pinned(Γ, Ω)
#let phiddenpinned(g, o) = $#box[#raw("hidden_pinned")$(#g, #o)$]$
/// Links of the pinned mutable borrows: pinned_links(𝒟, Δ, Γ, Ω)
#let ppinnedlinks(d, dl, g, o) = $#box[#raw("pinned_links")$(#d, #dl, #g, #o)$]$
/// Kill-steps of the borrows in contents that BC cannot update: frozen_kill_steps(𝒟, Δ, Γ, Ω)
#let pfrozenkillsteps(d, dl, g, o) = $#box[#raw("frozen_kill_steps")$(#d, #dl, #g, #o)$]$
/// Kill-steps at the other views of a hidden unprotected initial lifetime: fks_view_hid(𝒟, Δ, Γ, Ω)
#let pfksviewhid(d, dl, g, o) = $#box[#raw("fks_view_hid")$(#d, #dl, #g, #o)$]$
#let pvarfrozen(g, o) = $#box[#raw("var_frozen")$(#g, #o)$]$
/// Hard initial lifetimes of a node: hard_lfts(v)
#let phardlfts(v) = $#box[#raw("hard_lfts")$(#v)$]$
/// Forgettable covers of the revealed lifetimes in outer contents: outer_revealed_covered(𝒟, Δ, Γ, Ω)
#let pouterrevealed(d, dl, g, o) = $#box[#raw("outer_revealed_covered")$(#d, #dl, #g, #o)$]$
/// Value-guided structural walk of an anchor's type, through type-level loans iff l: struct_at(𝒟, l, v, τ, P, τ')
#let pstructatd(d, l, v, t, p, u) = $#box[#raw("struct_at")$(#d, #l, #v, #t, #p, #u)$]$
/// A path below a ⊥ of an anchor's typing: below_bot(𝒟, v, P)
#let pbelowbot(d, v, p) = $#box[#raw("below_bot")$(#d, #v, #p)$]$
/// The promise of a mutable borrow covers a path of its content: promise_covers(𝒟, w, τ_p, X)
#let ppromisecovers(d, w, t, x) = $#box[#raw("promise_covers")$(#d, #w, #t, #x)$]$
/// A path of a value passes a hiding shape of its BC view in a context: hid_below(𝒟, Γ, v, P)
#let phidbelow(d, g, v, p) = $#box[#raw("hid_below")$(#d, #g, #v, #p)$]$
/// Subject borrows have their landing subjects promise-landed (outer frames), or promise-landed or below a hiding shape (current frame): promise_landed(𝒟, Γ, Ω)
#let ppromiselanded(d, g, o) = $#box[#raw("promise_landed")$(#d, #g, #o)$]$
/// A mutable borrow wrap-crossable from a folded value above it: wrap_crossable(𝒟, v, S)
#let pwrapcross(d, v, s) = $#box[#raw("wrap_crossable")$(#d, #v, #s)$]$
/// P3-X, the exposed tracked borrows of the caller frames are not wrap-crossable: tracked_uncrossable_x(𝒟, L, Φ, Ω)
#let ptrackedx(d, l, f, o) = $#box[#raw("tracked_uncrossable_x")$(#d, #l, #f, #o)$]$
/// The held twin of promise_landed: held_promise_landed(𝒟, H, Ω_H)
#let pheldpromise(d, h, o) = $#box[#raw("held_promise_landed")$(#d, #h, #o)$]$
/// Hidden and unfrozen outer mutable loans are landed; hidden current-frame ones are landed or below a hiding shape: loans_landed(𝒟, Γ, Ω)
#let ploanslanded(d, g, o) = $#box[#raw("loans_landed")$(#d, #g, #o)$]$
/// The hidden loans of the held values are landed or below a hiding shape: held_loans_landed(𝒟, H, Ω_H)
#let pheldlanded(d, h, o) = $#box[#raw("held_loans_landed")$(#d, #h, #o)$]$

/// LLBCα set of variants: Variants T n ⟨τ⃗⟩ υ⃗ V (actual constructor C_n with field
/// values υ⃗; V gives the field types of the other variants of the set)
#let avvariants(adt, n, t, vs, V) = $#kw("Variants") thin #adt thin #n thin #t thin #vs thin #V$

#let avbox(v) = $#kw("Box") #v$

#let avliteral(transparent, v, symbol: none) = {
  let tag = if symbol == none { $#kw("none")$ } else { symbol }
  avlit(tag, $(#transparent, #v)$)
}
// if s : b (v, τ_(i,0), τ)
#let avite(s, b, v, ti0, t) = $sans("if") thin #s : #b thin (#v, #ti0, #t)$

#let avcons(v) = $#kw("Cons") (#v)$

#let avbot(v, t) = $bot\(#v, #t\)$

/// LLBCα function pointer: FnPtr f ⟨τ⃗⟩ (τ_fn,0, τ_fn) (with its pinned initial
/// visible type τ_fn,0 and its visible type τ_fn)
#let avfnptr(f, t, tau, tau0) = $#kw("FnPtr") thin #f thin chevron.l #t chevron.r thin (#tau0, #tau)$

#let avvar(a, v) = $#kw("Var") thin #a thin #v$


#let javsubtype(dctx, g, loans, ..args) = {
  let values = args.pos()
  if values.len() == 0 {
    $#kw("Subtype") (#dctx, #g, #loans)$
  } else {
    let v = values.at(0)
    let v2 = values.at(1)
    $#dctx, #g, #loans tack.r #v <= #v2$
  }
}

#let loansOf(v) = $#kw("loans_of") \(#v\)$
#let boxesOf(v) = $#kw("boxes_of") \(#v\)$

/// No non-empty runtime lifetime is dead in the supplied target context Γ.
#let pnolft(gamma, x) = $#kw("no_lifetime_for") (#gamma, #x)$

/// every cyclic borrow/loan pair has been dissolved
#let pclosedcycles(x) = $#kw("closed_cycles") (#x)$

#let fsetunion(a, b) = $#a union #b$
#let fsetsingleton(x) = ${#x}$

#let fsetinsert(x, s) = $#s union {#x}$

#let jplaceval(g, o, pi, ty, projs, k, ty2, path) = $#g, #o, #pi tack.r #ty [#projs] =>^#k #ty2, #path$

#let jouterloans(g, o, a, pi, v, projs, a2, pi2) = $#g, #o, #a, #pi tack.r #v [#projs] arrow.b.double #a2, #pi2$

// ── LLBCα stack frames ──────────────────────────────────────────────────────

/// The stack-frame delimiter of an LLBCα environment
#let eframe = kw("Frame")

/// A binding element of an LLBCα environment: b ↦ v
#let ebinding(b, v) = $#b |-> #v$

/// Push a frame on an LLBCα environment
#let epushframe(o) = $#kw("Frame"), #o$

/// Ω.popFrame: anonymize the bindings of the current frame, then pop it
#let epopframe(o) = $#o.#kw("popFrame")$

/// Ω_c, Frame, Ω: push the callee frame Ω_c on Ω
#let epushcallframe(oc, o) = $#oc, #kw("Frame"), #o$

/// Ω.bindings: the bindings of an LLBCα environment, frames dropped
#let ebindings(o) = $#o.#kw("bindings")$

/// Ω_cur: the part of an LLBCα environment before its first frame
#let ecurframe(o) = $#o.#kw("currentFrame")$

/// Ω_out: the part of an LLBCα environment after its first frame
#let eoutframes(o) = $#math.attach(o, br: kw("out"))$

/// frozen_lifetimes(Γ, x): every lifetime of x is empty or frozen in Γ
#let pfrozenlfts(g, x) = $#box[#raw("frozen_lifetimes")$(#g, #x)$]$

/// frozen_lifetimes(Γ, X, x): every lifetime of x is empty, frozen in Γ, or in X
#let pfrozenlftsh(g, xs, x) = $#box[#raw("frozen_lifetimes")$(#g, #xs, #x)$]$

/// outer_frozen(Γ, Ω): the framing invariant
#let pouterfrozen(g, o) = $#box[#raw("outer_frozen")$(#g, #o)$]$

/// outer_anchor(Γ, Ω): the continuation of outer_frozen through the fake loan of a visible
/// activated reserved loan of an outer frame
#let pouteranchor(g, o) = $#box[#raw("outer_anchor")$(#g, #o)$]$

/// mem(Γ, Ω): the member lifetimes, (Γ.live ∪ prot(Γ, Ω)) \ (Γ.frozen ∪ frz(Γ, Ω))
#let pmemlfts(g, o) = $#box[#raw("mem")$(#g, #o)$]$

/// outer_unexposed(𝒟, Γ, Ω): the continuation of outer_frozen into the folded values of the
/// frames below the current one (no exposed MB of an outer binding carries a member lifetime)
#let pouterunexposed(d, g, o) = $#box[#raw("outer_unexposed")$(#d, #g, #o)$]$

/// outer_nf_syn(Γ, Ω): in the frames below the current one, a landing subject of a non-frozen
/// lifetime is off the folded spine, in activated content or inside a fold hiding it (no ⊥ disjunct)
#let pouternfsyn(g, o) = $#box[#raw("outer_nf_syn")$(#g, #o)$]$

/// outer_mb_syn(Γ, Ω): in the frames below the current one, a mutable borrow whose initial
/// or current view lifetime is neither frozen nor frozen-reached is off the folded spine or
/// inside a fold hiding its chain (the borrow twin of outer_nf_syn)
#let poutermbsyn(g, o) = $#box[#raw("outer_mb_syn")$(#g, #o)$]$

/// rb_hidden_eq(Ω): every reserved borrow of Ω (any binding, any frame, any path) whose initial
/// borrow lifetime β₀ is hidden has α₀ = β₀
#let prbhiddeneq(o) = $#box[#raw("rb_hidden_eq")$(#o)$]$

/// peel(v): v with every shared-loan and conditional layer removed, at every position
#let ppeel(v) = $#box[#raw("peel")$(#v)$]$

#let efresh(o, l) = $#l in.not #o$

#let epushanon(o, v) = $#kw("_") ↦ #v, #o$

#let econsanon(v, o) = $#kw("_") ↦ #v, #o$

#let pfresh(g, a) = $#a in.not #g$

#let laddlive(g, a) = $#g union {#a}$

#let laddconstraint(g, c) = $#g union {#c}$

#let lremoveconstraint(g, c) = $#g without {#c}$

#let lkillset(g, a) = lkill(g, a)
#let lend(g, a) = lkill(g, a)

#let pnosurvivingouter(a, o) = $#kw("no_surviving_outer")\(#a, #o\)$

#let pretgtfixed(g, a_s, a, gamma) = $#kw("retarget_fixed_lft")\(#g, #a_s, #a, #gamma\)$
#let pnone = $#kw("none")$
#let psome(v) = $#kw("some") (#v)$

#let vcur(l) = $#box[#raw("cur")$(#l)$]$

#let vty(v, t) = $#v : #t$

#let strip_shared_loans_v(v) = $#box[#raw("strip_shared_loans")$(#v)$]$

#let vboolneg(v) = $#box[#raw("bool_neg")$(#v)$]$

/// Wrapping arithmetic and comparison on literals: arith(⊙, l, l'), cmp(⊙, l, l')
#let varith(o, v1, v2) = $#box[#raw("arith")$(#o, #v1, #v2)$]$
#let vcmp(o, v1, v2) = $#box[#raw("cmp")$(#o, #v1, #v2)$]$
/// Division by zero or signed overflow: arith_abort(⊙, l, l')
#let varithabort(o, v1, v2) = $#box[#raw("arith_abort")$(#o, #v1, #v2)$]$
/// Bitwise operations, integer not/negation, shifts and casts on literals
#let vbit(o, v1, v2) = $#box[#raw("bit")$(#o, #v1, #v2)$]$
#let vintnot(v) = $#box[#raw("not")$(#v)$]$
#let vneg(v) = $#box[#raw("neg")$(#v)$]$
#let vshift(o, v1, v2) = $#box[#raw("shift")$(#o, #v1, #v2)$]$
#let vcast(t, v) = $#box[#raw("cast")$(#t, #v)$]$

#let kshared = $\&$

#let pderef = $*$

#let pfield(i) = $.#i$

/// Constructor field projection: T.C_n.f
#let pconsfield(adt, n, f) = $#dcons(adt, n).#f$

#let omove(p) = $#kw("move") thin #p$

#let ocopy(p) = $#kw("copy") thin #p$

#let olit(v) = $#v$

#let otuple(ops) = $\(#ops\)$

/// A constructor operand: T.C_n<t>(ops)
#let ocons(adt, n, t, ops) = $#dcons(adt, n) chevron.l #t chevron.r \(#ops\)$

#let rop(o) = $#o$

#let rmutbrw(p) = $\& #kw("mut") thin #p$

#let rshrbrw(p) = $\& #p$

#let rbinop(o, a, b) = $#a thin #o thin #b$

#let runop(o, a) = $#o #a$

#let rnew(o) = $#kw("new") thin #o$

#let badd = $+$

#let bsub = $-$

#let bmul = $*$

#let bdiv = $\/$

#let brem = $\%$

#let blt = $<$

#let ble = $<=$

#let bgt = $>$

#let bge = $>=$

#let beq = $==$

#let bne = $!=$

/// Bitwise and shift operators
#let band = kw("&")

#let bor = kw("|")

#let bxor = kw("^")

#let bshl = kw("<<")

#let bshr = kw(">>")

#let uneg = $!$

#let sassign(p, rv) = $#p := #rv$

#let lkillopt(g, a) = lkill(g, a)

#let elookup(o, i) = $#o\[#i\]$

#let eupdate(o, i, t) = $#o [#i arrow.l #t]$

#let efindpos(o, x) = $#kw("pos")\(#o, #x\)$

/// pos(Ω_cur, x): resolve a variable name in the current frame only
#let ecurfindpos(o, x) = $#kw("pos")\(#ecurframe($#o$), #x\)$

#let tpath(pos, projs) = $\(#pos, #projs\)$

#let lconstr(a, b) = $#a <= #b$

#let vmoveable(dctx, delta, t) = $#kw("moveable")\(#dctx, #delta, #t\)$

#let vcopyable(delta, t) = $#kw("copyable")\(#delta, #t\)$

#let jenvread(o, path, v) = $tack.r #o\[#path\] = #v$

#let jenvwrite(o, path, ty, o2) = $tack.r #o\[#path\] arrow.l #ty = #o2$

#let jsubtype(dctx, delta, g, alpha, a, b) = $#dctx, #delta, #g, #alpha tack.r #a <= #b$
#let jequiv(dctx, delta, g, a, b) = $#dctx, #delta, #g tack.r #a tequiv #b$

#let lltrue = kw("true")

#let llfalse = kw("false")

#let jcopyable(delta, t) = $#delta tack.r #kw("copyable")\(#t\)$

/// LLBCα copy judgement: 𝒟, Δ, Γ ⊢ copy(v) = v'.
#let jacopy(dctx, delta, gamma, v, v2) = {
  $#dctx, #delta, #gamma tack.r #kw("copy") (#v) = #v2$
}

#let jshared_type(dctx, delta, gamma, v_or_omega, tau_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#dctx, #delta, #gamma tack.r #v_or_omega ssubtype #tau_or_v$
  } else {
    let tau = rest.pos().at(0)
    $#dctx, #delta, #gamma, #v_or_omega tack.r #tau_or_v ssubtype #tau$
  }
}

#let jsubv(dctx, delta, gamma, alpha, lambda_or_omega, v_or_lambda, v2_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#dctx, #delta, #gamma, #alpha, #lambda_or_omega tack.r #v_or_lambda <= #v2_or_v$
  } else {
    let v2 = rest.pos().at(0)
    $#dctx, #delta, #gamma, #alpha, #lambda_or_omega, #v_or_lambda tack.r #v2_or_v <= #v2$
  }
}

/// (Sub-)typing of an LLBCα value as a BC type: 𝒟, Δ, Γ, Α ⊢ v ≤ τ.
#let phas_type(dctx, delta, gamma, alpha, v, tau) = $#dctx, #delta, #gamma, #alpha tack.r #v subtype #tau$

#let pending_has_type(dctx, delta, gamma, alpha, v, tau) = $#kw("EndingHasType")\(#dctx, #delta, #gamma, #alpha, #v, #tau\)$

/// Enlarging the sets stored in cyclic values: Γ ⊢ Ω ≈_cyclic Ω'
#let jenlargecyc(gamma, omega, omega2) = $#gamma tack.r #omega approx_#kw("cyclic") #omega2$

/// Runtime cleanup checks all premises in the supplied target context Γ.
#let jreorgend(dctx, delta, gamma, omega, omega2) = $#dctx, #delta, #gamma tack.r #omega arrow.r.triple_#kw("end") #omega2$

#let pendablev(dctx, delta, gamma, v) = $#box[#raw("endable")] thin (#dctx, #delta, #gamma, #v)$

#let pendableenv(dctx, delta, gamma, omega) = $#box[#raw("endable")] thin (#dctx, #delta, #gamma, #omega)$

/// endable_source(𝒟, Δ, Γ, Α, τ): τ has an endable, forgettable or instantiated forgettable BC supertype
#let pendablesource(dctx, delta, gamma, alpha, tau) = $#box[#raw("endable_source")] thin (#dctx, #delta, #gamma, #alpha, #tau)$

/// inst_forgettable(𝒟, Δ, Γ, τ): τ instantiates a type forgettable in a type declaration
#let pinstforgettable(dctx, delta, gamma, tau) = $#box[#raw("inst_forgettable")] thin (#dctx, #delta, #gamma, #tau)$

/// endable_dying(𝒟, Δ, Γ, Α, v): every borrow of v that dies in Γ can give back
#let pendabledying(dctx, delta, gamma, alpha, v) = $#box[#raw("endable_dying")] thin (#dctx, #delta, #gamma, #alpha, #v)$

/// endable_dying(𝒟, Δ, Γ, Ω): lifted to environments
#let pendabledyingenv(dctx, delta, gamma, omega) = $#box[#raw("endable_dying")] thin (#dctx, #delta, #gamma, #omega)$


/// The value contains only concrete, non-optional frozen lifetimes.
#let pvaluefrozen(gamma, value) = $#box[#raw("frozen_value")] thin (#gamma, #value)$

/// Every inspected lifetime of a BC type is frozen: frozen_type(Γ, τ)
#let ptypefrozen(gamma, t) = $#box[#raw("frozen_type")] thin (#gamma, #t)$

/// Extension of a lifetime context with live and frozen lifetimes: Γ ∪ {β⃗}^frozen
#let laddfrozenv(g, bs) = $#g union {#bs}^#kw("frozen")$

#let pvaluewf(dctx, delta, gamma, value) = $#box[#raw("well_formed")] thin (#dctx, #delta, #gamma, #value)$

#let pfrozenctx(gamma) = $#box[#raw("frozen")] thin (#gamma)$

#let jevalop(dctx, delta, g, o, op, ty, o2) = $#dctx, #delta, #g, #o tack.r #op arrow.b.double #ty, #o2$

#let jevalrv(dctx, delta, g, o, rv, ty, o2) = $#dctx, #delta, #g, #o tack.r #rv arrow.b.double #ty, #o2$

#let jevalstmt(dctx, delta, g, o, s, out) = $#dctx, #delta, #g, #o tack.r #s arrow.b.double #out$

/// Fuel-indexed statement evaluation: 𝒟, Δ, Γ, Ω ⊢_n s ⇓ o
#let jevalstmtfuel(dctx, delta, g, o, n, s, out) = $#dctx, #delta, #g, #o tack.r_#n #s arrow.b.double #out$

/// Block evaluation: 𝒟, Δ, Γ, Ω ⊢ b ⇓ Out
#let jevalblock(dctx, delta, g, o, b, out) = $#dctx, #delta, #g, #o tack.r #b arrow.b.double #out$

/// Fuel-indexed block evaluation: 𝒟, Δ, Γ, Ω ⊢_n b ⇓ o
#let jevalblockfuel(dctx, delta, g, o, n, b, out) = $#dctx, #delta, #g, #o tack.r_#n #b arrow.b.double #out$

/// Successful borrow-checking of a function declaration: 𝒟 ⊢ f_d
#let jborrowchecks(dctx, fd) = $#dctx tack.r #fd$
#let jdeclsborrowcheck(dctx) = $tack.r #dctx$

/// The reserved name of the output variable of a function
#let xout = kw("@out")

/// Γ_(f_d): the lifetime context a function body is checked under
#let dlftctx(fd) = $Gamma(#fd)$

/// Ω_(f_d): the environment a function body starts from
#let denv(fd) = $Omega_(#fd)$

/// init_stack(f_d, σ, v⃗): the callee frame a function body starts from — the locals and
/// the output variable at ⊥, the inputs at the argument values
#let denvcall(fd, sigma, vs) = $#kw("init_stack") (#fd, #sigma, #vs)$

/// freeze(Γ): Γ with all its lifetimes frozen
#let lfreezeall(g) = $#kw("freeze") (#g)$
/// Restrict the frozen lifetimes of a lifetime context to a set F: unfreeze(Γ, F)
#let lunfreeze(g, f) = $#kw("unfreeze") (#g, #f)$
/// Conservative extension between BC and LLBCα lifetime contexts: cons_ext(Γ_bc, Γ_l)
#let pconext(g1, g2) = $#box[#raw("cons_ext")$(#g1, #g2)$]$
/// Upward hidden constraints of Ω do not reach any live lifetime of Γ_bc in Γ_l: up_isolated(Γ_bc, Γ_l, Ω)
#let pupisolated(g1, g2, o) = $#box[#raw("up_isolated")$(#g1, #g2, #o)$]$

/// fresh_subst(σ, f_d, Γ, ᾱ, τ⃗, Ω): σ renames the lifetimes that f_d does not
/// bind injectively, away from Γ, from the lifetime arguments ᾱ, from the type
/// arguments τ⃗ and from Ω
#let psubstfresh(sigma, fd, gamma, alphas, taus, omega) = $#box[#raw("fresh_subst")$(#sigma, #fd, #gamma, #alphas, #taus, #omega)$]$

/// lifetimes(x): the lifetimes occurring in a type, a value or an environment
#let plfts(x) = $#box[#raw("lifetimes")$(#x)$]$
/// Free lifetimes of a type, ignoring layout annotations: lifetimes_nl(τ)
#let plftsnl(t) = $#box[#raw("lifetimes_nl")$(#t)$]$

/// wf_fun_decl(𝒟, f_d): f_d is a well-formed function declaration
#let pwffundecl(dctx, decl) = $#box[#raw("wf_fun_decl")$(#dctx, #decl)$]$

/// Lifetime context inclusion: Γ ≤ Γ'
#let jlftctxle(g, g2) = $#g <= #g2$
/// Weakening of a lifetime context: Γ ⊑ Γ'
#let jlftctxweak(g, g2) = $#g subset.eq.sq #g2$

/// Declaration lookup as a premise: 𝒟[T] = T_d (also 𝒟[f] = f_d).
/// Used by the *generated* document (it is the `@[typst]` target of
/// `DeclCtx.HasTypeDecl` and `DeclCtx.HasFunDecl`); the hand-written reference
/// writes `#dlookup(...) = T_d` inline so that the premise composes with the
/// surrounding math.
#let dlookupeq(dctx, name, decl) = $#dctx [#name] = #decl$

/// σ(τ): instantiate the binders of a function declaration in a type
#let tsubstfun(fd, l, t, tau) = $sigma_(#fd) \(#tau\)$

/// σ(α): instantiate a lifetime bound by a function declaration
#let lsubstfun(fd, l, alpha) = $sigma_(#fd) \(#alpha\)$

/// f_d.move[j]
#let dmoveclause(fd, j) = dat(fd, "move", j)

/// f_d.copy[j]
#let dcopyclause(fd, j) = dat(fd, "copy", j)

/// f_d.forget[j]
#let dforgetclause(fd, j) = dat(fd, "forget", j)

/// T_d.call[j]: whether the j-th type parameter is marked Call
#let dcallclause(td, j) = dat(td, "call", j)




#let jlftle(g, a, b) = $#g tack.r #a <= #b$
#let jlftEq(g, a, b) = $#g tack.r #a = #b$

#let jlftge(g, a, b) = $#g tack.r #a >= #b$

#let jlftdead(g, a) = $#g tack.r #ldead(a)$

/// Liveness: Γ ⊢ α?
#let jlftlive(g, a) = $#g tack.r #a$

/// Validity of an *optional* lifetime: lft_valid(Γ, α?) ≝ α? = ∅ ∨ α? ∈ Γ.
/// Written as a predicate rather than a turnstile precisely because it is
/// *not* liveness: the empty lifetime is valid but not live.
#let plftvalid(g, a) = $#kw("lft_valid") (#g, #a)$
#let plftvalidset(g, a) = ${gamma^? in #a | #kw("lft_valid") (#g, gamma^?)}$
#let plftfilter(g, mu, a) = $#kw("filter")_(#g, #mu) (#a)$

/// Every lifetime occurring in a type (or an LLBCα value, or an environment)
/// is *valid* under Γ — i.e. empty or live: Γ ⊢ valid(τ). Note this is validity, not
/// liveness: the lifetimes of ended borrows and loans are ∅.
#let jallvalid(g, t) = $#g tack.r #kw("valid") (#t)$
/// All-live lifetimes: Γ ⊢ live(τ)
#let jalllive(g, t) = $#g tack.r #kw("live") (#t)$

// LLBC notation, shared by the reference and generated rules.
#let vml(l, t) = $#kw("ML") thin #l thin (#t)$
#let vmb(l, v) = $#kw("MB") thin #l thin #v$
#let vcml(l, t) = $#kw("CML") thin #l thin (#t)$
#let vcmb(l, t, v) = $#kw("CMB") thin #l thin (#t) thin #v$
#let vrl(l, v, t) = $#kw("RL") thin #l thin #v thin (#t)$
#let vrb(l, t) = $#kw("RB") thin #l thin (#t)$
#let vcrl(l, t, v) = $#kw("CRL") thin #l thin (#t) thin #v$
#let vcrb(l, t) = $#kw("CRB") thin #l thin (#t)$
#let vsl(l, v) = $#kw("SL") thin #l thin #v$
#let vsb(l, t) = $#kw("SB") thin #l thin (#t)$
#let vbox(id_box, v) = $#kw("Box") thin #id_box thin #v$
#let vadt(t, n, ts, vs) = $#kw("Adt") thin #t thin #n thin #ts thin #vs$
#let vbot(t) = $bot(#t)$
/// LLBC function pointer: FnPtr f ⟨τ⃗⟩
#let vfnptr(f, t) = $#kw("FnPtr") thin #f thin chevron.l #t chevron.r$

#let llbcLayout(d, v) = $#kw("layout")_#d (#v)$
#let llbcHasLayout(d, v, t) = $#llbcLayout(d, v) = #t$
#let llbcCompatible(d, v, t) = jcompat(d, llbcLayout(d, v), t)
#let llbcValuesCompatible(d, v, w) = jcompat(d, llbcLayout(d, v), llbcLayout(d, w))
#let llbcTyVarSubst(delta) = $sigma_#delta$
#let jtollbc(d, delta, v, w) = $#d, #delta tack.r #v arrow.r.squiggly_"toLLBC" #w$
#let llbcEnv(es) = $#es$
#let llbcCons(b, v, o) = $(#b |-> #v) :: #o$
#let llbcConsAnonList(vs, o) = $#kw("consAnonList") (#vs, #o)$
#let llbcPathPrefix(p, q) = $#p prec.eq #q$
#let llbcDisjoint(p, q) = $#kw("disjoint") (#p, #q)$
#let llbcPlaceVal(o, pi, v, p, k, w, pi2) = $#o, #pi tack.r #v [#p] =>^#k #w, #pi2$
#let llbcNoSharedBorrow(o, l) = $#kw("no_shared_borrow_for") (#o, #l)$
#let llbcCopy(d, v, w) = $#d tack.r #kw("copy") (#v) = #w$
#let llbcMoveable(o, v) = $#o tack.r #kw("moveable") (#v)$
#let llbcSubtype(ls, v, w) = $#ls tack.r #v <= #w$
#let llbcReorg(d, o, o2) = $#d tack.r #o arrow.r.triple #o2$
#let llbcEval(d, o, e, v, o2) = $#d, #o tack.r #e arrow.b.double #v, #o2$
#let llbcEvalAbort(d, o, e) = $#d, #o tack.r #e arrow.b.double #oabort$
#let llbcEvalOps(d, o, ops, vs, o2) = $#d, #o tack.r #ops arrow.b.double_"ops" #vs, #o2$
#let llbcState(r, o) = $(#r, #o)$
#let llbcEvalStmt(d, o, n, s, out) = $#d, #o tack.r_(#n) #s arrow.b.double #out$
#let llbcCallSubst(fd, ls, ts) = $sigma_(#fd, #ls, #ts)$
#let llbcCallInit(d, o, f, ls, ts, ops, body, oe) = $#d, #o tack.r #kw("init") (#f chevron.l #ls, #ts chevron.r (#ops)) = #body, #oe$

// Pointer language notation used by the generated rules.
#let plAdt(t, n, ts, vs) = $#dcons(t, n) chevron.l #ts chevron.r \(#vs\)$
#let plPtr(p, t) = $#kw("ptr") thin #p thin #t$
#let plIsPointerOf(d, t, u) = $#kw("is_pointer_of")_#d (#t, #u)$
#let plBlockValue(v) = v
#let plFreed = kw("freed")
#let plState(h, o) = $(#h, #o)$
#let plHeapLookup(h, id_block) = $#h [#id_block]$
#let plHeapUpdate(h, id_block, v) = $#h [#id_block := #v]$
#let plDom(h) = $#kw("dom") \(#h\)$
#let plLookup(o, x) = $#kw("lookup") \(#o, #x\)$
#let plWrite(d, v, ps, w, v2) = $#d tack.r #v [#ps] <- #w => #v2$
#let plPlaceVal(d, s, p, v, ps, w, p2) = $#d, #s tack.r #p, #v [#ps] => #w, #p2$
#let plPlace(d, s, p, v, pi) = $#d, #s tack.r #p => #v, #pi$
#let plEvalOp(d, s, op, v) = $#d, #s tack.r #op arrow.b.double #v$
#let plEvalRv(d, s, rv, v, s2) = $#d, #s tack.r #rv arrow.b.double #v, #s2$
#let plEvalStmt(d, s, n, term, out) = $#d, #s tack.r_#n #term arrow.b.double #out$
#let plAllocFrame(s, vars, s2) = $#kw("alloc_frame") \(#s, #vars\) = #s2$
#let plPopFrame(s, s2) = $#kw("pop_frame") \(#s\) = #s2$
#let plCallInit(d, s, f, ls, ts, ops, se, b) = $
  #kw("init_call") #d thin #s thin #f thin #ls thin #ts thin #ops = #se, #b$
#let plProgramInit(d, f, v, se, b) = $
  #kw("init_program") #d thin #f thin #v = #se, #b$
#let plEvalProgram(d, n, f, v, out) = $#d tack.r_#n #f (#v) arrow.b.double #out$
#let plProgramOutcome(o) = o
#let plProgramValue(v) = v
#let signatureSubst(lparams, tparams, ls, ts) = $
  {#lparams [i] |-> #ls [i], #tparams [j] |-> #ts [j]}$

// Link to an example of `BC/00-examples.typ`; plain text in documents without the examples
// (e.g. `BC-rules.typ`).
#let exlink(lbl, body) = context {
  if query(lbl).len() > 0 { link(lbl, body) } else { body }
}

#import "@preview/curryst:0.6.0": rule, prooftree

// ── Proof tree wrapper ─────────────────────────────────────────────────────
// Curryst 0.6.0 places rule names to the right of the inference bar via the
// `name:` parameter, which makes wide rules even wider.  This wrapper renders
// the proof tree *without* a name and stacks a smallcaps label centered above
// it instead.  Callers pass plain content for `name:` (no need for smallcaps).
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

/// Reserved borrow (old version): &α res τ
#let tresb_old(l, t) = $\&#l #kw("res") #t$

/// Reserved loan: RL l tau
#let tresl(l, t) = $#kw("RL") thin #l thin #t$

/// Reserved borrow: RB l
#let tresb(l) = $#kw("RB") thin #l$

/// Mutable loan: ⌊α mut τ⌋
#let tmutl(l, t) = $floor.l #l #kmut #t floor.r$

/// Shared loan: ⌊α τ⌋
#let tshrl(l, t) = $floor.l #l thin #t floor.r$

/// Shared loan with a unique identifier (for reserved borrows): ⌊α τ⌋_l
#let tshrresl(l, t) = $floor.l #l thin #t floor.r_ell$

/// Guarded reserved loan: ⌊α τ⌋ᵣ
#let tresl_guarded(l, t) = $floor.l #l thin #t floor.r_r$

/// ADT type: Adt⟨α⃗, τ⃗⟩
#let tadt(adt, l, t) = $#adt chevron.l #l, #t chevron.r$

/// Constructor application: Cons τ⃗
#let tcons(t) = $#kw("Cons") #t$

/// Boxed type: Box τ
#let tbox(t) = $#kw("Box") #t$

/// Simple bottom (invalid) value type
#let stbot = $bot$

/// Boxed type: bottom(τ)
#let tbot(t) = $bot(#t)$

/// Frozen lifetime: frozen(α)
#let lfrozen(lifetime) = $#kw("frozen") (#lifetime)$

/// Type-variable constraint judgement: Δ ⊢ a : K
#let jtyvar(delta, name, capability) = $#delta tack.r #name : #capability$
#let jtycopy(delta, name) = jtyvar(delta, name, kw("Copy"))
#let jtymove(delta, name) = jtyvar(delta, name, kw("Move"))
#let jtyforget(delta, name) = jtyvar(delta, name, kw("Forget"))

#let tyvarempty = $emptyset$

#let tyvarcontains(delta, name) = $#name in #delta$

#let tyvartobc(delta) = $#delta _"BC"$

/// Dead lifetime: α†
#let ldead(lifetime) = $#kw("dead") (#lifetime)$

/// Kill an optional lifetime or a set of lifetimes in a lifetime context.
#let lkill(gamma, lifetimes) = $#gamma.#kw("kill") #lifetimes$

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
#let jssubtype(delta, gamma, t1, t2) = $#delta, #gamma tack.r #t1 ssubtype #t2$

// ── Statements (s) ──────────────────────────────────────────────────────────
// s ::= ...

/// Sequence (cons): s₁ ; s₂
#let eseq(s1, s2) = $#s1 ; #s2$

/// Assignment: p := rv
#let eassign(p, rv) = $#p := #rv$

/// Conditional: if op then s₁ else s₂
#let eite(op, s1, s2) = $#kw("if") #op #kw("then") #s1 #kw("else") #s2$

/// Case analysis: match p with C⃗ → s⃗
#let ematch(p, cases) = $#kw("match") #p #kw("with") #cases$

/// Integer switch: switch p with n⃗ → s⃗
#let eswitch(p, cases) = $#kw("switch") #p #kw("with") #cases$

/// Drop: drop p
#let edrop(p) = $#kw("drop") #p$

/// Function exit
#let ereturn = kw("return")

/// Unrecoverable error
#let epanic = kw("panic")

/// Loop: loop s
#let eloop(s) = $#kw("loop") #s$

/// Break to outer loop: break i
#let ebreak(i) = $#kw("break") #i$

/// Continue to outer loop: continue i
#let econtinue(i) = $#kw("continue") #i$

// Function call: use $p := f(#ov($#kop$))$ in math mode

// ── Rvalues (rv) ────────────────────────────────────────────────────────────
// rv ::= ...

/// Rvalue metavariable
#let krv = $r v$

/// Mutable borrow expression: &mut p
#let embrw(p) = $\& #kmut #p$

/// Immutable (shared) borrow expression: & p
#let ebrw(p) = $\& #p$

/// Reserved (two-phase) borrow expression: &reserved p
#let erbrw(p) = $\& #kw("reserved") #p$

/// Alias: two-phase borrow = reserved borrow
#let tpbrw = erbrw

/// New allocation: new op
#let enew(op) = $#kw("new") #op$

// ── Operands (op) ───────────────────────────────────────────────────────────
// op ::= ...

/// Operand metavariable
#let kop = $o p$

/// Ownership transfer: move p
#let emove(p) = $#kw("move") #p$

/// Scalar copy: copy p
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

// ── Modifiers ───────────────────────────────────────────────────────────────
#let mcopy = kw("copy")

// ── Predicates ──────────────────────────────────────────────────────────────
/// Copyable predicate: copyable(Δ, τ)
#let pcopyable(delta, t) = $#box[#raw("copyable")$(#delta, #t)$]$

/// Moveable predicate: moveable(Δ, τ)
#let pmoveable(delta, t) = $#box[#raw("moveable")$(#delta, #t)$]$

/// is_loan predicate
#let pisloan(t) = $#box[#raw("is_loan")$(#t)$]$

/// is_borrow predicate
#let pisborrow(t) = $#box[#raw("is_borrow")$(#t)$]$

/// is_box predicate
#let pisbox(t) = $#box[#raw("is_box")$(#t)$]$

// ── Auxiliary functions ─────────────────────────────────────────────────────
/// Strip shared loans from a type
#let strip_shared_loans(t) = $#box[#raw("strip_shared_loans")$(#t)$]$

// ── Environment path projections ────────────────────────────────────────────
/// "dive into a loan" projection
#let ploan = $arrow.b$

/// "dive into a virtual bottom" projection
#let pbot = $arrow.b_(bot)$

/// "dive into a type-variable wrapper" projection
#let pvar = $arrow.b_"var"$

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
#let jeval(delta, gamma, omega, e, ty, omega2) = $#delta, #gamma, #omega tack.r #e arrow.b.double #ty, #omega2$

/// BC forgettable judgement: Δ, Γ, α? ⊢_inside τ ≤ ⊥.
#let jforgetbc(delta, gamma, lft, inside, ty) = $#delta, #gamma, #lft tack.r_#inside #ty <= bot$
/// LLBCα forgettable judgement: Δ, Γ, α? ⊢_inside v ≤ ⊥.
#let jforgetv(delta, gamma, lft, inside, value) = $#delta, #gamma, #lft tack.r_#inside #value <= bot$

/// Reorganization judgement: Δ ⊢ Γ, Ω ⤳ Γ', Ω'
#let jreorg(delta, gamma, omega, gamma2, omega2) = $#delta tack.r #gamma, #omega arrow.r.triple #gamma2, #omega2$

/// Apply a lifetime substitution.
#let lsubst(sigma, value) = $#sigma \(#value\)$

/// Compatibility judgement: τ₀ ≈ τ₁
#let jcompat(t0, t1) = $#t0 ~ #t1$

/// Copy judgement: Δ ⊢ copy(τ) = τ'
#let jcopy(delta, t, t2) = $#delta tack.r #kw("copy") (#t) = #t2$

// ── Auxiliary predicates (reorganization) ───────────────────────────────────

/// not_inside_shared_borrow(Ω, π): the type at π is not inside a shared borrow
#let pnot_inside_shared(omega, path) = $#box[#raw("not_inside_shared")$(#omega, #path)$]$

/// no_borrow_for(Ω, α): no borrow for lifetime α exists in Ω
#let pno_borrow_for(omega, l) = $#box[#raw("no_borrow_for")$(#omega, #l)$]$

/// alpha_not_in(α, Γ): α does not appear in Γ at all
#let palpha_not_in(l, gamma) = $#l in.not #gamma$

/// no_constraint_for(α, Γ): no constraint about α in Γ
#let pno_constraint(l, gamma) = $#box[#raw("no_constraint")$(#l, #gamma)$]$

/// is_borrow_for(A, τ): τ is a borrow whose lifetime is in the set A
#let pisborrowfor(a, t) = $#box[#raw("is_borrow_for")$(#a, #t)$]$

/// is_endable_lft_group(Γ, A): A is a self-contained group of lifetimes to end
#let pisendlftgroup(gamma, a) = $#box[#raw("is_endable_lft_group")$(#gamma, #a)$]$

/// well_formed_lft_ctx(Γ): every stored constraint relates live lifetimes
#let pwellformedlftctx(gamma) = $#box[#raw("well_formed_lft_ctx")$(#gamma)$]$

/// well_formed(x): mutable-borrow promises and currents are recursively compatible
#let pwellformed(x) = $#box[#raw("well_formed")$(#x)$]$

/// endable(Δ, Γ, A, Ω): every borrow for a lifetime of A can be ended
#let pendable(delta, gamma, a, omega) = $#box[#raw("endable")$(#delta, #gamma, #a, #omega)$]$

/// strong_endable(Δ, Γ, A, p, τ): polarity-sensitive strong endability
#let pstrongendable(delta, gamma, a, polar, ty) = $#box[#raw("strong_endable")$(#delta, #gamma, #a, #polar, #ty)$]$

/// strong_endable(Δ, Γ, A, Ω): pointwise positive strong endability
#let pstrongendableenv(delta, gamma, a, omega) = $#box[#raw("strong_endable")$(#delta, #gamma, #a, #omega)$]$

/// dead(A): the set {α† | α ∈ A}
#let ldeadset(a) = $#ldead($#a$)$

/// A† ⊢ x ⇒† x': end the lifetimes of A in a type, value, or environment
#let jend(a, x, x2) = $#ldeadset(a) tack.r #x tilde.eq #x2$
#let jstrongend(a, x, x2) = $#ldeadset(a) tack.r #x tilde.eq_"s" #x2$

/// Subtyping on environments: Δ, Γ ⊢ Ω ≤ Ω'
#let jsubenv(delta, gamma, omega, omega2) = $#delta, #gamma tack.r #omega <= #omega2$

// ── Lean-generated document compatibility ──────────────────────────────────
#let nil = $bracket.l bracket.r$

#let tlit(l) = $#l$

#let vtype(v) = $#kw("type")\(#v\)$

#let ttuple(ts) = $\(#ts\)$

#let avlit(lv) = $#lv$

#let lvbool(b) = $#b$

#let lvu32(n) = $#n$

#let lvi32(n) = $#n$

#let avml(l, a0, a, t_f, ts) = $#kw("ML") thin #l thin #a0 thin #a thin #t_f thin #ts$

#let avvml(a0, a, v, t_f, ts) = $#kw("VML") thin #a0 thin #a thin #v thin #t_f thin #ts$

#let psubtype_sequence(delta, gamma, tau, taus) = $#kw("subtypeSequence") (#delta, #gamma, #tau, #taus)$

#let psubtyped_val_sequence(delta, gamma, lambda, v, taus, vf) = $#kw("subtypedValSequence") (#delta, #gamma, #lambda, #v, #taus, #vf)$

#let platest(tau, taus) = $(#tau :: #taus).#kw("last")$

#let pprefix(taus, taus2) = $#taus #kw("prefixOf") #taus2$

#let avfml(a, v) = $#kw("FML") thin #a thin #v$

#let avmb(l, a0, a, tp, ..rest) = {
  if rest.pos().len() == 0 {
    $#kw("MB") #l thin #a0 thin (#a | #tp)$
  } else {
    let vc = rest.pos().at(0)
    $#kw("MB") #l thin #a0 thin #a thin (#tp | #vc)$
  }
}

#let avdmb(a, tp, tc, v) = $#kw("DMB") thin #a thin \(#tp | #tc\) thin #v$

#let avrl(l, v) = $#kw("RL") #l thin #v$

#let avrb(l) = $#kw("RB") #l$

#let avsl(l, a, v) = $#kw("SL") thin #l thin #a thin #v$

#let avsb(l, p, a0, t0, ..rest) = {
  if rest.pos().len() == 0 {
    $#kw("SB") #l thin #p thin #a0 thin #t0$
  } else {
    let a = rest.pos().at(0)
    let tc = rest.pos().at(1)
    $#kw("SB") #l thin #p thin #a0 thin #t0 thin #a thin #tc$
  }
}

#let avdsb(a, t, v) = $#kw("DSB") thin #a thin #t thin #v$

#let avbox(v) = $#kw("Box") #v$

#let avcons(v) = $#kw("Cons") (#v)$

#let avbot(v, t) = $bot\(#v, #t\)$

#let avvar(a, v) = $#kw("Var") thin #a thin #v$

#let jtobc(v, t) = $tack.r #v arrow.squiggly #t$

#let javsubtype(g, loans, ..args) = {
  let values = args.pos()
  if values.len() == 0 {
    $#kw("Subtype") (#g, #loans)$
  } else {
    let v = values.at(0)
    let v2 = values.at(1)
    $#g, #loans tack.r #v <= #v2$
  }
}

#let loansOf(v) = $#kw("loans_of") \(#v\)$

#let pnolft(a, x) = $#kw("no_lifetime_for") (#a, #x)$

#let fsetunion(a, b) = $#a union #b$

#let fsetinsert(x, s) = $#s union {#x}$

#let jplaceval(g, o, pi, ty, projs, k, ty2, path) = $#g, #o, #pi tack.r #ty [#projs] =>^#k #ty2, #path$

#let efresh(o, l) = $#l in.not #o$

#let epushanon(o, t, v) = $#kw("_") ↦ #v, #o$

#let econsanon(v, o) = $#kw("_") ↦ #v, #o$

#let pfresh(g, a) = $#a in.not #g$

#let laddlive(g, a) = $#g union {#a}$

#let laddconstraint(g, c) = $#g union {#c}$

#let lremoveconstraint(g, c) = $#g without {#c}$

#let lkillset(g, a) = $#g without #a$
#let lend(g, a) = $#lkill(g, a) without {alpha <= beta | alpha in #a or beta in #a}$

#let pnosurvivingouter(a, o) = $#kw("no_surviving_outer")\(#a, #o\)$

#let pretgtfixed(g, a_s, a, gamma) = $#kw("retarget_fixed_lft")\(#g, #a_s, #a, #gamma\)$
#let pnone = $#kw("none")$
#let psome(v) = $#kw("some") (#v)$

#let vcur(l) = $#box[#raw("cur")$(#l)$]$

#let vty(v) = $#box[#raw("type_of")$(#v)$]$

#let strip_shared_loans_v(v) = $#box[#raw("strip_shared_loans")$(#v)$]$

#let vboolneg(v) = $#box[#raw("bool_neg")$(#v)$]$

#let vu32add(v1, v2) = $#box[#raw("u32_add")$(#v1, #v2)$]$

#let kshared = $\&$

#let pderef = $*$

#let pfield(i) = $.#i$

#let omove(p) = $#kw("move") thin #p$

#let ocopy(p) = $#kw("copy") thin #p$

#let olit(v) = $#v$

#let otuple(ops) = $\(#ops\)$

#let rop(o) = $#o$

#let rmutbrw(p) = $\& #kw("mut") thin #p$

#let rshrbrw(p) = $\& #p$

#let rbinop(o, a, b) = $#a thin #o thin #b$

#let runop(o, a) = $#o thin #a$

#let rnew(o) = $#kw("new") thin #o$

#let badd = $+$

#let bsub = $-$

#let uneg = $not$

#let sassign(p, rv) = $#p := #rv$

#let lkillopt(g, a) = $#g without #a$

#let elookup(o, i) = $#o\[#i\]$

#let eupdate(o, i, t) = $#o [#i arrow.l #t]$

#let efindpos(o, x) = $#kw("pos")\(#o, #x\)$

#let tpath(pos, projs) = $\(#pos, #projs\)$

#let lconstr(a, b) = $#a <= #b$

#let vmoveable(delta, t) = $#kw("moveable")\(#delta, #t\)$

#let vcopyable(delta, t) = $#kw("copyable")\(#delta, #t\)$

#let jenvread(o, path, v) = $tack.r #o\[#path\] = #v$

#let jenvwrite(o, path, ty, o2) = $tack.r #o\[#path\] arrow.l #ty = #o2$

#let jsubtype(delta, g, a, b) = $#delta, #g tack.r #a <= #b$

#let jlftmem(a, alpha) = $#a in #alpha$

#let lltrue = kw("true")

#let llfalse = kw("false")

#let jcopyable(delta, t) = $#delta tack.r #kw("copyable")\(#t\)$

#let jacopy(delta, gamma, v_or_omega, v2_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#delta, #gamma tack.r #kw("copy") (#v_or_omega) = #v2_or_v$
  } else {
    let v2 = rest.pos().at(0)
    $#delta, #gamma, #v_or_omega tack.r #kw("copy") (#v2_or_v) = #v2$
  }
}

#let jshared_type(delta, gamma, v_or_omega, tau_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#delta, #gamma tack.r #v_or_omega ssubtype #tau_or_v$
  } else {
    let tau = rest.pos().at(0)
    $#delta, #gamma, #v_or_omega tack.r #tau_or_v ssubtype #tau$
  }
}

#let jsubv(delta, gamma, lambda_or_omega, v_or_lambda, v2_or_v, ..rest) = {
  if rest.pos().len() == 0 {
    $#delta, #gamma, #lambda_or_omega tack.r #v_or_lambda <= #v2_or_v$
  } else {
    let v2 = rest.pos().at(0)
    $#delta, #gamma, #lambda_or_omega, #v_or_lambda tack.r #v2_or_v <= #v2$
  }
}

#let jtypev(delta, gamma, v, tau) = $#delta, #gamma tack.r #v <= #tau$

#let phas_type(delta, gamma, v, tau) = $#delta, #gamma tack.r #v subtype #tau$

#let pending_has_type(delta, gamma, alpha, v, tau) = $#kw("EndingHasType")\(#delta, #gamma, #alpha, #v, #tau\)$

#let jreorgend(delta, gamma, a, omega, omega2) = $#delta, #gamma tack.r #omega arrow.r.triple^(#ldeadset(a)) #omega2$

#let pendablev(delta, gamma, a, hidden, v) = $#box[#raw("endable")] thin (#delta, #gamma, #a, #hidden, #v)$

#let pendableenv(delta, gamma, a, omega) = $#box[#raw("endable")] thin (#delta, #gamma, #a, #omega)$

#let phasnovar(ty) = $#box[#raw("has_no_variable")] thin (#ty)$

/// The value contains only concrete, non-optional frozen lifetimes.
#let pvaluefrozen(gamma, value) = $#box[#raw("frozen_value")] thin (#gamma, #value)$

#let pvaluewf(delta, gamma, value) = $#box[#raw("well_formed")] thin (#delta, #gamma, #value)$

#let pfrozenctx(gamma) = $#box[#raw("frozen")] thin (#gamma)$

#let jevalop(delta, g, o, op, ty, o2) = $#delta, #g, #o tack.r #op arrow.b.double #ty, #o2$

#let jevalrv(delta, g, o, rv, ty, o2) = $#delta, #g, #o tack.r #rv arrow.b.double #ty, #o2$

#let jevalstmt(delta, g, o, s, o2) = $#delta, #g, #o tack.r #s arrow.b.double #o2$



#let jlftle(g, a, b) = $#g tack.r #a <= #b$
#let jlftEq(g, a, b) = $#g tack.r #a = #b$

#let jlftge(g, a, b) = $#g tack.r #a >= #b$

#let jlftdead(g, a) = $#g tack.r #a^dagger$

#let jlftlive(g, a) = $#g tack.r #a$

#let jalllive(g, t) = $#g tack.r #t$

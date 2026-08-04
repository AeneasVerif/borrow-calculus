// Typst helper macros for the auto-generated BC rule figures (`bc.typ`).
// Hand-written to accompany the Lean-generated document. The Lean generator
// (`BorrowCheck/DocGen`) emits `#`-calls to the macros defined here; the mapping
// from Lean declarations to these names lives in `BorrowCheck/DocGen/Mappings.lean`.

#import "@preview/curryst:0.6.0": rule, prooftree

// ── Proof-tree wrapper ───────────────────────────────────────────────────────
// Renders an inference rule with a smallcaps label centered above the bar.
#let nrule(name: none, ..args) = {
  let tree = prooftree(rule(..args), vertical-spacing: 0.4em)
  if name != none {
    stack(dir: ttb, spacing: 0.85em, align(center, smallcaps(name)), tree)
  } else {
    tree
  }
}

// ── Keywords ─────────────────────────────────────────────────────────────────
#let kw(s) = math.upright(math.sans(s))

// ── Structural ───────────────────────────────────────────────────────────────
#let nil = $bracket.l bracket.r$

// ── Literal types ────────────────────────────────────────────────────────────
#let tbool = kw("bool")
#let tu32 = kw("u32")
#let ti32 = kw("i32")
#let tlit(l) = $#l$
#let vtype(v) = $#kw("type")\(#v\)$

// ── Value / type formers ─────────────────────────────────────────────────────
#let tpair(a, b) = $\(#a, #b\)$
#let tmutb(l, promise, actual) = $\&#l #kw("mut") \(#promise | #actual\)$
#let tshrb(l, t) = $\&#l thin #t$
#let tmutl(l, t) = $floor.l #l #kw("mut") #t floor.r$
#let tshrl(l, t) = $floor.l #l thin #t floor.r$
#let tbox(t) = $#kw("Box") thin #t$
#let tbot(t) = $bot\(#t\)$

// ── LLBC^α value forms (loan-tagged) ─────────────────────────────────────────
#let avlit(lv) = $#lv$
#let lvbool(b) = $#b$
#let lvu32(n) = $#n$
#let lvi32(n) = $#n$
#let avml(l, a0, a, t_f, ts) = $#kw("ML") thin #l thin #a0 thin #a thin #t_f thin #ts$
#let avvml(a0, a, v, t_f, ts) = $#kw("VML") thin #a0 thin #a thin #v thin #t_f thin #ts$
#let psubtype_sequence(gamma, tau, taus) = $#kw("subtypeSequence") (#gamma, #tau, #taus)$
#let psubtyped_val_sequence(gamma, lambda, v, taus, vf) = $#kw("subtypedValSequence") (#gamma, #lambda, #v, #taus, #vf)$
#let platest(tau, taus) = $(#tau :: #taus).#kw("last")$
#let pprefix(taus, taus2) = $#taus #kw("prefixOf") #taus2$
#let avfml(a, v) = $#kw("FML") thin #a thin #v$
#let avmb(l, a0, a, tp, vc) = $#kw("MB") thin #l thin #a0 thin #a thin \(#tp | #vc\)$
#let avdmb(a, tp, tc, v) = $#kw("DMB") thin #a thin \(#tp | #tc\) thin #v$
#let avsl(l, a, v) = $#kw("SL") thin #l thin #a thin #v$
#let avsb(l, p, a0, t0, a, tc) = $#kw("SB") thin #l thin #p thin #a0 thin #t0 thin #a thin #tc$
#let avdsb(a, t, v) = $#kw("DSB") thin #a thin #t thin #v$
#let avbot(v, t) = $bot\(#v, #t\)$
#let pconcat(a, b) = $#a + +#h(0.05em) #b$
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
#let jpartialsubv(g, o, loans, v, v2) = $#g, #o, #loans tack.r #v <=^#kw("p") #v2$
#let jpartialforgetv(g, o, a, v) = $#g, #o, #a tack.r #v <=^#kw("p") bot$
#let jpartialsub(g, t, t2) = $#g tack.r #t <=^#kw("p") #t2$
#let jpartialforget(g, a, t) = $#g, #a tack.r #t <=^#kw("p") bot$
#let jeqssubtype(g, t, t2) = $#g tack.r #t ⊑^"&" #t2$
#let loansOf(v) = $#kw("loans_of") \(#v\)$
#let fsetunion(a, b) = $#a union #b$
#let fsetinsert(x, s) = $#s union {#x}$
#let jplaceval(g, o, pi, ty, projs, k, ty2, path) = $#g, #o, #pi tack.r #ty [#projs] =>^#k \(#ty2, #path\)$
#let efresh(o, l) = $#l in.not #o$
#let epushanon(o, t, v) = $#kw("_") ↦ #v, #o$
#let econsanon(v, o) = $#kw("_") ↦ #v, #o$
#let pfresh(g, a) = $#a in.not #g$
#let laddlive(g, a) = $#g union {#a}$
#let laddconstraint(g, c) = $#g union {#c}$
#let lremoveconstraint(g, c) = $#g without {#c}$
#let lkillset(g, a) = $#g without #a$
#let pisendlftgroup(g, a) = $#kw("is_endable_lft_group")\(#g, #a\)$
#let pallendable(g, a, o) = $#kw("all_endable")\(#g, #a, #o\)$
#let pnosurvivingouter(a, o) = $#kw("no_surviving_outer")\(#a, #o\)$
#let pretgtfixed(g, a_s, a, gamma) = $#kw("retarget_fixed_lft")\(#g, #a_s, #a, #gamma\)$
#let pnolft(a, x) = $#kw("no_lifetime_for")\(#a, #x\)$

// ── Capabilities ─────────────────────────────────────────────────────────────
#let kmut = kw("mut")
#let kimmut = kw("immut")
#let knoshrderef = kw("no-deref-shared")
#let kderef(a) = $#kw("deref")\(#a\)$
// Temporary: retained only for the old LLBC^α Rv-SharedBorrow-Fresh Lean rule.
#let kshared = $\&$

// ── Path / place projection elements ─────────────────────────────────────────
#let pderef = $*$
#let ploan = $arrow.b$
#let pbot = $arrow.b_"bot"$
#let pfst = $.1$
#let psnd = $.2$

// ── Operands / rvalues / statements ──────────────────────────────────────────
#let omove(p) = $#kw("move") thin #p$
#let ocopy(p) = $#kw("copy") thin #p$
#let olit(v) = $#v$
#let opair(a, b) = $\(#a, #b\)$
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

// ── Helper functions appearing in premises ───────────────────────────────────
#let lkill(g, a) = $#g without {#a}$
#let lkillopt(g, a) = $#g without #a$
#let elookup(o, i) = $#o\[#i\]$
#let eupdate(o, i, t) = $#o [#i arrow.l #t]$
#let efindpos(o, x) = $#kw("pos")\(#o, #x\)$
#let tpath(pos, projs) = $\(#pos, #projs\)$
#let lconstr(a, b) = $#a <= #b$
#let vmoveable(t) = $#kw("moveable")\(#t\)$
#let vassignable(t) = $#kw("assignable")\(#t\)$
#let vcopyable(t) = $#kw("copyable")\(#t\)$

// ── Judgements ───────────────────────────────────────────────────────────────
#let jreadty(type, path, result) = $tack.r #type [#path] = #result$
#let jenvread(o, path, v) = $tack.r #o\[#path\] = #v$
#let jwritety(type, path, value, result) = $tack.r #type [#path] arrow.l #value = #result$
#let jenvwrite(o, path, ty, o2) = $tack.r #o\[#path\] arrow.l #ty = #o2$
#let jcompat(a, b) = $#a ~ #b$
#let ssubtype = $<=^\&$
#let subtype = $<=$
#let jssubtype(g, a, b) = $#g tack.r #a ssubtype #b$
#let jsubtype(g, a, b) = $#g tack.r #a <= #b$
#let jplacety(g, ty, projs, k, ty2, path) = $#g tack.r #ty [#projs] =>^#k \(#ty2, #path\)$
#let jplace(g, o, place, k, ty, path) = $#g, #o tack.r #place =>^#k \(#ty, #path\)$
#let jforget(g, a, t) = $#g, #a tack.r #t <= bot$
#let jforgetv(g, a, inside, v) = $#g, #a tack.r_#inside #v <= bot$
#let jforgetbc(g, a, inside, t) = $#g, #a tack.r_#inside #t <= bot$
#let jlftmem(a, alpha) = $#a in #alpha$
#let lltrue = kw("true")
#let llfalse = kw("false")
#let jcopyable(t) = $tack.r #kw("copyable")\(#t\)$
#let jcopy(t, t2) = $tack.r #kw("copy")\(#t\) = #t2$
#let jacopy(gamma, v, v2) = $#gamma tack.r #kw("copy")\(#v\) = #v2$
#let jshared_type(gamma, v, tau) = $#gamma tack.r #v ssubtype #tau$
#let phas_type(gamma, v, tau) = $#gamma tack.r #v subtype #tau$
#let pending_has_type(gamma, alpha, v, tau) = $#kw("EndingHasType")\(#gamma, #alpha, #v, #tau\)$
#let jevalop(g, o, op, ty, o2) = $#g, #o tack.r #op arrow.b.double #ty, #o2$
#let jevalrv(g, o, rv, ty, o2) = $#g, #o tack.r #rv arrow.b.double #ty, #o2$
#let jevalstmt(g, o, s, g2, o2) = $#g, #o tack.r #s arrow.b.double #g2, #o2$
#let jreorg(g, o, g2, o2) = $tack.r #g, #o arrow.r.triple #g2, #o2$
#let jreorgend(g, a, o, o2) = $#g tack.r #o arrow.r.triple^(#a^dagger) #o2$
#let jend(a, x, x2) = $#a^dagger tack.r #x tilde.eq #x2$
#let jstrongend(a, x, x2) = $#a^dagger tack.r #x tilde.eq_"s" #x2$
#let jsubenv(g, o, o2) = $#g tack.r #o <= #o2$
#let jlftle(g, a, b) = $#g tack.r #a <= #b$
#let jlftge(g, a, b) = $#g tack.r #a >= #b$
#let jlftdead(g, a) = $#g tack.r #a^dagger$
#let jlftlive(g, a) = $#g tack.r #a$
#let jalllive(g, t) = $#g tack.r #t$

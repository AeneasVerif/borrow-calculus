import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.DocGen.Attr

/-!
# `BorrowCheck.RustGen.ToRust` — emitting the Rust model's *facts* from Lean

The Rust model under `subtype-trans/` is a hand-written empirical harness
for the transitivity construction.  It is not a translation of the Lean
development — it works over an interned, dynamically-typed context
(`Ctx`, `ValId`, `DId`, `SvId`, `FamId`) rather than over the Lean inductives —
so it cannot simply *be* generated.  What *can* be generated is everything Lean
knows exactly and the model has to agree with:

* the **constructor sets** of the inductives the model mirrors;
* the **per-constructor clause shape** of each structural measure;
* the **measure keys**, read off the definitions rather than off a comment;
* the **dispatch arm names, in order**, of `composeFuel` and `forgetDispatch`.

This module extracts those four families and renders them as a Rust source file
of `const` tables.  The Rust side then *checks itself* against the tables
(`subtype-trans/tests/lean_facts.rs`); the generated file is committed, and
regenerating it must be a no-op.

Three extraction hazards are handled explicitly, each of which silently
produces a wrong answer rather than an error:

* `ConstantInfo.value?` returns `none` for a `theorem` unless
  `allowOpaque := true` (Lean 4.32 `Lean/Declaration.lean`).  Equation lemmas are
  theorems, so `armsOf`/`countConst` always pass it.
* a well-founded definition keeps its body in `f._unary`, not in `f`.
  `composeFuel` is such a definition: scanning `composeFuel` finds **zero** of
  its arms, scanning `composeFuel._unary` finds all eighteen.  `bodyOf` looks
  through `._unary`.
* `Name.isInternal` is true for the `._unary`/`._sunfold`/`._proof_N`
  auxiliaries that carry the real dependency edges, so nothing here filters on
  it before traversing.

⚠ A fourth hazard is the **import closure itself**.  Any census is relative to
what is imported: taken over `SubtypeTCompose` and `ForgetBack` alone, exactly
ten functions over `Gen` are transparent to `Gen.flip`; `Gen.baseCharge`
(`SubtypeTGhost.lean:116`) is an eleventh and was simply not in scope.  This
module therefore imports the `Transitivity` aggregate rather than the two
modules it happens to need, and any list below is only as complete as that
import.

⚠ A fifth: `Gen.IsPromotion` **cannot be covered at all** — Lean fails to
generate its equational theorems ("failed to solve overlap assumption"), so its
`flip` clause is not machine-readable here.  It is one of three such definitions
out of 187 over `Gen`/`GenChain`.
-/

open Lean Meta

namespace BorrowCheck.RustGen

/-! ## Extraction -/

/-- The body of `n`, looking through the `._unary` auxiliary that a
    well-founded definition hides its arms in, and allowing theorem bodies. -/
def bodyOf (n : Name) : MetaM (Option Expr) := do
  let env ← getEnv
  let pick (m : Name) : Option Expr := do
    let ci ← env.find? m
    ci.value? (allowOpaque := true)
  match pick (n ++ `_unary) with
  | some v => return some v
  | none => return pick n

/-- Occurrences of the constant `f` in `e`. -/
partial def countConst (f : Name) (e : Expr) : Nat :=
  match e with
  | .const n _ => if n == f then 1 else 0
  | .app a b => countConst f a + countConst f b
  | .lam _ t b _ => countConst f t + countConst f b
  | .forallE _ t b _ => countConst f t + countConst f b
  | .letE _ t v b _ => countConst f t + countConst f v + countConst f b
  | .mdata _ b => countConst f b
  | .proj _ _ b => countConst f b
  | _ => 0

/-- Pretty-print an expression in a canonical, notation-free form.

    `pp.notation := false` is not cosmetic: rendering `++` through its
    unexpander crashes the standalone executable, and the un-notated form is in
    any case the better artifact to diff, since it cannot silently change when
    notation elsewhere in the development changes. -/
def ppE (e : Expr) : MetaM String :=
  withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.unicode.fun false) do
    return (← ppExpr e).pretty

/-- Constants used by `n`'s body, in traversal order, kept if `keep` holds.
    Traversal order coincides with source order for the nested `match … with
    | some r => r | none => …` chains this is used on; the emitted order is
    checked against the source in the report rather than assumed. -/
def armsOf (n : Name) (keep : Name → Bool) : MetaM (Array Name) := do
  match ← bodyOf n with
  | none => return #[]
  | some v => return v.getUsedConstants.filter keep

/-- A constructor and its number of non-parameter fields. -/
structure CtorInfo where
  name : String
  arity : Nat
  deriving Inhabited

/-- The constructors of an inductive, in declaration order. -/
def ctorsOf (n : Name) : MetaM (Array CtorInfo) := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n
    | throwError "RustGen: {n} is not an inductive"
  let mut out := #[]
  for c in iv.ctors do
    let some (.ctorInfo ci) := env.find? c
      | throwError "RustGen: {c} is not a constructor"
    out := out.push { name := c.getString!, arity := ci.numFields }
  return out

/-- One clause of a structural measure: the constructor it matches, a coarse
    shape, and the pretty-printed right-hand side. -/
structure Clause where
  ctor : String
  shape : String
  rhs : String
  deriving Inhabited

/-- Classify one equation lemma of `f`.

    The shapes are chosen to make the drift that actually happened visible:
    `Transparent` is the `flip` clause: the RHS is the measure applied to the
    wrapped element unchanged, so a model that does not *unflip* before
    measuring diverges.  `Split` is the `both` clause: two sub-charges, not one.
    `Accum` is a chain `cons` clause: the head element's charge joined to the
    tail's.  `Zero` contributes nothing, `Fold` is an indexed premise family,
    `Leaf` defers to a measure on a different type. -/
def classifyEqn (f : Name) (eqn : Name) (withRhs := true) : MetaM (Option Clause) := do
  let env ← getEnv
  let some ci := env.find? eqn | return none
  forallTelescope ci.type fun _ body => do
    let some (_, lhs, rhs) := body.eq? | return none
    -- ⚠ NOT simply `lhs.getAppArgs.back?`: several views carry a proof argument
    -- *after* the `Gen`/`GenChain` they match on (`Gen.asBoxF? g hnr`), and
    -- reading the last slot then finds `hnr` and reports "no `flip` clause".
    -- Take the last argument that is a `Gen`/`GenChain` **constructor**
    -- application; fall back to the old behaviour when there is none, so the
    -- measure tables this also feeds cannot move.
    let isGenCtor (e : Expr) : Bool :=
      match e.getAppFn.constName? with
      | some c =>
          let s := c.toString
          (s.startsWith "BorrowCheck.BC.Gen." || s.startsWith "BorrowCheck.BC.GenChain.")
            && (env.find? c matches some (.ctorInfo _))
      | none => false
    let args := lhs.getAppArgs
    let some scrut := (args.filter isGenCtor).back?.orElse fun _ => args.back?
      | return none
    let some ctor := scrut.getAppFn.constName? | return none
    let rec_ := countConst f rhs
    let head := rhs.getAppFn.constName?
    let isZero :=
      head == some ``OfNat.ofNat || head == some ``List.nil
    let isJoin := head == some ``HAdd.hAdd || head == some ``HAppend.hAppend
    let isFold :=
      head == some ``BorrowCheck.BC.sumUpTo || head == some ``BorrowCheck.BC.flatMapUpTo
    let shape :=
      if rec_ == 0 then
        if isZero then "Zero" else if isFold then "Fold" else "Leaf"
      else if rec_ == 1 && rhs.getAppFn.constName? == some f then "Transparent"
      else if rec_ == 1 && isJoin then "Accum"
      else if rec_ == 2 && isJoin then "Split"
      else s!"Rec{rec_}"
    let rhsStr ← if withRhs then ppE rhs else pure ""
    return some { ctor := ctor.getString!, shape, rhs := rhsStr }

/-- The equation lemmas of `f` already present in the environment, as
    `f.eq_1, f.eq_2, …`.

    Deliberately *not* `Meta.getEqnsFor?`: that invokes the equation compiler,
    which is elaborator machinery and crashes the standalone executable.
    `#forceEqns` below runs it at compile time instead, so the theorems are
    resident in this module's `.olean` and the executable only reads them. -/
def eqnNames (f : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  let mut i := 1
  while true do
    let n := f ++ Name.mkSimple s!"eq_{i}"
    if env.contains n then out := out.push n; i := i + 1 else break
  return out

/-- The clauses of a structural measure, one per constructor, in order. -/
def clausesOf (f : Name) : MetaM (Array Clause) := do
  let mut out := #[]
  let ns ← eqnNames f
  for e in ns do
    if let some c ← classifyEqn f e then
      out := out.push c
  return out

/-- Split a right-nested `Prod.mk` chain into its pretty-printed components. -/
partial def splitTuple (e : Expr) : MetaM (Array String) := do
  if e.isAppOfArity ``Prod.mk 4 then
    let args := e.getAppArgs
    return #[(← ppE args[2]!)] ++ (← splitTuple args[3]!)
  else
    return #[(← ppE e)]

/-- The `flip` clause of `f`, classified without pretty-printing any
    right-hand side.

    Rendering is deliberately skipped here.  Several of the view functions have
    clauses whose delaboration crashes the standalone executable, and the shape
    is the whole content of this table anyway: what matters is *whether* the
    function reads through `Gen.flip`, not how it spells the answer. -/
def flipClauseOf (f : Name) : MetaM (Option Clause) := do
  for e in ← eqnNames f do
    if let some c ← classifyEqn f e (withRhs := false) then
      if c.ctor == "flip" then return some c
  return none

/-- The components of a tuple-valued measure key, pretty-printed.

    Read off the *definition*, which is the point: the key that drifted into the
    Rust model came from a module comment, and the comment had one component
    fewer than the definition. -/
def keyComponents (n : Name) : MetaM (Array String) := do
  let some v ← bodyOf n | throwError "RustGen: {n} has no body"
  lambdaTelescope v fun _ body => splitTuple body

/-- The last argument of the first application of `recName` found inside `e`. -/
partial def findRecArg (recName : Name) (e : Expr) : Option Expr :=
  if e.isApp && e.getAppFn.constName? == some recName then
    e.getAppArgs.back?
  else match e with
    | .app a b => (findRecArg recName a).orElse fun _ => findRecArg recName b
    | .lam _ t b _ => (findRecArg recName t).orElse fun _ => findRecArg recName b
    | .forallE _ t b _ => (findRecArg recName t).orElse fun _ => findRecArg recName b
    | .mdata _ b => findRecArg recName b
    | .proj _ _ b => findRecArg recName b
    | _ => none

/-- The key that `fn`'s signature applies the recursion abbreviation `recName`
    at, split into components.

    This is where the `F`-phase key lives: `forgetDispatch` takes a
    `ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`.  That
    four-tuple is the one that was transcribed from a module comment which had
    dropped `ForgetState.comp₁`, and the mis-keyed run produced a headline that
    had to be retracted.  Reading it off the signature cannot drift. -/
def recKeyOf (fn recName : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some ci := env.find? fn | throwError "RustGen: {fn} not found"
  forallTelescope ci.type fun xs _ => do
    for x in xs do
      if let some k := findRecArg recName (← inferType x) then
        return ← splitTuple k
    return #[]

/-- The left-hand sides of the `≤ nᵢ` fuel hypotheses in `n`'s signature.

    This is the key the construction is *actually* ordered by, as opposed to any
    declaration that merely calls itself "the measure". -/
def fuelBounds (n : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some ci := env.find? n | throwError "RustGen: {n} not found"
  forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let t ← inferType x
      if t.isAppOfArity ``LE.le 4 then
        out := out.push (← ppE t.getAppArgs[2]!)
    return out

/-! ## Arm polarity, arm guards, and premise families

The three extractions below exist to answer specific blind spots recorded in
`reports/report-model-codegen.md` §4, each of which was previously judged
"missed" and turns out to be *not-yet-generated* rather than unreachable. -/

/-- Is this `casesOn` branch inactive — i.e. can it never return a result?

    Tested by asking whether the branch constructs `Option.some` anywhere,
    rather than by peeling the term down to a head constant.

    ⚠ Peeling is what a first attempt does and it is wrong here: the `cases`
    tactic wraps each branch in `Eq.ndrec` (and reverted hypotheses are
    re-applied *after* the `casesOn`), so both "strip lambdas and read the head"
    and "take the last three arguments" classify every arm as firing at every
    polarity — a confidently wrong table with no error. An arm branch that can
    succeed must build a `some`; one that cannot is `exact none`. -/
def isNoneBranch (e : Expr) : Bool := countConst ``Option.some e == 0

/-- The first `Variance.casesOn` application inside `e`, if any. -/
partial def findVarianceCases (e : Expr) : Option Expr :=
  if e.isApp && e.getAppFn.constName? == some ``BC.Variance.casesOn
      && e.getAppArgs.size ≥ 5 then
    some e
  else match e with
    | .app a b => (findVarianceCases a).orElse fun _ => findVarianceCases b
    | .lam _ t b _ => (findVarianceCases t).orElse fun _ => findVarianceCases b
    | .forallE _ t b _ => (findVarianceCases t).orElse fun _ => findVarianceCases b
    | .letE _ t v b _ =>
        ((findVarianceCases t).orElse fun _ => findVarianceCases v).orElse fun _ =>
          findVarianceCases b
    | .mdata _ b => findVarianceCases b
    | .proj _ _ b => findVarianceCases b
    | _ => none

/-- **The polarities a `composeFuel` arm can fire at.**

    Every arm is polymorphic in `p : Variance`, so this is *not* in the
    signature — it is in the body, as a `cases p` whose inactive branches are
    literally `none`. An arm that does not case on `Variance` fires at any
    polarity.

    This is what makes the contravariant and invariant gate arms visible as
    distinct obligations rather than as one "forget gate family". -/
def armPolarity (n : Name) : MetaM String := do
  let some v ← bodyOf n | return "any"
  match findVarianceCases v with
  | none => return "any"
  | some c =>
      let args := c.getAppArgs
      -- `@Variance.casesOn motive t cov contra inv` — the branches are args
      -- 2..4. ⚠ Not the *last* three: the `cases` tactic reverts dependent
      -- hypotheses and re-applies them after the `casesOn`, so the trailing
      -- arguments are those hypotheses, and reading from the end silently
      -- classifies every arm as firing at every polarity.
      let branches := #[args[2]!, args[3]!, args[4]!]
      let labels := #["covariant", "contravariant", "invariant"]
      let live := (labels.zip branches).filterMap fun (l, b) =>
        if isNoneBranch b then none else some l
      return if live.isEmpty then "none" else String.intercalate "+" live.toList

/-- Elaborator-generated internals of a definition: equation-lemma noise,
    `match` auxiliaries and proof obligations. Never a guard. -/
def isInternalAux (s : String) : Bool :=
  (s.splitOn "._").length > 1 || (s.splitOn ".match_").length > 1
    || (s.splitOn "_proof").length > 1

/-- Does `n` return an `Option`? Used to recognise a **guard helper** — a
    function an arm delegates its whole guard to. Structural, not name-based. -/
def returnsOption (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun _ ty => return ty.isAppOf ``Option

/-- **Arms declared to have no guard view at all.**

    ⛔ Empty, and it is a *declaration list*, not a default. `armViews` throws
    rather than emit `&[]`, so a genuinely unguarded arm must be named here by a
    human. See the docstring of `armViews` for why. -/
def armsWithNoGuard : List Name := []

/-- The chain/element views an arm guards on. These are the conditions the model
    has to reproduce to decide which arm claims a chain.

    ⛔⛔ **THIS FUNCTION IS A FALSE-NEGATIVE GENERATOR IF IT EVER RETURNS `#[]`.**
    An empty row in `COMPOSE_ARM_POLARITY` is indistinguishable from "this arm
    has no views", so `make lean-rust-check` *reports success* on an arm it
    never examined. It has already gone blind twice this way:

    * **name-shape blindness.** The original filter was `(.as | Front?)`. The
      `composeForgetGate*` arms guard on `forgetGateBackOr?` /
      `forgetGateFrontWalk?` / `forgetGateBack?` and the `mutLoanRight` arms on
      `mutLoanRightForgetOr?` / `mutLoanRightForgetFrontScanWalk?`; none of
      those names contain `.as` or the literal `Front?`, so all three forget
      arms recorded `&[]`. Patched by bolting `orget` onto the allowlist —
      which fixed the instances and left the mechanism.
    * **depth blindness.** `composeAdt` does not name a view at all: it calls
      `composeHeader`, which is where `GenChain.asAdtHeader?` and
      `GenChain.asAdtArg?` live. *No* widening of a name filter reaches that,
      and `composeAdt` sat at `&[]` through every regeneration.

    So the allowlist is gone. RULE 65 — construct→arm correspondence comes from
    **the view an arm matches on**, never from names or counts — and the two
    criteria below are structural rather than a list of name fragments:

    1. a **view** is any non-auxiliary constant whose name ends in `?`. That is
       the project's universal spelling for an `Option`-returning view, and it
       is closed under adding a new view (the allowlist was not);
    2. a **guard helper** is a `BorrowCheck.BC` constant that returns `Option`,
       is not itself a dispatch arm, and is not a view. An arm that names no
       view directly has delegated its guard to one of these, so we resolve
       *through* it rather than emit an empty list.

    Anything that resolves to nothing is reported, never dropped:

    * a guard helper that yields no view is emitted as `UNKNOWN:<name>`;
    * an arm with no views and no helpers **throws**, naming the arm and the
      constants it did see. A build failure is the only report that cannot be
      mistaken for a pass. -/
partial def armViewsCore (arms : Array Name) (seen : Array Name) (n : Name) :
    MetaM (Array String) := do
  let some v ← bodyOf n | return #[]
  let used := v.getUsedConstants.filter fun u => !isInternalAux u.toString
  let views := used.filter fun u => u.toString.endsWith "?"
  if !views.isEmpty then
    return views.map fun u => u.toString.replace "BorrowCheck.BC." ""
  -- No direct view: the arm delegates its guard. Resolve through the helper.
  let mut helpers : Array Name := #[]
  for u in used do
    if u.toString.startsWith "BorrowCheck.BC." && u != n && !arms.contains u
        && !seen.contains u && (← returnsOption u) then
      helpers := helpers.push u
  let mut out : Array String := #[]
  for h in helpers do
    let inner ← armViewsCore arms (seen.push h) h
    out := out ++ (if inner.isEmpty then #["UNKNOWN:" ++ h.toString] else inner)
  return out

/-- `armViewsCore` with the never-silently-empty contract enforced. -/
def armViews (arms : Array Name) (n : Name) : MetaM (Array String) := do
  let out ← armViewsCore arms #[] n
  if out.isEmpty then
    if armsWithNoGuard.contains n then
      return #["NO-GUARD (declared)"]
    let saw := match ← bodyOf n with
      | none => "(no body)"
      | some v => String.intercalate ", "
          ((v.getUsedConstants.filter fun u =>
              u.toString.startsWith "BorrowCheck.BC." && !isInternalAux u.toString
            ).map (·.toString)).toList
    throwError "RustGen: arm {n} resolved to NO guard view.\n\
      Emitting `&[]` would make `lean-rust-check` silently blind to this arm \
      (see `armViews`). Constants seen in its body: {saw}.\n\
      Either teach `armViews` how this arm guards, or, if it genuinely has no \
      guard, add it to `armsWithNoGuard`."
  -- dedup, order-preserving
  let mut dedup : Array String := #[]
  for s in out do
    if !dedup.contains s then dedup := dedup.push s
  return dedup

/-- **Which premises a rule admits**, as binder name and a coarse kind.

    `family` marks an indexed premise family (`∀ i, i < n → …`) — the thing an
    ADT rule hands out one of per type argument, and the thing the three
    fall-through rows differ in their *choice* of. `scalar` is everything
    else. -/
def ctorPremises (c : Name) : MetaM (Array (String × String)) := do
  let env ← getEnv
  let some (.ctorInfo ci) := env.find? c | throwError "RustGen: {c} is not a constructor"
  forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    let fields := xs.extract ci.numParams xs.size
    for i in [0:fields.size] do
      let x := fields[i]!
      let d ← x.fvarId!.getDecl
      let t ← inferType x
      -- Anonymous premises get a positional name. Lean's internal
      -- `a._@._internal._hyg.N` is the same string for every unnamed binder, so
      -- emitting it verbatim makes distinct premises indistinguishable.
      let nm := if d.userName.isInternal || d.userName.hasMacroScopes
                then s!"_{i}" else d.userName.toString
      out := out.push (nm, if t.isForall then "family" else "scalar")
    return out

/-! ## Inference-rule extraction

The `Subtype`/`Forgettable` judgements are the *calculus*, and the model encodes
them by hand: one `if` block per rule in `ce5/prover.rs`, each block asserting
the two endpoint shapes and then the premises. What that block has to get right
is **which endpoint slot each premise argument comes from** — and for
`Subtype-MutableBorrow` one of them is *reversed*, because the promise half of a
mutable borrow is contravariant.

That is exactly what is machine-readable here, and it is readable **because of a
project convention**: judgements use parameters plus equality premises
(`v₀ = .mutBorrow α τ_p τ_c →`) rather than dependent indices, so the endpoint
shape is a first-order equation in the constructor's telescope. `DocGen` already
exploits this — `substitutePass` eliminates those equalities to recover the
conclusion — and the same pass is what gives a Rust backend its slot map.

⚠ `classifyBinders` and `substitutePass` are re-implemented here rather than
imported: they live in `DocGen/ToTypst.lean`, which is read-only for this work.
The right fix is to factor them into a backend-neutral module; see the report. -/

/-- Split a telescope into value binders and `Prop`-typed premises.
    Mirrors `DocGen.classifyBinders`. -/
def splitBinders (xs : Array Expr) : MetaM (Array FVarId × Array Expr) := do
  let mut vars : Array FVarId := #[]
  let mut prems : Array Expr := #[]
  for x in xs do
    if (← isProp (← inferType x)) then prems := prems.push (← inferType x)
    else vars := vars.push x.fvarId!
  return (vars, prems)

/-- Eliminate premises of the form `var = expr`, substituting into the remaining
    premises and the conclusion. Mirrors `DocGen.substitutePass`. -/
def substEqs (vars : Array FVarId) (prems : Array Expr) (concl : Expr) :
    Array Expr × Expr := Id.run do
  let mut froms : Array Expr := #[]
  let mut tos : Array Expr := #[]
  let mut kept : Array Expr := #[]
  for p0 in prems do
    let mut p := p0
    for _ in [:froms.size + 1] do p := p.replaceFVars froms tos
    match p.eq? with
    | some (_, .fvar fid, rhs) =>
        if vars.contains fid then
          froms := froms.push (.fvar fid); tos := tos.push rhs
        else kept := kept.push p
    | _ => kept := kept.push p
  let mut c := concl
  for _ in [:froms.size + 1] do c := c.replaceFVars froms tos
  let kept' := kept.map fun p0 => Id.run do
    let mut p := p0
    for _ in [:froms.size + 1] do p := p.replaceFVars froms tos
    return p
  return (kept', c)

/-- One premise of a rule: the judgement or side-condition it invokes, and where
    each of its arguments comes from in the conclusion's endpoints. -/
structure RulePremise where
  kind : String
  family : Bool
  args : Array String
  /-- The premise's lifetime context, when it differs from the conclusion's.
      `Subtype-MutableLoan-Right` checks its premise under `Γ.kill α`, and a
      model that forgot to kill the lifetime would be unsound while matching
      every other fact in this table. -/
  ctx : String
  deriving Inhabited

/-- One inference rule. -/
structure RuleSpec where
  ctor : String
  lhs : String
  rhs : String
  premises : Array RulePremise
  deriving Inhabited

/-- Head constructor name of a `Value` application, or `"?"`. -/
private def headName (e : Expr) : String :=
  match e.getAppFn.constName? with
  | some n => n.toString.replace "BorrowCheck.BC.Value." ""
  | none => "?"

/-- Build the slot map: every argument position of the two endpoints, labelled
    `L0…` and `R0…`. This is what makes orientation readable — a premise
    argument is named by *where it sits in the conclusion*, so a swap is a
    visible reordering rather than a variable-name coincidence. -/
private def slotMap (lhs rhs : Expr) : Array (Expr × String) :=
  let go (e : Expr) (tag : String) : Array (Expr × String) :=
    #[(e, tag)] ++ e.getAppArgs.mapIdx fun i a => (a, s!"{tag}{i}")
  go lhs "L" ++ go rhs "R"

/-- Resolve an expression to a conclusion slot.

    Also resolves `τs[i]` — an element of a slot that is a list — to `slot[i]`,
    which is what recovers the orientation of an *indexed premise family* such as
    `Subtype-Tuple`'s. Without it every family premise comes out with no
    arguments and its orientation is silently unchecked. -/
private def slotOf (slots : Array (Expr × String)) (e : Expr) : String :=
  match slots.find? (fun (s, _) => s == e) with
  | some (_, l) => l
  | none =>
      -- An indexed element such as `τs[i]`, i.e. a `getElem` application whose
      -- collection argument is a slot.
      --
      -- ⚠ Restricted to a `getElem` head on purpose. Searching *any*
      -- application's arguments for a slot over-fires: `τs.length` contains
      -- `τs`, and `.adt T αs τs` contains `τs`, so `Subtype-Tuple`'s length
      -- premise and `Subtype-Cons`'s header premise both came out labelled
      -- `L0[i]` — confidently wrong, and no error. The arity of `getElem` is
      -- not assumed either; the collection is found by slot match among its
      -- arguments.
      let isIndex := match e.getAppFn.constName? with
        | some n => n == ``getElem || n == ``getElem! || n == ``getElem?
        | none => false
      if isIndex then
        match e.getAppArgs.findSome? (fun a =>
            (slots.find? (fun (s, _) => s == a)).map (fun (_, l) => l)) with
        | some l => s!"{l}[i]"
        | none => "·"
      else "·"

/-- Extract the rules of an inductive judgement. -/
def ruleSpecs (ind : Name) : MetaM (Array RuleSpec) := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? ind | throwError "RustGen: {ind} is not an inductive"
  let mut out := #[]
  for c in iv.ctors do
    let info ← getConstInfo c
    let spec ← forallTelescopeReducing info.type fun xs concl => do
      let (vars, prems) ← splitBinders xs
      let (prems, concl) := substEqs vars prems concl
      let cargs := concl.getAppArgs
      if cargs.size < 2 then
        return { ctor := c.getString!, lhs := "?", rhs := "?", premises := #[] }
      let lhs := cargs[cargs.size - 2]!
      let rhs := cargs[cargs.size - 1]!
      let slots := slotMap lhs rhs
      let conclCtx? ← cargs.findSomeM? fun a => do
        return if (← inferType a).isConstOf ``BC.LftCtx then some a else none
      let mut ps := #[]
      for p in prems do
        -- An indexed premise family binds its index; open the binders with
        -- `forallTelescope` rather than taking `getForallBody`, which leaves
        -- loose bound variables and makes `inferType` throw.
        let fam := p.isForall
        let prem ← forallTelescope p fun _ body => do
          let kind := (body.getAppFn.constName?.getD Name.anonymous).toString
            |>.replace "BorrowCheck.BC." ""
          let args := body.getAppArgs.filterMap fun a =>
            let l := slotOf slots a
            if l == "·" then none else some l
          let ctx ← body.getAppArgs.findSomeM? fun a => do
            if (← inferType a).isConstOf ``BC.LftCtx && conclCtx? != some a then
              return some (← ppE a)
            else return none
          return ({ kind, family := fam, args, ctx := ctx.getD "" } : RulePremise)
        ps := ps.push prem
      return { ctor := c.getString!, lhs := headName lhs, rhs := headName rhs, premises := ps }
    out := out.push spec
  return out

/-! ## Rendering -/

/-- The inductives whose constructor sets the Rust model has to agree with.

    `FGen` is here for a specific reason: `FGen.subst` **is** an `F`-side block,
    so the constructor set is the birth-obligation list a coverage counter has
    to discharge. A generator branch that never produces one is dead code, and
    the model has no way to know that without this list. -/
def inductives : List (String × Name) :=
  [ ("GEN", ``BC.Gen), ("GEN_CHAIN", ``BC.GenChain), ("FGEN", ``BC.FGen),
    ("SUBTYPE_T", ``BC.SubtypeT), ("SUBTYPE_VT", ``BC.SubtypeVT),
    ("FORGETTABLE_T", ``BC.ForgettableT), ("VALUE", ``BC.Value),
    ("VARIANCE", ``BC.Variance), ("DERIV_SKEL", ``BC.DerivSkel),
    ("SUB_TAG", ``BC.SubTag), ("SUB_V_TAG", ``BC.SubVTag),
    ("FORG_TAG", ``BC.ForgTag) ]

/-- The rules whose premise families the `(d)` fall-through rows select among.
    All four unfold or descend into a declaration. -/
def adtRules : List Name :=
  [ ``BC.SubtypeT.consAdt, ``BC.SubtypeT.adtStruct,
    ``BC.SubtypeT.adt, ``BC.SubtypeT.cons ]

/-- The structural measures whose per-constructor clauses the model mirrors. -/
def measures : List Name :=
  [ ``BC.Gen.nodes, ``BC.Gen.declSize, ``BC.Gen.mass, ``BC.Gen.npromoAt,
    ``BC.Gen.realSize, ``BC.Gen.npromo, ``BC.Gen.roots,
    ``BC.GenChain.nodes, ``BC.GenChain.decl, ``BC.GenChain.mass,
    ``BC.GenChain.npromoAt, ``BC.GenChain.declSize ]

/-- **Every function over `Gen` that has a `flip` clause at all.**

    The two groups this table separates are the ones the model has to keep
    apart, and getting it wrong has cost a refutation in each direction:

    * the *transparent* ones read straight through the wrapper, so a model that
      skips or specially handles a flipped element charges nothing where Lean
      charges the full amount;
    * the *view* functions do not agree with each other — the ADT family reads
      through `flip`, the loan/borrow family answers `none` at it — so a model
      that treats them uniformly either refuses where Lean accepts or the
      reverse.

    Listing them by name is deliberate: `` `` ``-resolution means a Lean rename
    fails this module's *build*, rather than silently shrinking the table. -/
def flipFns : List Name :=
  [ -- transparent: the measures above, plus the predicates
    ``BC.Gen.nodes, ``BC.Gen.declSize, ``BC.Gen.mass, ``BC.Gen.npromoAt,
    ``BC.Gen.realSize, ``BC.Gen.npromo, ``BC.Gen.roots,
    ``BC.Gen.Bridging, ``BC.Gen.HasUnfoldBase, ``BC.Gen.NoDeclSub,
    ``BC.Gen.baseCharge,
    -- views and the rest
    ``BC.Gen.asAdtArg?, ``BC.Gen.asAdtField?, ``BC.Gen.asAdtHeader?,
    ``BC.Gen.asBoxLeF?, ``BC.Gen.asMutLoanF?, ``BC.Gen.asShrBorrowF?,
    ``BC.Gen.asShrLoanF?, ``BC.Gen.asTupleLeF?,
    -- ⚠⚠ M9: the *chain*-level families route
    -- `GenChain.asX? → Gen.asXB? → Gen.asXF?`, and only the `…F?` step sees
    -- through a `Gen.flip`. `Gen.asMutBorrow?` is the one family member with
    -- **no** `…F?` step, so its `flip` clause is `none` — the asymmetry the
    -- model has to reproduce, and now the generator states it.
    ``BC.Gen.asBoxF?,
    ``BC.Gen.denote, ``BC.Gen.flipCount, ``BC.Gen.isRefl?, ``BC.Gen.mono ]

/-- Every application of a `…?`-named constant occurring in `e` — i.e. every
    *view* call, as opposed to the chain-rebuilding calls (`Gen.mono`,
    `GenChain.reverseAux`, `GenChain.castLeft`, …) that also mention the
    binders. -/
partial def collectViewApps (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc :=
    if e.isApp then
      match e.getAppFn.constName? with
      | some c => if c.toString.endsWith "?" then acc.push e else acc
      | none => acc
    else acc
  match e with
  | .app a b => collectViewApps b (collectViewApps a acc)
  | .lam _ t b _ => collectViewApps b (collectViewApps t acc)
  | .forallE _ t b _ => collectViewApps b (collectViewApps t acc)
  | .letE _ t v b _ => collectViewApps b (collectViewApps v (collectViewApps t acc))
  | .mdata _ b => collectViewApps b acc
  | .proj _ _ b => collectViewApps b acc
  | _ => acc

/-- The `GenChain` binders a `cons` pattern destructures, outermost first,
    together with whether the pattern is **open** — i.e. whether its last binder
    is a tail *variable* (`.cons g t`) rather than a closed sub-pattern
    (`.cons g (.single h)`).

    ⚠ A closed clause constrains a fixed number of leading elements and says
    nothing about a tail, which is a different shape of fact from "reads the
    last element". Distinguishing the two is the point of the window axis. -/
partial def consBinders (e : Expr) : Array FVarId × Bool :=
  match e.getAppFn.constName? with
  | some c =>
      let args := e.getAppArgs
      if c == ``BC.GenChain.cons && args.size ≥ 2 then
        match args[args.size - 2]! with
        | .fvar g =>
            match args[args.size - 1]! with
            | .fvar t => (#[g, t], true)
            | rest => let r := consBinders rest; (#[g] ++ r.1, r.2)
        | _ => (#[], true)
      else if c == ``BC.GenChain.single && args.size ≥ 1 then
        match args[args.size - 1]! with
        | .fvar h => (#[h], false)
        | _ => (#[], false)
      else (#[], true)
  | none => (#[], true)

/-- **⚠⚠ Which chain *ends* a `GenChain` view can constrain**, read off the
    `cons` equation's **body** — not off the view's name.

    ⚠⚠ The name is not a reliable guide and once was used as one. Verified
    against Lean, a `…First?`/`…Last?` suffix rule misclassifies **5 of 14**
    views: `asMutLoanSame?`/`asShrLoanRight?` read the TAIL and
    `asMutLoanDeadLeft?`/`asShrLoanDeadLeft?` the HEAD, because their bodies
    *delegate* to `…First?`/`…Last?` views — the information is one level down,
    in the body, not in the name. And `GenChain.asMutLoanRight?` reads **both**
    ends (tail recursion, then §64's row 3 gating at the head) while its name
    implies neither, so a suffix rule tags it `SCAN` and any "no arm reads both
    ends" invariant passes vacuously on the one arm that violates it.

    The rule here is structural: bind every variable the `cons` pattern
    destructures, then look at every application in `rhs` of a constant whose
    name ends in `?`. Mentioning the **first** binder ⇒ constrains the HEAD;
    mentioning an **open tail variable** ⇒ constrains the TAIL.

    ⚠ A closed clause such as `asLoanCancel?`'s `| .cons g (.single h)` reads
    `h`, which is *not* a tail variable — it is the second slot of a fixed
    window. That is reported on `CHAIN_VIEW_WINDOW`, not here.

    A uniform structural walk such as `GenChain.asMutLoan?` comes out `BOTH`,
    which is correct for the purpose this serves: it constrains both ends, so a
    model that tests only one of them is wrong for it too. -/
def viewReads (n : Name) : MetaM String := do
  let env ← getEnv
  -- ⚠ **Containment, not equality.**  `asLoanCancel?` recurses as
  -- `GenChain.asLoanCancelBlk? (GenChain.cons h t)` — the tail variable is
  -- *inside* a rebuilt chain, not the argument itself.  An equality test misses
  -- it and reports the view as HEAD-only, which is exactly the kind of
  -- one-end-too-few reading this whole axis exists to prevent.
  let isF (id : FVarId) (a : Expr) : Bool := a.containsFVar id
  let mut readsHead := false
  let mut readsTail := false
  let mut saw := false
  for e in ← eqnNames n do
    let some ci := env.find? e | continue
    let r ← forallTelescope ci.type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return none
      -- ⚠ NOT `lhs.getAppArgs.back?`: several views take arguments *after* the
      -- chain (`GenChain.forgetGateFront? hD gc c hwb`), so the scrutinee is
      -- not the last one.
      let some scrut := lhs.getAppArgs.find? (fun a =>
        a.getAppFn.constName? == some ``BC.GenChain.cons) | return none
      let bs := consBinders scrut
      if bs.1.isEmpty then return none
      let mut h := false
      let mut t := false
      for app in collectViewApps rhs do
        let args := app.getAppArgs
        if args.any (isF bs.1[0]!) then h := true
        if bs.2 && args.any (isF bs.1[bs.1.size - 1]!) then t := true
      return some (h, t)
    match r with
    | none => continue
    | some (h, t) =>
        saw := true
        readsHead := readsHead || h
        readsTail := readsTail || t
  if !saw then
    throwError "RustGen: {n} has no usable `GenChain.cons` equation; the `chainViews` table is stale or `#forceEqns` is missing for it"
  return match readsHead, readsTail with
    | true,  true  => "BOTH"
    | true,  false => "HEAD"
    | false, true  => "TAIL"
    | false, false => "NONE"

/-- **How many LEADING elements a `GenChain` view destructures**, and whether it
    is length-restricted.

    ⚠⚠ This axis exists because the end axis cannot express it. `asLoanCancel?`
    and `asLoanCancelBlk?` match `| .cons g (.single h)` **and**
    `| .cons g (.cons h t)`: they constrain the **first two** elements and
    accept any length ≥ 2. A model that offers them a one-element chain, or that
    tests a pair other than the leading one, is wrong in a way no HEAD/TAIL tag
    can state.

    ⚠ Note this also **refutes** a claim made in review, that `asLoanCancel?`
    "matches `| .cons g (.single h)` — a chain of length exactly 2". It has a
    second, open clause; it is pairwise, not length-restricted. The generator
    says which, rather than leaving it to a reading.

    `WINDOW<k>` is the widest fixed prefix any clause destructures; `-CLOSED` is
    appended only when **every** clause is closed. -/
def viewWindow (n : Name) : MetaM String := do
  let env ← getEnv
  let mut width := 0
  let mut anyOpen := false
  for e in ← eqnNames n do
    let some ci := env.find? e | continue
    let r ← forallTelescope ci.type fun _ body => do
      let some (_, lhs, _) := body.eq? | return none
      let some scrut := lhs.getAppArgs.find? (fun a =>
        a.getAppFn.constName? == some ``BC.GenChain.cons) | return none
      let bs := consBinders scrut
      if bs.1.isEmpty then return none
      return some (if bs.2 then bs.1.size - 1 else bs.1.size, bs.2)
    match r with
    | none => continue
    | some (w, o) =>
        width := max width w
        anyOpen := anyOpen || o
  return s!"WINDOW{width}" ++ (if anyOpen then "" else "-CLOSED")


/-- **What each `Gen.as…B?` view delegates to**, enumerated from the
    environment.

    ⚠⚠ This is the fact defect M9 turns on, and it is a *routing* fact, not a
    naming one. The chain-level shape/loan/borrow families all go
    `GenChain.asX? → Gen.asXB? → ‹something›`, and only a `…F?` step sees
    through a `Gen.flip` (`| .flip g₀ => … g₀.asX? …`).

    * `asBoxB?`, `asTupleB?`, `asMutLoanB?`, `asShrLoanB?` and `asShrBorrowB?`
      delegate to their `…F?` view, so those five **do** see through one flip.
    * `asMutBorrowB?` delegates to `Gen.asMutBorrow?` — *not* to
      `Gen.asMutBorrowBlkF?`, which exists but is used elsewhere — and
      `Gen.asMutBorrow?`'s `flip` arm is a bare `none`.

    So mutable borrows are the one family that does not see through a flip. A
    model treating all six alike is wrong for five of them, which is M9; and the
    naming would have misled — `asMutBorrowBlkF?` exists, so an absence-of-name
    argument would have been false. -/
def genBDelegates : MetaM (Array (String × Array String)) := do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if s.startsWith "BorrowCheck.BC.Gen.as" && s.endsWith "B?"
        && (s.splitOn "._").length == 1 && (s.splitOn ".match_").length == 1
        && (s.splitOn "_proof").length == 1
        && (ci matches .defnInfo _ | .opaqueInfo _) then
      names := names.push n
  let mut out : Array (String × Array String) := #[]
  for n in names.qsort (·.toString < ·.toString) do
    let some v ← bodyOf n | continue
    let used := (v.getUsedConstants.filter fun u =>
      let s := u.toString
      -- Same widening as `chainViewDelegates`: `Gen.as` is a name-shape
      -- allowlist and silently drops non-`as` element views such as
      -- `Gen.mutLoanRightShift?`.
      s.startsWith "BorrowCheck.BC.Gen." && s.endsWith "?" && u != n
        && !isInternalAux s).map fun u =>
          u.toString.replace "BorrowCheck.BC." ""
    out := out.push (n.toString.replace "BorrowCheck.BC." "", used.qsort (· < ·))
  return out

/-- The first `C.casesOn` application inside `e`, for a given inductive `C`. -/
partial def findCasesApp (C : Name) (e : Expr) : Option Expr :=
  if e.isApp && e.getAppFn.constName? == some (C ++ `casesOn) then some e
  else match e with
    | .app a b => (findCasesApp C a).orElse fun _ => findCasesApp C b
    | .lam _ t b _ => (findCasesApp C t).orElse fun _ => findCasesApp C b
    | .forallE _ t b _ => (findCasesApp C t).orElse fun _ => findCasesApp C b
    | .letE _ t v b _ =>
        ((findCasesApp C t).orElse fun _ => findCasesApp C v).orElse fun _ =>
          findCasesApp C b
    | .mdata _ b => findCasesApp C b
    | .proj _ _ b => findCasesApp C b
    | _ => none

/-- **⚠⚠ Which variances a `SubtypeVT.Is…` PREDICATE admits.**

    A live Lean finding, encoded: *the skeleton's predicates assume covariant;
    the views do not.* `SubtypeVT.IsMutLoanRule` is
    `| .covariant h => h.IsMutLoanRule | _ => False` — covariant-only — while
    `SubtypeVT.descMutLoanDeadLeft?` fires at **all three** variances
    (`DESC_POLARITY_RULES`).

    ⚠ So a model predicate that mirrors one of these `Is…` predicates but is
    consulted where the *view* decides is wrong at two of three polarities —
    and, unusually for this model, in the **over**-claiming direction, which
    hides residue rather than inflating it. That is the sixth divergence class.

    An empty list means the predicate is `False` at every variance. -/
def vtPredicatePolarity (n : Name) : MetaM (Array String) := do
  let env ← getEnv
  -- ⚠ NOT `findCasesApp`: these are *pattern-matching* definitions, so they
  -- compile to a `.match_N` auxiliary rather than to `SubtypeVT.casesOn`, and
  -- looking for the `casesOn` finds nothing — every row came out empty.
  -- The equation lemmas name the scrutinee constructor directly.
  let mut out := #[]
  for e in ← eqnNames n do
    let some ci := env.find? e | continue
    let r ← forallTelescope ci.type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return none
      let isVTCtor (a : Expr) : Bool :=
        match a.getAppFn.constName? with
        | some c =>
            match env.find? c with
            | some (.ctorInfo ci') => ci'.induct == ``BC.SubtypeVT
            | _ => false
        | none => false
      let some scrut := lhs.getAppArgs.find? isVTCtor | return none
      let some ctor := scrut.getAppFn.constName? | return none
      -- a dead branch is literally `False`
      return some (ctor.getString!, countConst ``False rhs > 0 && rhs.isConstOf ``False)
    match r with
    | none => continue
    | some (c, dead) => if !dead then out := out.push c
  return out

/-- **⚠⚠ Every `Gen.as…Blk?` view that EXISTS**, enumerated from the
    environment.

    The point of this table is an **absence**, and unlike a naming argument it
    is checkable: `asMutLoanBlk?`, `asShrLoanBlk?` and `asShrBorrowBlk?` exist,
    and there is **no mutable-borrow one**.

    ⚠⚠ Since step 1 landed `Gen.asMutBorrowF?`, flip-transparency is no longer
    what distinguishes mutable borrows — all six families now reach a `…F?`
    step. What distinguishes them is that `asMutBorrowF?`'s flip arm lands on
    `Gen.asMutBorrow?`, which has **no block arm**, and no `…Blk?` view exists
    to supply one. That is why the widening claims **zero** on chains whose
    elements are `flip(subst at mutBorrow)`. -/
def genBlkViews : MetaM (Array String) := do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if s.startsWith "BorrowCheck.BC.Gen.as" && s.endsWith "Blk?"
        && (s.splitOn "._").length == 1 && (s.splitOn ".match_").length == 1
        && (s.splitOn "_proof").length == 1
        && (ci matches .defnInfo _ | .opaqueInfo _) then
      out := out.push (s.replace "BorrowCheck.BC." "")
  return out.qsort (· < ·)

/-- **⚠⚠ The `(left, right)` rule pairs `SubtypeT.pairRewrite?` CLAIMS.**

    `Gen.pairStep?` is `cancel? ∪ pairRewriteStep?`, and `pairRewriteStep?` is
    base×base only, delegating to `SubtypeT.pairRewrite?` — a **nested**
    `cases`: outer on the left rule, inner on the right. A pair in this table is
    **already moved**, so it can never witness a `NoStranded*` failure.

    ⚠⚠ A model that reproduces only the cancellation rows counts commuting
    conversions such as `shrLoanRight × shrLoan` as *stranded* when Lean claims
    them. Generated here so the row set cannot be transcribed wrongly. -/
def pairRewriteRows : MetaM (Array (String × String)) := do
  let env ← getEnv
  let some v ← bodyOf ``BC.SubtypeT.pairRewrite? | return #[]
  let some (.inductInfo iv) := env.find? ``BC.SubtypeT | return #[]
  let nIdx ← forallTelescope iv.type fun xs _ => pure (xs.size - iv.numParams)
  let off := iv.numParams + 1 + nIdx + 1
  let ctors := (← ctorsOf ``BC.SubtypeT).map (·.name)
  let some outer := findCasesApp ``BC.SubtypeT v | return #[]
  let oargs := outer.getAppArgs
  if oargs.size < off + ctors.size then return #[]
  let mut out := #[]
  for (lc, i) in ctors.zipIdx do
    let branch := oargs[off + i]!
    if isNoneBranch branch then continue
    match findCasesApp ``BC.SubtypeT branch with
    | none => continue
    | some inner =>
        let iargs := inner.getAppArgs
        if iargs.size < off + ctors.size then continue
        for (rc, j) in ctors.zipIdx do
          if !isNoneBranch iargs[off + j]! then
            out := out.push (lc, rc)
  return out

/-- **⚠⚠ Which RULE each polarity branch of a `SubtypeVT.desc…?` view reads.**

    `armPolarity` says *whether* an arm fires at a polarity. It does not say
    *what it reads there*, and that is a separate fact: the four intro/elim
    views fire at all three variances but match a **different** `SubtypeT`
    constructor at each —

    | view                   | covariant         | contravariant     |
    |------------------------|-------------------|-------------------|
    | `descMutLoanSame?`     | `mutLoanSame`     | `mutLoanDeadLeft` |
    | `descMutLoanDeadLeft?` | `mutLoanDeadLeft` | `mutLoanSame`     |

    — the intro/elim duality of chain reversal. A model that hard-codes the
    covariant rule and gates the guard on `pol == COV` reports the `sorry`
    fall-through on contravariant and invariant chains Lean claims, which is
    defect M10. `COMPOSE_ARM_POLARITY` alone could not have caught it: it
    records these arms as `"any"`, which is true and not enough.

    Read off the body: the `SubtypeT` constructors each `Variance.casesOn`
    branch mentions. A branch that mentions none is inactive. -/
def descRules (n : Name) : MetaM (Array (String × Array String)) := do
  let env ← getEnv
  let some v ← bodyOf n | return #[]
  -- ⚠ these views case on `SubtypeVT`, whose three constructors ARE the three
  -- variances — not on `Variance`, so `findVarianceCases` finds nothing.
  let some c := findCasesApp ``BC.SubtypeVT v | return #[]
  -- `SubtypeVT` has no parameters: every one of its six arguments is an index.
  -- Compute the alternative offset rather than assume it — reading from the end
  -- is the trap `armPolarity` documents, since `cases` re-applies reverted
  -- hypotheses after the alternatives.
  let some (.inductInfo iv) := env.find? ``BC.SubtypeVT | return #[]
  let nIdx ← forallTelescope iv.type fun xs _ => pure (xs.size - iv.numParams)
  let off := iv.numParams + 1 + nIdx + 1
  let args := c.getAppArgs
  if args.size < off + 3 then return #[]
  let labels := #["covariant", "contravariant", "invariant"]
  let branches := #[args[off]!, args[off + 1]!, args[off + 2]!]
  -- The rule is decided by the *inner* `SubtypeT.casesOn`: exactly the
  -- alternatives that are not literally `none`.  ⚠ `getUsedConstants` on the
  -- branch is far too coarse — the elaborated term mentions every `SubtypeT`
  -- constructor, so that reading reports all nineteen and says nothing.
  let some (.inductInfo sv) := env.find? ``BC.SubtypeT | return #[]
  let nSIdx ← forallTelescope sv.type fun xs _ => pure (xs.size - sv.numParams)
  let sOff := sv.numParams + 1 + nSIdx + 1
  let ctors := (← ctorsOf ``BC.SubtypeT).map (·.name)
  let mut out := #[]
  for (l, b) in labels.zip branches do
    let rules :=
      if isNoneBranch b then #[] else
        match findCasesApp ``BC.SubtypeT b with
        | none => #[]
        | some ic =>
            let ia := ic.getAppArgs
            if ia.size < sOff + ctors.size then #[] else
              (ctors.zipIdx.filterMap fun (c, i) =>
                if isNoneBranch ia[sOff + i]! then none else some c)
    out := out.push (l, rules)
  return out

/-- **Every `SubtypeVT.…?` view in the environment**, sorted.

    ⚠ An *environment scan*, not a curated list, and that is the point:
    `DESC_POLARITY_RULES` covers six hand-named `desc…?` views, and the other
    nine views' rule domains were hand-transcribed into `subtype-trans` and
    therefore unchecked. A curated list cannot notice a tenth view being added.

    ⚠ The `._` / `.match_` / `_proof` filters are kept — they are what stop
    equation-lemma noise entering the table — and the result is **sorted**,
    because `env.constants.fold` has no stable order and an unsorted table would
    produce a spurious `--check` failure on every rebuild. -/
def subtypeVTViews : MetaM (Array Name) := do
  let env ← getEnv
  let acc := env.constants.fold (init := #[]) fun acc n _ =>
    let s := n.toString
    if s.startsWith "BorrowCheck.BC.SubtypeVT." && s.endsWith "?" && !isInternalAux s
    then acc.push n else acc
  return acc.qsort (·.toString < ·.toString)

/-- **The rule domain of every `SubtypeVT` view, per polarity.**

    ⛔ The never-silent contract of `armViews` (see its docstring) applies here
    too, and the distinction it protects is real:

    * `descRules` returning **three rows**, some with an empty rule list, means
      *those branches are inactive* — a positive statement;
    * `descRules` returning **no rows at all** means the *extraction failed*
      (no body, or no `SubtypeVT.casesOn` in it). Emitting nothing for such a
      view would silently drop it from the table and the model's hand
      transcription would go on being unchecked — exactly the `composeAdt`
      failure one level up.

    So a view the extraction cannot read is emitted with an explicit status
    rather than dropped:

    * `delegates` — the view does not case on `SubtypeT` itself; it hands off to
      the `SubtypeT`-level view of the same name (`SubtypeVT.asBox?` is
      `| .covariant h => h.asBox?`). The row names the delegates, so the chain
      continues rather than stopping. ⭐ Same resolution `armViews` does for
      `composeAdt`, one level down.
    * `UNRESOLVED` — neither readable nor delegating. `tests/lean_facts.rs`
      rejects it. -/
def viewRuleDomain : MetaM (Array (String × String × Array String)) := do
  let mut out := #[]
  for v in ← subtypeVTViews do
    let nm := v.toString.replace "BorrowCheck.BC.SubtypeVT." ""
    let rows ← descRules v
    if rows.isEmpty then
      let dels ← match ← bodyOf v with
        | none => pure #[]
        | some b => pure <| (b.getUsedConstants.filter fun u =>
              u.toString.startsWith "BorrowCheck.BC.SubtypeT." && u.toString.endsWith "?"
                && !isInternalAux u.toString).map fun u =>
                  u.toString.replace "BorrowCheck.BC." ""
      let dels := dels.qsort (· < ·)
      if dels.isEmpty then
        out := out.push (nm, "UNRESOLVED", #[])
      else
        out := out.push (nm, "delegates", dels)
    else
      for (pol, rules) in rows do
        out := out.push (nm, pol, rules)
  return out

/-- Non-recursive definitions whose bodies are facts the model must agree with:
    what `comp₁` *is*, and what a forgettability state's node list *is*. -/
def defs : List Name :=
  [ ``BC.DerivSkel.card, ``BC.GenChain.comp₁,
    ``BC.ForgetState.nodes, ``BC.ForgetState.comp₁ ]

open Elab Command in
/-- Force the equation lemmas of `f` into this module's environment, so that
    `eqnNames` finds them in the `.olean` and the executable never has to run
    the equation compiler. Elaboration-time only; emits no declaration of its
    own beyond the equations Lean already derives on demand. -/
elab "#forceEqns " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let _ ← liftTermElabM <| Meta.getEqnsFor? n

#forceEqns BC.Gen.nodes
#forceEqns BC.Gen.declSize
#forceEqns BC.Gen.mass
#forceEqns BC.Gen.npromoAt
#forceEqns BC.Gen.realSize
#forceEqns BC.GenChain.nodes
#forceEqns BC.GenChain.decl
#forceEqns BC.GenChain.mass
#forceEqns BC.GenChain.npromoAt
#forceEqns BC.GenChain.declSize
#forceEqns BC.Gen.npromo
#forceEqns BC.Gen.roots
#forceEqns BC.Gen.Bridging
#forceEqns BC.Gen.HasUnfoldBase
#forceEqns BC.Gen.NoDeclSub
#forceEqns BC.Gen.baseCharge
#forceEqns BC.Gen.asAdtArg?
#forceEqns BC.Gen.asAdtField?
#forceEqns BC.Gen.asAdtHeader?
#forceEqns BC.Gen.asBoxLeF?
#forceEqns BC.Gen.asBoxF?
#forceEqns BC.Gen.asBoxB?
#forceEqns BC.Gen.asMutBorrow?
#forceEqns BC.Gen.pairStep?
#forceEqns BC.Gen.asMutLoanF?
#forceEqns BC.Gen.asShrBorrowF?
#forceEqns BC.Gen.asShrLoanF?
#forceEqns BC.Gen.asTupleLeF?
#forceEqns BC.Gen.denote
#forceEqns BC.Gen.flipCount
#forceEqns BC.Gen.isRefl?
#forceEqns BC.Gen.mono
#forceEqns BC.SubtypeVT.IsMutLoanRule
#forceEqns BC.SubtypeVT.IsShrLoanRule
#forceEqns BC.SubtypeVT.IsUnfold

/-! ### The chain views the dispatch guards on

Their `cons` equations are what `viewReads` classifies. Forced here for the
same reason as everything else above: the executable must never run the
equation compiler. -/

#forceEqns BC.GenChain.asMutLoanRight?
#forceEqns BC.GenChain.asMutLoanRightFirst?
#forceEqns BC.GenChain.asMutLoan?
#forceEqns BC.GenChain.asShrLoan?
#forceEqns BC.GenChain.asMutLoanSame?
#forceEqns BC.GenChain.asShrLoanRight?
#forceEqns BC.GenChain.asMutLoanDeadLeft?
#forceEqns BC.GenChain.asShrLoanDeadLeft?
#forceEqns BC.GenChain.asBox?
#forceEqns BC.GenChain.asTuple?
#forceEqns BC.GenChain.asMutBorrow?
#forceEqns BC.GenChain.asShrBorrow?
#forceEqns BC.GenChain.asAdtField?
#forceEqns BC.GenChain.asAdtArg?
#forceEqns BC.GenChain.asLoanCancel?
#forceEqns BC.GenChain.asLoanCancelBlk?
#forceEqns BC.GenChain.forgetGateFront?
#forceEqns BC.GenChain.forgetGateBack?

/-- The chain views whose end-reading is emitted as `CHAIN_VIEW_READS`. -/
def chainViews : List Name :=
  [ ``BC.GenChain.asMutLoanRight?, ``BC.GenChain.asMutLoanRightFirst?,
    ``BC.GenChain.asMutLoan?, ``BC.GenChain.asShrLoan?,
    ``BC.GenChain.asMutLoanSame?, ``BC.GenChain.asShrLoanRight?,
    ``BC.GenChain.asMutLoanDeadLeft?, ``BC.GenChain.asShrLoanDeadLeft?,
    ``BC.GenChain.asBox?, ``BC.GenChain.asTuple?,
    ``BC.GenChain.asMutBorrow?, ``BC.GenChain.asShrBorrow?,
    ``BC.GenChain.asAdtField?, ``BC.GenChain.asAdtArg?,
    ``BC.GenChain.asLoanCancel?, ``BC.GenChain.asLoanCancelBlk?,
    ``BC.GenChain.forgetGateFront?, ``BC.GenChain.forgetGateBack? ]

/-- **⚠⚠ The narrow / wide / `…F?` triple, per CHAIN view.**

    The project's most productive source of false conclusions is *confusing a
    narrow view with the wide view the dispatch actually calls*: four
    independent appearances, twice in Lean docstrings and twice in the model
    (M1, M2, M3 here). A tag recording only *which end* a view reads cannot
    catch any of them, because they are all about **which layer of the view
    stack is being mirrored**.

    So, for every `GenChain` view the dispatch guards on, this records the
    element-level `Gen.*?` views it calls **and each delegate's `flip` clause
    shape**. `Transparent`/`Rec1` mean the delegate reads *through* a
    `Gen.flip`; `no-flip-clause` means it has no per-constructor `flip`
    equation to classify (either it delegates onward through a catch-all, or it
    is a single tactic block).

    Read the chain view's row and you can answer, mechanically: *which* view
    does the dispatch actually reach, and does it see through a flip? -/
def chainViewDelegates : MetaM (Array (String × Array (String × String))) := do
  let env ← getEnv
  let mut out := #[]
  for v in chainViews do
    -- ⚠ NOT `bodyOf`: for a structurally recursive view the body is a `brecOn`
    -- whose match arms live in a separate `.match_N` auxiliary, so the
    -- delegates are invisible there and every recursive row came out EMPTY.
    -- The equation lemmas are stated in terms of the view itself and do show
    -- them.
    let mut used : Array Name := #[]
    for e in ← eqnNames v do
      let some ci := env.find? e | continue
      let r ← forallTelescope ci.type fun _ body => do
        let some (_, _, rhs) := body.eq? | return #[]
        return rhs.getUsedConstants
      used := used ++ r
    let dels := (used.filter fun u =>
      let s := u.toString
      -- ⛔ NOT `Gen.as`. The prefix `BorrowCheck.BC.Gen.as` is a name-shape
      -- allowlist of exactly the class that made `armViews` blind: it drops
      -- `Gen.pairStep?` and `Gen.pairContractBlk?`, which are the element
      -- views `asLoanCancel?` / `asLoanCancelBlk?` actually match on, and both
      -- rows came out `&[]` — reading as "these two views delegate to
      -- nothing". RULE 65: the delegate is whatever the equation body calls.
      -- Any element-level `Gen` view (trailing `?`) qualifies.
      s.startsWith "BorrowCheck.BC.Gen." && s.endsWith "?"
        && !isInternalAux s
        && (env.find? u matches some (.defnInfo _) | some (.opaqueInfo _)))
    let mut rows := #[]
    let mut seen : Array Name := #[]
    for d in dels.qsort (·.toString < ·.toString) do
      if seen.contains d then continue
      seen := seen.push d
      let shape ← try
        match ← flipClauseOf d with
        | some c => pure c.shape
        | none => pure "no-flip-clause"
      catch _ => pure "no-flip-clause"
      rows := rows.push (d.toString.replace "BorrowCheck.BC." "", shape)
    -- ⛔ Never emit a silent `&[]`: a chain view that reaches no element view
    -- would read as "the dispatch stops here", which is the false-negative
    -- shape this table exists to prevent.
    if rows.isEmpty then
      throwError "RustGen: chain view {v} resolved to NO element-level delegate.\n\
        Emitting `&[]` would read as `this view calls no `Gen` view`, which is \
        indistinguishable from the extraction having missed them (that is how \
        `asLoanCancel?` sat empty). Widen the delegate criterion, or state the \
        emptiness explicitly."
    out := out.push (v.toString.replace "BorrowCheck.BC." "", rows)
  return out


/-- The tuple-valued measure keys. -/
def keys : List (String × Name) :=
  [ ("GenChain.measure", ``BC.GenChain.measure),
    ("Gen.measure", ``BC.Gen.measure),
    ("ForgetState.measure", ``BC.ForgetState.measure) ]

private def esc (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

private def rustStrList (xs : Array String) : String :=
  "&[" ++ String.intercalate ", " (xs.toList.map (fun s => "\"" ++ esc s ++ "\"")) ++ "]"

/-- Render the whole facts file. -/
def render : MetaM String := do
  let mut o : Array String := #[]
  o := o.push "//! GENERATED BY `lake exe subtype-trans` — DO NOT EDIT.\n\
    //!\n\
    //! Facts read out of the Lean development, for the hand-written model to\n\
    //! check itself against.  Regenerate with `make lean-rust`; the checked-in\n\
    //! copy must be identical to the regenerated one (`make lean-rust-check`).\n\
    //!\n\
    //! Every table here is *asked of Lean*, never transcribed.\n\
    \n\
    /// A constructor name and its number of non-parameter fields.\n\
    pub type Ctor = (&'static str, usize);\n\
    \n\
    /// One clause of a structural measure: constructor, shape, Lean RHS.\n\
    ///\n\
    /// `Transparent` marks a clause that passes straight through the wrapper —\n\
    /// the model must *unflip* before measuring.  `Split` marks a clause that\n\
    /// charges two sub-elements.  `Zero` contributes nothing.\n\
    pub type Clause = (&'static str, &'static str, &'static str);\n\
    \n\
    /// One premise: judgement, whether it is an indexed family, argument slots.\n\
    pub type LeanPremise = (&'static str, bool, &'static [&'static str], &'static str);\n\
    \n\
    /// One inference rule: constructor, left endpoint head, right endpoint head,\n\
    /// premises.\n\
    pub type LeanRule = (&'static str, &'static str, &'static str, &'static [LeanPremise]);\n"
  -- constructor sets
  for (tag, n) in inductives do
    let cs ← ctorsOf n
    let body := String.intercalate ", "
      (cs.toList.map fun c => "(\"" ++ c.name ++ "\", " ++ toString c.arity ++ ")")
    o := o.push s!"/// Constructors of Lean `{n}`.\n\
      pub const {tag}_CTORS: &[Ctor] = &[{body}];\n"
  -- measures
  for f in measures do
    let cs ← clausesOf f
    let tag := (f.toString.replace "BorrowCheck.BC." "" |>.replace "." "_").toUpper
    let body := String.intercalate ",\n    "
      (cs.toList.map fun c =>
        "(\"" ++ c.ctor ++ "\", \"" ++ c.shape ++ "\", \"" ++ esc c.rhs ++ "\")")
    o := o.push s!"/// Clauses of Lean `{f}`.\n\
      pub const {tag}_CLAUSES: &[Clause] = &[\n    {body}];\n"
  -- every function over `Gen` with a `flip` clause
  let mut flipRows : Array String := #[]
  for f in flipFns do
    let some c ← flipClauseOf f
      | throwError "RustGen: {f} has no `flip` clause; the `flipFns` table is stale"
    flipRows := flipRows.push
      ("(\"" ++ f.toString.replace "BorrowCheck.BC." "" ++ "\", \"" ++ c.shape ++ "\")")
  o := o.push
    ("/// Every function over `Gen` that has a `flip` clause, and what that\n\
      /// clause does.  `Transparent` means the function reads straight through\n\
      /// `Gen.flip`, so the model must `unflip` before applying its analogue.\n\
      pub const GEN_FLIP_CLAUSES: &[(&'static str, &'static str)] = &[\n    "
      ++ String.intercalate ",\n    " flipRows.toList ++ "];\n")
  -- non-recursive definitions the model must agree with
  let mut defRows : Array String := #[]
  for n in defs do
    let some v ← bodyOf n | throwError "RustGen: {n} has no body"
    let pp ← lambdaTelescope v fun _ body => do return (← ppE body)
    defRows := defRows.push
      ("(\"" ++ n.toString.replace "BorrowCheck.BC." "" ++ "\", \"" ++ esc pp ++ "\")")
  o := o.push
    ("/// Non-recursive definitions the model must agree with: what `comp₁` *is*.\n\
      pub const DEFS: &[(&'static str, &'static str)] = &[\n    "
      ++ String.intercalate ",\n    " defRows.toList ++ "];\n")
  -- keys
  let mut keyRows : Array String := #[]
  for (label, n) in keys do
    let comps ← keyComponents n
    keyRows := keyRows.push ("(\"" ++ label ++ "\", " ++ rustStrList comps ++ ")")
  o := o.push
    ("/// Tuple-valued measure keys, read off the definitions.\n\
      pub const MEASURE_KEYS: &[(&'static str, &'static [&'static str])] = &[\n    "
      ++ String.intercalate ",\n    " keyRows.toList ++ "];\n")
  -- the live fuel key
  let fb ← fuelBounds ``BC.composeFuel
  o := o.push
    ("/// The key `composeFuel` is *actually* ordered by: the left-hand sides of\n\
      /// its `≤ nᵢ` fuel hypotheses, in signature order.\n\
      pub const COMPOSE_FUEL_KEY: &[&'static str] = " ++ rustStrList fb ++ ";\n")
  -- the F-phase key, off `forgetDispatch`'s `ForgetRec` argument
  let fk ← recKeyOf ``BC.forgetDispatch ``BC.ForgetRec
  o := o.push
    ("/// The `F`-phase key, read off the `ForgetRec` argument in\n\
      /// `forgetDispatch`'s signature.  Four components, `ForgetState.comp₁`\n\
      /// first — the component a module comment once dropped.\n\
      pub const FORGET_REC_KEY: &[&'static str] = " ++ rustStrList fk ++ ";\n")
  -- dispatch arms
  let comp ← armsOf ``BC.composeFuel fun u =>
    u.toString.startsWith "BorrowCheck.BC.compose"
      && (u.toString.splitOn "._").length == 1
      && (u.toString.splitOn ".match_").length == 1
  o := o.push
    ("/// `composeFuel`'s dispatch arms, in order.  Read from `composeFuel._unary`:\n\
      /// scanning `composeFuel` itself yields zero arms.\n\
      pub const COMPOSE_ARMS: &[&'static str] = "
      ++ rustStrList (comp.map (·.getString!)) ++ ";\n")
  let forg ← armsOf ``BC.forgetDispatch fun u =>
    u.toString.startsWith "BorrowCheck.BC.forget"
      && (u.toString.splitOn "._").length == 1
      && (u.toString.splitOn ".match_").length == 1
  o := o.push
    ("/// `forgetDispatch`'s arms, in order.\n\
      pub const FORGET_ARMS: &[&'static str] = "
      ++ rustStrList (forg.map (·.getString!)) ++ ";\n")
  -- per-arm polarity and guards
  let mut polRows : Array String := #[]
  for a in comp do
    let pol ← armPolarity a
    let views ← armViews comp a
    polRows := polRows.push
      ("(\"" ++ a.getString! ++ "\", \"" ++ pol ++ "\", " ++ rustStrList views ++ ")")
  o := o.push
    ("/// **Per `composeFuel` arm: the polarities it can fire at, and the views it\n\
      /// guards on.**\n\
      ///\n\
      /// Polarity is *not* in an arm's signature — every arm is polymorphic in\n\
      /// `p : Variance`. It is in the body, as a `cases p` whose inactive\n\
      /// branches are literally `none`. `any` means the arm does not case on\n\
      /// the polarity at all.\n\
      ///\n\
      /// This is what makes a polarity-restricted arm a *distinct obligation*\n\
      /// rather than one member of a \"gate family\": a model that can only build\n\
      /// covariant chains cannot reach the `contravariant` and `invariant` rows\n\
      /// at all, and without this table that is invisible.\n\
      pub const COMPOSE_ARM_POLARITY: &[(&'static str, &'static str, &'static [&'static str])] = &[\n    "
      ++ String.intercalate ",\n    " polRows.toList ++ "];\n")
  -- ⚠⚠ which END of the chain each view constrains, read off the `cons` BODY
  let mut readRows : Array String := #[]
  let mut winRows : Array String := #[]
  for v in chainViews do
    let tag ← viewReads v
    let win ← viewWindow v
    let nm := v.toString.replace "BorrowCheck.BC." ""
    readRows := readRows.push ("(\"" ++ nm ++ "\", \"" ++ tag ++ "\")")
    winRows := winRows.push ("(\"" ++ nm ++ "\", \"" ++ win ++ "\")")
  o := o.push
    ("/// **Which END of the chain each `GenChain` view constrains**, derived\n\
      /// from the view's `cons` EQUATION BODY — not from its name.\n\
      ///\n\
      /// ⚠⚠ The name is not a reliable guide, and a previous anti-drift check\n\
      /// used it as one. `GenChain.asMutLoanRight?` reads **both** ends: its\n\
      /// `cons` arm recurses into the tail and, on failure, falls to §64's\n\
      /// \"row 3\", `match g.asMutLoanRightLast?, t.asMutLoan?`, which gates at\n\
      /// the **head**. Its name implies neither end, so a suffix-based\n\
      /// classifier calls it `SCAN` and any \"no arm reads both ends\"\n\
      /// invariant passes vacuously — which is exactly how defect M5 survived.\n\
      ///\n\
      /// `BOTH` is also the honest answer for a uniform structural walk such\n\
      /// as `GenChain.asMutLoan?`: it constrains both ends, so a model that\n\
      /// tests only one of them is wrong for it too.\n\
      pub const CHAIN_VIEW_READS: &[(&'static str, &'static str)] = &[\n    "
      ++ String.intercalate ",\n    " readRows.toList ++ "];\n")
  o := o.push
    ("/// **How many LEADING elements each `GenChain` view destructures**, and\n\
      /// whether it is length-restricted.\n\
      ///\n\
      /// ⚠⚠ A second axis, because the end axis cannot express this.\n\
      /// `asLoanCancel?` / `asLoanCancelBlk?` match `| .cons g (.single h)`\n\
      /// **and** `| .cons g (.cons h t)`: they constrain the **first two**\n\
      /// elements and accept any length >= 2. A model that tests a pair other\n\
      /// than the leading one is wrong in a way no HEAD/TAIL tag can state.\n\
      ///\n\
      /// ⚠ This also refutes a claim made in review, that `asLoanCancel?` is\n\
      /// \"a chain of length exactly 2\". It has a second, open clause. The\n\
      /// generator says which, rather than leaving it to a reading.\n\
      ///\n\
      /// `-CLOSED` appears only when EVERY clause is closed.\n\
      pub const CHAIN_VIEW_WINDOW: &[(&'static str, &'static str)] = &[\n    "
      ++ String.intercalate ",\n    " winRows.toList ++ "];\n")
  -- ⚠⚠ the ROUTING fact that M9 turns on, enumerated from the environment
  let bdel ← genBDelegates
  let bdelRows := bdel.map fun (n, us) =>
    "(\"" ++ n ++ "\", " ++ rustStrList us ++ ")"
  o := o.push
    ("/// **What each `Gen.as…B?` view delegates to**, enumerated from the Lean\n\
      /// environment — not curated.\n\
      ///\n\
      /// ⚠⚠ Defect M9 turns on a *routing* fact, not a naming one. The\n\
      /// chain-level shape/loan/borrow families all go `GenChain.asX? →\n\
      /// Gen.asXB? → ‹something›`, and only a `…F?` step sees through a\n\
      /// `Gen.flip` (`| .flip g₀ => … g₀.asX? …`).\n\
      ///\n\
      /// `asBoxB?`, `asTupleB?`, `asMutLoanB?`, `asShrLoanB?` and\n\
      /// `asShrBorrowB?` delegate to their `…F?` view, so those five **do** see\n\
      /// through one flip. `asMutBorrowB?` delegates to `Gen.asMutBorrow?` —\n\
      /// *not* to `Gen.asMutBorrowBlkF?`, which exists but is used elsewhere —\n\
      /// and `Gen.asMutBorrow?`'s `flip` arm is a bare `none`.\n\
      ///\n\
      /// ⚠ Note the naming would have misled: `Gen.asMutBorrowBlkF?` **does**\n\
      /// exist, so an \"there is no F-view for mutBorrow\" argument would have\n\
      /// been false. The routing is what decides.\n\
      pub const GEN_B_DELEGATES: &[(&'static str, &'static [&'static str])] = &[\n    "
      ++ String.intercalate ",\n    " bdelRows.toList ++ "];\n")
  -- ⚠⚠ the narrow/wide/…F? triple, per chain view
  let cvd ← chainViewDelegates
  let cvdRows := cvd.map fun (n, ds) =>
    "(\"" ++ n ++ "\", &[" ++ String.intercalate ", "
      (ds.toList.map fun (d, sh) => "(\"" ++ d ++ "\", \"" ++ sh ++ "\")") ++ "])"
  o := o.push
    ("/// **⚠⚠ The narrow / wide / `…F?` triple, per CHAIN view.**\n\
      ///\n\
      /// The project's most productive source of false conclusions is\n\
      /// *confusing a narrow view with the wide view the dispatch actually\n\
      /// calls* — four independent appearances, twice in Lean docstrings and\n\
      /// twice in this model. A tag recording only *which end* a view reads\n\
      /// cannot catch any of them: they are about **which layer of the view\n\
      /// stack is being mirrored**.\n\
      ///\n\
      /// Per `GenChain` view: the element-level `Gen.*?` views it calls, and\n\
      /// **each delegate's `flip` clause shape**. `Transparent`/`Rec1` mean the\n\
      /// delegate reads *through* a `Gen.flip`; `no-flip-clause` means it has\n\
      /// no per-constructor `flip` equation to classify.\n\
      ///\n\
      /// ⚠ Whenever a view name appears, this table answers: which of the\n\
      /// narrow / wide / `…F?` triple is it, and which does the dispatch reach?\n\
      pub const CHAIN_VIEW_DELEGATES: &[(&'static str, &'static [(&'static str, &'static str)])] = &[\n    "
      ++ String.intercalate ",\n    " cvdRows.toList ++ "];\n")
  -- ⚠⚠ the skeleton predicates: covariant-only, where the views are not
  let vtPreds : List Name :=
    [ ``BC.SubtypeVT.IsMutLoanRule, ``BC.SubtypeVT.IsShrLoanRule,
      ``BC.SubtypeVT.IsUnfold ]
  let mut vpRows : Array String := #[]
  for q in vtPreds do
    let pols ← vtPredicatePolarity q
    vpRows := vpRows.push
      ("(\"" ++ (q.toString.replace "BorrowCheck.BC.SubtypeVT." "") ++ "\", "
        ++ rustStrList pols ++ ")")
  o := o.push
    ("/// **⚠⚠ Which variances a `SubtypeVT.Is…` PREDICATE admits.**\n\
      ///\n\
      /// *The skeleton's predicates assume covariant; the views do not.*\n\
      /// `IsMutLoanRule` is `| .covariant h => … | _ => False`, while\n\
      /// `descMutLoanDeadLeft?` fires at all three variances\n\
      /// (`DESC_POLARITY_RULES`).\n\
      ///\n\
      /// ⚠ A model predicate mirroring one of these but consulted where the\n\
      /// *view* decides is wrong at two of three polarities — and in the\n\
      /// **over**-claiming direction, which HIDES residue instead of inflating\n\
      /// it. That is the one direction this model's known bias does not cover.\n\
      pub const VT_PREDICATE_POLARITY: &[(&'static str, &'static [&'static str])] = &[\n    "
      ++ String.intercalate ",\n    " vpRows.toList ++ "];\n")
  -- ⚠⚠ the ABSENCE that now explains the whole of §A
  let blkv ← genBlkViews
  o := o.push
    ("/// **Every `Gen.as…Blk?` view that exists**, enumerated from the Lean\n\
      /// environment — not curated.\n\
      ///\n\
      /// ⚠⚠ The point is an **absence**. `asMutLoanBlk?`, `asShrLoanBlk?` and\n\
      /// `asShrBorrowBlk?` exist; there is **no mutable-borrow one**.\n\
      ///\n\
      /// Since step 1 landed `Gen.asMutBorrowF?`, flip-transparency no longer\n\
      /// distinguishes mutable borrows — all six families reach a `…F?` step.\n\
      /// What distinguishes them is that `asMutBorrowF?`'s flip arm lands on\n\
      /// `Gen.asMutBorrow?`, which has **no block arm**. That is why the\n\
      /// widening claims ZERO on `flip(subst at mutBorrow)` chains.\n\
      pub const GEN_BLK_VIEWS: &[&'static str] = " ++ rustStrList blkv ++ ";\n")
  -- ⚠⚠ the pair-rewrite rows: pairs that are ALREADY MOVED
  let prr ← pairRewriteRows
  let prrRows := prr.map fun (l, r) => "(\"" ++ l ++ "\", \"" ++ r ++ "\")"
  o := o.push
    ("/// **The `(left, right)` rule pairs `SubtypeT.pairRewrite?` claims.**\n\
      ///\n\
      /// `Gen.pairStep?` = `cancel?` ∪ `pairRewriteStep?`, and the latter is\n\
      /// base×base only, delegating here. A pair in this table is **already\n\
      /// moved**, so it can never witness a `NoStranded*` failure.\n\
      ///\n\
      /// ⚠⚠ A model reproducing only the CANCELLATION rows counts commuting\n\
      /// conversions — `shrLoanRight × shrLoan` among them — as *stranded*\n\
      /// where Lean claims them, inflating the pair-step work queue.\n\
      pub const PAIR_REWRITE_ROWS: &[(&'static str, &'static str)] = &[\n    "
      ++ String.intercalate ",\n    " prrRows.toList ++ "];\n")
  -- ⚠⚠ the polarity DUALITY that M10 turned on
  let descViews : List Name :=
    [ ``BC.SubtypeVT.descMutLoanSame?, ``BC.SubtypeVT.descShrLoanRight?,
      ``BC.SubtypeVT.descMutLoanDeadLeft?, ``BC.SubtypeVT.descShrLoanDeadLeft?,
      ``BC.SubtypeVT.descMutLoanRight?, ``BC.SubtypeVT.descMutLoanRightFirst? ]
  let mut drRows : Array String := #[]
  for d in descViews do
    for (pol, rules) in ← descRules d do
      drRows := drRows.push
        ("(\"" ++ (d.toString.replace "BorrowCheck.BC.SubtypeVT." "") ++ "\", \""
          ++ pol ++ "\", " ++ rustStrList rules ++ ")")
  o := o.push
    ("/// **Which RULE each polarity branch of a `SubtypeVT.desc…?` view reads.**\n\
      ///\n\
      /// ⚠⚠ `COMPOSE_ARM_POLARITY` says *whether* an arm fires at a polarity.\n\
      /// It does not say *what it reads there* — and the four intro/elim views\n\
      /// fire at all three variances while matching a **different** rule at\n\
      /// each, the intro/elim duality of chain reversal:\n\
      ///\n\
      /// ```text\n\
      /// descMutLoanSame?     : cov mutLoanSame     con mutLoanDeadLeft\n\
      /// descMutLoanDeadLeft? : cov mutLoanDeadLeft con mutLoanSame\n\
      /// ```\n\
      ///\n\
      /// A model that hard-codes the covariant rule and gates on `pol == COV`\n\
      /// reports the `sorry` fall-through on contravariant and invariant chains\n\
      /// Lean claims. That is defect M10, and `COMPOSE_ARM_POLARITY` could not\n\
      /// have caught it: it records these arms as `\"any\"`, which is true and\n\
      /// not enough.\n\
      ///\n\
      /// An empty rule list means the branch is inactive (`none`).\n\
      pub const DESC_POLARITY_RULES: &[(&'static str, &'static str, &'static [&'static str])] = &[\n    "
      ++ String.intercalate ",\n    " drRows.toList ++ "];\n")
  -- ⭐ the SAME extraction, over EVERY `SubtypeVT` view rather than six
  let vrd ← viewRuleDomain
  let vrdRows := vrd.map fun (v, pol, rules) =>
    "(\"" ++ v ++ "\", \"" ++ pol ++ "\", " ++ rustStrList rules ++ ")"
  o := o.push
    ("/// **⭐ Which `SubtypeT` constructors each `SubtypeVT.…?` view reads, per\n\
      /// polarity.**  The generalisation of `DESC_POLARITY_RULES` from the six\n\
      /// hand-named `desc…?` views to **every** `SubtypeVT` view in the\n\
      /// environment.\n\
      ///\n\
      /// ⚠⚠ Why this table exists. The link from a `composeFuel` arm to the\n\
      /// `SubtypeT` constructors it can serve is **four levels deep**:\n\
      ///\n\
      /// ```text\n\
      /// composeForgetGate\n\
      ///   → GenChain.forgetGateBackOr?    (COMPOSE_ARM_POLARITY)\n\
      ///   → GenChain.forgetGateBack?      (CHAIN_VIEW_READS / …_DELEGATES)\n\
      ///   → Gen.asForgetGate?             (CHAIN_VIEW_DELEGATES)\n\
      ///   → SubtypeVT.asForgetGate?       ⛔ its rule domain was recorded NOWHERE\n\
      /// ```\n\
      ///\n\
      /// Levels 1-3 were generated; level 4 was covered only for the six\n\
      /// `desc…?` views, so the other nine — including `asForgetGate?`, which\n\
      /// decides whether `bot` / `mutBorrowDeadRight` / `shrBorrowDeadRight`\n\
      /// are served at all — were **hand-transcribed** into `subtype-trans` and\n\
      /// unchecked. RULE 65 says the construct → arm correspondence comes from\n\
      /// the view an arm matches on; this is the last level of that chain.\n\
      ///\n\
      /// An empty rule list means the branch is inactive (`none`) — a positive\n\
      /// statement. ⛔ Two non-polarity statuses exist and both are loud:\n\
      /// `delegates` means the view hands off to the named `SubtypeT.…?` views\n\
      /// rather than casing on `SubtypeT` itself (so the chain continues one\n\
      /// level down), and `UNRESOLVED` means neither — `tests/lean_facts.rs`\n\
      /// rejects the latter. Neither is ever a silent omission.\n\
      pub const VIEW_RULE_DOMAIN: &[(&'static str, &'static str, &'static [&'static str])] = &[\n    "
      ++ String.intercalate ",\n    " vrdRows.toList ++ "];\n")
  -- premise families of the ADT-family rules
  let mut premRows : Array String := #[]
  for r in adtRules do
    let ps ← ctorPremises r
    let body := String.intercalate ", "
      (ps.toList.map fun (nm, k) => "(\"" ++ esc nm ++ "\", \"" ++ k ++ "\")")
    premRows := premRows.push
      ("(\"" ++ r.toString.replace "BorrowCheck.BC." "" ++ "\", &[" ++ body ++ "])")
  o := o.push
    ("/// **Which premises each ADT-family rule admits.**\n\
      ///\n\
      /// `family` marks an indexed premise family (`∀ i, i < n → …`); `scalar`\n\
      /// is everything else. The three fall-through rows — `[introduction,\n\
      /// block]`, `[gate, block]`, `[block, elimination]` — arise from the same\n\
      /// descent and differ only in *which* of these premises is chosen, so this\n\
      /// table is the enumeration those rows range over.\n\
      pub const ADT_RULE_PREMISES: &[(&'static str, &'static [(&'static str, &'static str)])] = &[\n    "
      ++ String.intercalate ",\n    " premRows.toList ++ "];\n")
  -- the inference rules themselves
  for (tag, ind) in [("SUBTYPE", ``BC.Subtype), ("FORGETTABLE", ``BC.Forgettable)] do
    let rs ← ruleSpecs ind
    let rows := rs.toList.map fun r =>
      let ps := String.intercalate ", " (r.premises.toList.map fun p =>
        "(\"" ++ esc p.kind ++ "\", " ++ (if p.family then "true" else "false")
          ++ ", &[" ++ String.intercalate ", " (p.args.toList.map (fun a => "\"" ++ a ++ "\""))
          ++ "], \"" ++ esc p.ctx ++ "\")")
      "(\"" ++ r.ctor ++ "\", \"" ++ r.lhs ++ "\", \"" ++ r.rhs ++ "\", &[" ++ ps ++ "])"
    o := o.push
      ("/// **The inference rules of Lean `" ++ ind.toString ++ "`.**\n\
        ///\n\
        /// Per rule: the head constructor of each endpoint, then each premise as\n\
        /// (judgement, is-an-indexed-family, argument slots).\n\
        ///\n\
        /// Slots name *where an argument sits in the conclusion*: `L`n` is the\n\
        /// n-th argument of the left endpoint, `R`n` the right. So a premise\n\
        /// listed `[\"R1\", \"L1\"]` is **reversed** — it compares the right\n\
        /// endpoint's slot against the left's. That is the orientation the model\n\
        /// has to reproduce, and the reason it is checkable at all is that the\n\
        /// judgements use equality premises rather than dependent indices.\n\
        pub const " ++ tag ++ "_RULES: &[LeanRule] = &[\n    "
        ++ String.intercalate ",\n    " rows ++ "];\n")
  return String.intercalate "\n" o.toList

end BorrowCheck.RustGen

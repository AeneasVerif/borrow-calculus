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
    let some scrut := lhs.getAppArgs.back? | return none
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

/-- The chain/element views an arm guards on: the `as…?` and `…Front?`
    functions it calls. These are the conditions the model has to reproduce to
    decide which arm claims a chain. -/
def armViews (n : Name) : MetaM (Array String) := do
  match ← bodyOf n with
  | none => return #[]
  | some v =>
      return (v.getUsedConstants.filter fun u =>
        let s := u.toString
        ((s.splitOn ".as").length > 1 || (s.splitOn "Front?").length > 1)
          && (s.splitOn "._").length == 1 && (s.splitOn ".match_").length == 1
          && (s.splitOn "_proof").length == 1).map fun u =>
            u.toString.replace "BorrowCheck.BC." ""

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
    ``BC.Gen.denote, ``BC.Gen.flipCount, ``BC.Gen.isRefl?, ``BC.Gen.mono ]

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
#forceEqns BC.Gen.asMutLoanF?
#forceEqns BC.Gen.asShrBorrowF?
#forceEqns BC.Gen.asShrLoanF?
#forceEqns BC.Gen.asTupleLeF?
#forceEqns BC.Gen.denote
#forceEqns BC.Gen.flipCount
#forceEqns BC.Gen.isRefl?
#forceEqns BC.Gen.mono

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
    let views ← armViews a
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

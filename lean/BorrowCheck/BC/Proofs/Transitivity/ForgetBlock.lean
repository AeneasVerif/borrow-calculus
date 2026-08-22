/-
  BorrowCheck.BC.Proofs.Transitivity.ForgetBlock — the `FG` state: transporting
  forgettability backwards along a chain when the *target's* forgettability is a
  **block** rather than a derivation.

  `reports/genchain_model.py` specifies the construction as **three** mutually
  recursive functions — `children_GC`, `children_F`, `children_FG` — of which
  only the first two are mechanised (`composeFuel` in `SubtypeTCompose`,
  `forgetBackFuel` in `ForgetBack`).  This module is the measure layer of the
  third.

  ## Why the third function is needed, in the source's own words

  Two rows are declined today, both naming `FG`:

  * folded ADTs are served *"through `Forgettable-Adt` only … at
    covariantly-declared selected type arguments; `Forgettable-Struct` is
    declined, because concluding forgettability of a folded ADT through its
    *fields* needs the field machinery and the third, `FG` function"*
    (`ForgetBack.lean:29`);
  * *"`Subtype-Cons-Adt` under a `Forgettable-Adt` target is declined.  There the
    target's fields are forgettable only through
    `TypeDecl.fieldTypes_forgettable`, whose derivation is unbounded in the
    inputs — that is what `FGen` exists for and it needs the third, `FG`
    function"* (`ForgetBack.lean:809`).

  ⚠ The two recursions are **mutual**, not layered.  `children_F`'s ADT arm
  emits an `FG` state whenever the target is a *folded* ADT whose forgettability
  came from `Forgettable-Adt` rather than `Forgettable-Cons`/`-Struct`, and
  `children_FG`'s type-variable and loan-end arms emit `F` states.  So `FG`
  cannot be layered downstream of `forgetBack`; see §"Two ways to close the
  loop" below.

  ## The state, and why `F` is a slice of it

  An `F` state is a chain together with a `ForgettableT` at its right end.  An
  `FG` state is a chain together with an `FGen` at its right end — and `FGen`
  already has a `.base` constructor holding exactly a `ForgettableT`
  (`SubtypeTGen.lean`).  So `F` **is** `FG` restricted to `.base`, and the
  measure below is built so that this is literally true of the ordering as well:
  at a `.base` target `FGen.declSize` is `0` and `FGen.realSize` is the carried
  derivation's `size`, so `FGState.measure` degenerates to `ForgetState`'s own
  components with a constant `0` inserted (`FGState.measure_base`).

  ## The measure

      (FGState.comp₁ c f, f.declSize, f.realSize, c.decl, c.mass)

  * `comp₁` — the *card* of the ADT-unfolding node set the state can still
    reach, the chain's nodes together with the block's.  A set, not a sum, for
    the reason recorded at `SubtypeTNodes.lean:995`: a sum can rise across an
    ADT-argument descent and a set cannot.
  * `declSize` — the size of the declared type the block carries.  ⚠ This is the
    component the *structural* descents pay in: `FGen.descBox`,
    `FGen.descMutLoan`, `FGen.descShrLoan` and `FGen.descTuple` all replace `σ`
    by a proper subterm, and `FGen.handOutVar` replaces a block by a real
    derivation, dropping `declSize` to `0`.  Every one of them already reports
    `npromo` as an **equality** in its result subtype, so `comp₁` is
    pre-discharged for them by the step layer and this component carries the
    step on its own.
  * `realSize` — the total size of the real derivations the block carries: the
    derivation itself at `.base`, or the forget clause's type-argument premises
    at `.subst`.  This is what orders `F`'s own descents once the block is gone.
  * `c.decl`, `c.mass` — the chain's, exactly as on the `F` side.

  The **field** arm is the one that pays in `comp₁` rather than `declSize`:
  `FGen.fieldBlock` moves from `σ` to a *declared* field type, which is not a
  subterm of `σ`, so `declSize` may rise.  That step consumes an ADT-unfolding
  node, exactly as `Gen.subst`'s promotion does on the `GC` side.

  ## Two ways to close the loop (not decided here)

  1. **Unify the state.**  Re-type `forgetDispatch` and `forgetBackFuel` to carry
     an `FGen` instead of a `ForgettableT`, making `F` the `declSize = 0` slice
     of one function.  Cleanest, and the measure below is designed for it — but
     it re-types all eleven existing arms of a 1937-line module.
  2. **Freeze the other recursion**, exactly as `FrozenGC` (`ForgetBack.lean:306`)
     already does for the `GC` side: pass `FG`'s recursion into
     `forgetDispatch` as a parameter and `F`'s into the `FG` driver.  Additive,
     but changes `forgetDispatch`'s and `forgetBackFuel`'s signatures and hence
     their call sites, including the four `composeForgetGate*` cases in
     `SubtypeTCompose`.

  Nothing in this module commits to either: `FGState` and its order are common
  to both, and neither the definition layer nor any existing declaration is
  touched.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC

/-! ## The `FG` state's node set and charge -/

/-- **The nodes an `FG` state holds**: the chain's and the carried *block's*
    together.  The mirror of `ForgetState.nodes` with `FGen.nodes` in place of
    `ForgettableT.nodes`. -/
noncomputable def FGState.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) : List DerivSkel :=
  c.nodes ++ f.nodes

/-- **The `FG` state's `comp₁` charge**: the number of *distinct* ADT-unfolding
    nodes the state can still reach. -/
noncomputable def FGState.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) : Nat :=
  DerivSkel.card (FGState.nodes c f)

/-- **The measure of an `FG` state.**  Five components; see the module header. -/
noncomputable def FGState.measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) : Nat × Nat × Nat × Nat × Nat :=
  (FGState.comp₁ c f, f.declSize, f.realSize, c.decl, c.mass)

/-! ## `F` is the `declSize = 0` slice

The three statements below are what make "the `F` recursion is the `FG`
recursion at a `.base` target" a fact about the *ordering* and not just about
the state. -/

/-- At a `.base` target the state's nodes are exactly the `F` state's. -/
@[simp] theorem FGState.nodes_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : ForgettableT D Δ Γ ins b) :
    FGState.nodes c (FGen.base h) = ForgetState.nodes c h := rfl

/-- …and so is its charge. -/
@[simp] theorem FGState.comp₁_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : ForgettableT D Δ Γ ins b) :
    FGState.comp₁ c (FGen.base h) = ForgetState.comp₁ c h := rfl

/-- **`F`'s four-component measure is `FG`'s five-component one with `0`
    inserted.**  `forgetBackFuel`'s fuel is
    `(ForgetState.comp₁ c h, h.size, c.decl, c.mass)`; the `FG` measure at a
    `.base` target is that tuple with `declSize = 0` in second place. -/
theorem FGState.measure_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : ForgettableT D Δ Γ ins b) :
    FGState.measure c (FGen.base h)
      = (ForgetState.comp₁ c h, 0, h.size, c.decl, c.mass) := rfl

/-! ## Ordering the `FG` recursion

The same discipline as `FLt`/`forgetFuelLt` (`ForgetBack.lean`), one component
deeper: strict on `comp₁`, or tie there and recurse into the `F`-shaped
four-tuple that remains. -/

/-- **The `FG` state's order.**  Lexicographic on the five components; the tail
    four are compared by `FLt`, so every `F`-side decrease lemma applies to them
    unchanged. -/
def FGLt (m m' : Nat × Nat × Nat × Nat × Nat) : Prop :=
  m.1 < m'.1 ∨ (m.1 = m'.1 ∧ FLt m.2 m'.2)

/-- **The decrease an `FG` recursive call has to exhibit.**  The mirror of
    `forgetFuelLt`, which it reuses on the tail. -/
theorem fgFuelLt {d₁ d₂ d₃ d₄ d₅ c₁ c₂ c₃ c₄ c₅ n₁ n₂ n₃ n₄ n₅ : Nat}
    (h : FGLt (d₁, d₂, d₃, d₄, d₅) (c₁, c₂, c₃, c₄, c₅))
    (h₁ : c₁ ≤ n₁) (h₂ : c₂ ≤ n₂) (h₃ : c₃ ≤ n₃) (h₄ : c₄ ≤ n₄) (h₅ : c₅ ≤ n₅) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
      (Prod.Lex (· < ·) (· < ·))))
      (d₁, d₂, d₃, d₄, d₅) (n₁, n₂, n₃, n₄, n₅) := by
  simp only [FGLt] at h
  rcases Nat.lt_or_ge d₁ n₁ with hlt | hge
  · exact Prod.Lex.left _ _ hlt
  · have hd : d₁ = n₁ := by
      rcases h with hlt' | ⟨heq, _⟩
      · omega
      · omega
    subst hd
    refine Prod.Lex.right _ ?_
    have htail : FLt (d₂, d₃, d₄, d₅) (c₂, c₃, c₄, c₅) := by
      rcases h with hlt' | ⟨_, htl⟩
      · omega
      · exact htl
    exact forgetFuelLt htail h₂ h₃ h₄ h₅

/-- **A strict drop in `comp₁` alone orders the step.**  This is the field arm's
    payment: `FGen.fieldBlock` leaves `σ` for a *declared* field type, which is
    not a subterm, so `declSize` may rise and only the consumed ADT-unfolding
    node can pay. -/
theorem FGLt.of_comp₁ {m m' : Nat × Nat × Nat × Nat × Nat} (h : m.1 < m'.1) :
    FGLt m m' := Or.inl h

/-- **A strict drop in the declared type, at a tied charge, orders the step.**
    This is what the four structural descents pay with: `FGen.descBox`,
    `descMutLoan`, `descShrLoan` and `descTuple` all replace `σ` by a proper
    subterm while reporting `npromo` as an equality. -/
theorem FGLt.of_declSize {m m' : Nat × Nat × Nat × Nat × Nat}
    (h₁ : m.1 = m'.1) (h₂ : m.2.1 < m'.2.1) : FGLt m m' :=
  Or.inr ⟨h₁, Or.inl h₂⟩

/-- **A drop in the declared type at a charge that merely does not rise.**  The
    weakening of `FGLt.of_declSize` the *normalising* steps need: `FGen.handOut?`
    reports its nodes as a `Sublist`, which gives `≤` on `comp₁` and not `=`. -/
theorem FGLt.of_comp₁_le_declSize {m m' : Nat × Nat × Nat × Nat × Nat}
    (h₁ : m.1 ≤ m'.1) (h₂ : m.2.1 < m'.2.1) : FGLt m m' := by
  rcases Nat.lt_or_ge m.1 m'.1 with hlt | hge
  · exact Or.inl hlt
  · exact Or.inr ⟨Nat.le_antisymm h₁ hge, Or.inl h₂⟩

/-- **A `Sublist` on the block's nodes bounds the state's charge.**  The chain is
    untouched, so `List.Sublist.append_left` carries the whole state's node list
    and `DerivSkel.card_le_card_of_subset` reads it off. -/
theorem FGState.comp₁_le_of_nodes_sublist {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) {f f' : FGen D Δ Γ ins b}
    (hnd : f'.nodes.Sublist f.nodes) :
    FGState.comp₁ c f' ≤ FGState.comp₁ c f :=
  DerivSkel.card_le_card_of_subset (hnd.append_left c.nodes).subset

/-- **Normalising a block orders the step.**  Exactly the two clauses
    `FGen.handOut?` reports — nodes a `Sublist`, declared type strictly smaller —
    and nothing else; in particular the *real* size is free to rise, which it
    does at the `.var` arm, where a clause premise is promoted out of the sum
    into a `.base` derivation of its own. -/
theorem FGLt.of_handOut {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f f' : FGen D Δ Γ ins b) (hnd : f'.nodes.Sublist f.nodes)
    (hds : f'.declSize < f.declSize) :
    FGLt (FGState.comp₁ c f', f'.declSize, f'.realSize, c.decl, c.mass)
      (FGState.comp₁ c f, f.declSize, f.realSize, c.decl, c.mass) :=
  FGLt.of_comp₁_le_declSize (FGState.comp₁_le_of_nodes_sublist c hnd) hds

/-! ## `FGen.handOut?` on a real derivation

A `.base` target is not a block, so there is nothing to hand out.  Recorded as a
lemma because arm 2's dispatch runs the handout *before* it reads the
constructor, and `forgetBlock_base` has to step past it. -/

/-- **A real derivation hands nothing out.** -/
@[simp] theorem FGen.handOut?_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} (h : ForgettableT D Δ Γ ins v) :
    (FGen.base h).handOut? = none := rfl

/-- **The recursion an `FG` dispatch case is handed.**  The mirror of
    `ForgetRec`. -/
abbrev FGRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat × Nat × Nat) :
    Type :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c' : GenChain D Δ Γ' .covariant a' b') (f' : FGen D Δ Γ' ins' b'),
    b'.WellFormed D Δ →
    FGLt (FGState.measure c' f') m →
    Option (ForgettableT D Δ Γ' ins' a')

/-! ## Arm 1 — the unified entry point

The `FG` recursion's outermost shape, with `F` embedded at a `.base` target.

Arm 1 was **deliberately non-recursive**, so that it carried no termination
obligation and could not break anything: the `.subst` side answered `none`,
which is the monotone default (`none` can only later become `some`), and the
`.base` side delegated to the existing `forgetBack`.  Arm 2 below turns the
first of those `none`s into a recursive call; the entry point's *shape* is
unchanged and nothing in `ForgetBack.lean` changes at either arm.

The two things this arm establishes, and that later arms rely on:

* **`F` is the `.base` slice, operationally as well as ordinally.**
  `forgetBlock_base` says so; `FGState.measure_base` already said it of the
  measure.
* **The trivial shapes are read off the *value*, not the target.**
  `forgetShape?` (`ForgetBack.lean`) answers for `⊥`, a literal and a shared
  borrow whatever the chain and whatever the target says, so `children_FG`'s
  `lit` and `bot` arms need no recursion and no block machinery at all — they are
  the same three shapes `forgetBackFuel` already short-circuits on. -/

/-! ## Arm 3 — the ADT header, part 1: the descent

The block's declared type is a folded ADT `U⟨β̄; σ̄⟩`.  `children_fg`
(`subtype-trans/src/step.rs:841`) descends every chain element to its ADT
header and recurses on σ's `i`-th **type argument**, carrying the clause premise
family `qs` unchanged — so `FGen.nodes` and `FGen.npromo` are literally
unmoved and, as in arm 2, `declSize` alone pays for the step.

⚠⚠ **The model's row is a *measure* claim, not a semantic one, and it may not be
copied.**  `children_fg` descends into **every** `uarg`, at the state's own
flag, consulting no forget clause — which is all a termination argument needs,
since only `sizeOf σ` has to fall.  `Forgettable-Adt` (`BC/Subtyping.lean:500`)
says something strictly weaker: its premises exist only at the indices `U`'s
**own** forget clause selects, and each sits at *that clause's* flag `inside_j`,
not at the node's `inside`.  So the Lean descent is clause-restricted and
flag-shifting, and it is **not** structurally identical to `FGen.descCons`,
which inherits `∀ k` at an unchanged flag from `Forgettable-Cons`.

⚠ **And `.adt` has two introduction rules.**  `Forgettable-Struct` also concludes
`v = .adt T αs τs`, so — unlike `box_inv`, `tuple_inv` and `cons_inv`, each of
which inverts a *single* rule and so may be applied unconditionally — inverting
here yields a **disjunction**.  A block keeps its justification in `Prop`
(`SubtypeTGen.lean`), and a `Prop` disjunction cannot be branched on while
producing data.  The way through is the one `forgetAdt` already uses for its
variance guard: name the premise bundle as a proposition and gate on it with
`Classical.propDecidable`.  `Forgettable.adt_inv` below records that the gate is
exactly "not the `Forgettable-Struct` reading", so the arm declines the same row
`forgetAdt` declines and for the same reason.

⚠ **Part 2 — the driver — is `forgetBlockAdt` below**, and `forgetBlockFuel` no
longer answers `none` at an ADT block.  It is `forgetAdt`'s assembly re-aimed:
the clause gated with `Classical.propDecidable`, the declared variance gated as
`forgetAdt` gates it, the recursion called at each selected index, and
`ForgettableT.adt` assembled at `a`.

⚠ Two things found while sizing it, both of which say the route is **not** the
one the header prose above assumed:

* **It is the `asAdtArg?` route, not the `asAdtHeader?` route.**  The output must
  be a `Forgettable-Adt` node *at `a`*, whose conclusion is `a = .adt U ᾱ τ̄`.
  `GenChain.asAdtHeader?` deliberately admits an `a` that is a **constructor**
  value (`Value.HasAdtArgs` abstracts over foldedness), and at such an `a` the
  conclusion would have to be `Forgettable-Cons` — the field machinery, which is
  the *next* arm, not this one.  So the arm takes `GenChain.asAdtArg?` directly,
  exactly as `forgetAdt` does, and the header view is not used at all.
* **The measure is free here.**  `FGen.descAdtArg_nodes` gives node *equality*,
  so `comp₁` ties, and `FGen.descAdtArg_declSize_lt` pays the step on its own —
  the same second-component payment as arm 2.  No `Subperm`, no node bound on
  the header chain, and hence no use for `AdtHeaderChain`'s missing `nodes`
  field. -/

/-- **`Forgettable-Adt`'s premise bundle, named.**  Stated as a proposition so
    that a construction producing *data* can gate on it with
    `Classical.propDecidable`, which is how `forgetAdt` already handles its
    variance guard. -/
def Forgettable.AdtClause (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ins : Bool)
    (T : String) (αs : List (Option Lifetime)) (τs : List Value)
    (C : ForgetClause) : Prop :=
  (D.lookup T).lifetimes.length = αs.length ∧
  (D.lookup T).typeVars.length = τs.length ∧
  (D.lookup T).forget = some C ∧
  (C.inside = true → ins = true) ∧
  AdtLftForgettable D Γ T αs ∧
  ∀ j (hj : j < τs.length) (ij : Bool),
    C.vars[j]? = some (some ij) → Forgettable D Δ Γ ij τs[j]

/-- **Inverting forgettability of a folded ADT.**  Total, and with exactly two
    outcomes: `Forgettable-Adt`'s clause bundle, or `Forgettable-Struct`'s field
    family.  This is the `Prop`-level twin of `ForgettableT.adtView`, and it is
    what says the `AdtClause` gate below is not vacuous — it fails only on the
    struct reading. -/
theorem Forgettable.adt_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (h : Forgettable D Δ Γ ins (.adt T αs τs)) :
    (∃ C, Forgettable.AdtClause D Δ Γ ins T αs τs C) ∨
      (∃ τf : List Value, (D.lookup T).constructors.length = 1 ∧
        (D.lookup T).fieldTypes 0 αs τs = τf ∧
        ∀ k (hk : k < τf.length), Forgettable D Δ Γ ins τf[k]) := by
  cases h with
  | adt hv hlenα hlenτ hC hins hlft hs =>
      injection hv with hT hα hτ
      subst hT; subst hα; subst hτ
      exact Or.inl ⟨_, hlenα, hlenτ, hC, hins, hlft, hs⟩
  | struct hv hlenα hlenτ hone hft fs =>
      injection hv with hT hα hτ
      subst hT; subst hα; subst hτ
      exact Or.inr ⟨_, hone, hft, fs⟩
  | _ => simp_all

/-- **Descending a forgettability block into a declared ADT type argument.**
    The missing `FGen` descent.  The clause premises `qs` are carried through
    *verbatim*, so `npromo` and `nodes` are unmoved — by `rfl`, not by a bound —
    while the declared type falls from `.adt U βs σs` to `σs[j]`.

    ⚠ Note the two clauses the other descents do not have: the result sits at
    the **selected index's** flag `ins_j`, and it exists only at indices `U`'s
    forget clause selects. -/
noncomputable def FGen.descAdtArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins_j : Bool} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C C_u : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hadt : Forgettable.AdtClause D T_d.tyVarCtx Γ_d ins U βs σs C_u)
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.adt U βs σs).ArityOk D) (j : Nat) (hj : j < σs.length)
    (hij : C_u.vars[j]? = some (some ins_j)) :
    { f : FGen D Δ Γ ins_j ((σs[j]).substDecl T_d αs τs) //
      (f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0) ∧
      (f.nodes = flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => []) } := by
  simp only [Value.ArityOk] at har
  exact ⟨.subst T_d σs[j] Γ_d αs τs C hD hC (hadt.2.2.2.2.2 j hj ins_j hij) hlft
    qs (har.2.get j hj), rfl, rfl⟩

/-- **The descent does not move the block's nodes.**  The clause premise family
    is carried through verbatim, so the child block's node list is *equal* to the
    parent's — by `rfl`, not by a `Sublist`.  Hence the `FG` state's `comp₁`
    ties at this step and `declSize` must pay on its own. -/
theorem FGen.descAdtArg_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins_j : Bool} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C C_u : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hadt : Forgettable.AdtClause D T_d.tyVarCtx Γ_d ins U βs σs C_u)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.adt U βs σs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.adt U βs σs).ArityOk D) (j : Nat) (hj : j < σs.length)
    (hij : C_u.vars[j]? = some (some ins_j)) :
    (FGen.descAdtArg hD hC hadt hlft qs har j hj hij).1.nodes
      = (FGen.subst T_d (.adt U βs σs) Γ_d αs τs C hD hC hf hlft qs har).nodes :=
  rfl

/-- **The declared type falls at an ADT-argument descent.**  `σs[j]` is a proper
    subterm of `.adt U βs σs`, so the second component of `FGState.measure`
    strictly drops — which, exactly as in arm 2, is the whole payment. -/
theorem FGen.descAdtArg_declSize_lt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins_j : Bool} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C C_u : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hadt : Forgettable.AdtClause D T_d.tyVarCtx Γ_d ins U βs σs C_u)
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.adt U βs σs).ArityOk D) (j : Nat) (hj : j < σs.length)
    (hij : C_u.vars[j]? = some (some ins_j)) :
    (FGen.descAdtArg hD hC hadt hlft qs har j hj hij).1.declSize
      < sizeOf (Value.adt U βs σs) := by
  have hmem : sizeOf σs[j] < sizeOf σs :=
    List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [FGen.descAdtArg, FGen.declSize, Value.adt.sizeOf_spec]
  omega

/-- **The declared lifetime condition survives instantiation.**  A standalone
    extraction of the transport inlined in `Forgettable.substDecl`'s `adt_1`
    case (`BC/Proofs/Substitution.lean:717`), which needs only the `LftSubstOk`
    half of a `SubstOk` — and `LftSubstOk` is exactly what an `FGen.subst` block
    carries.

    ⚠ Copied from that *proof*, not from any prose about it. -/
theorem AdtLftForgettable.substDecl {D : DeclCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {Γ_d Γ : LftCtx} {U : String}
    {βs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ_d U βs) (hs : LftSubstOk T_d αs Γ_d Γ) :
    AdtLftForgettable D Γ U (βs.map (fun β => β.bind (T_d.lftArg αs))) := by
  obtain ⟨βs', hlenβ, hcompβ, hconsβ⟩ := h
  refine ⟨βs'.map (fun β : Option Lifetime => β.bind (T_d.lftArg αs)),
    by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using LftComp.substDecl hs (hcompβ i hi)
  · have hle := hs.1 (hconsβ c hc)
    simpa only [TypeDecl.lftArg_map
      (f := fun β : Option Lifetime => β.bind (T_d.lftArg αs)) rfl] using hle

/-! ## Arm 3 — the ADT header, part 2: the driver -/

/-- **Moving a block along an equation of its value.**  Needed because the
    argument chain reports its right endpoint as `τs_b[j]` — an element of a
    *mapped* list — while `FGen.descAdtArg` reports its own as
    `(σs[j]).substDecl …`.  `List.getElem_map` identifies them, and this carries
    the block across, keeping the two components the measure reads. -/
def FGen.castVal {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {x y : Value} (h : x = y) (f : FGen D Δ Γ ins x) :
    { f' : FGen D Δ Γ ins y //
      f'.nodes = f.nodes ∧ f'.declSize = f.declSize } := by
  subst h; exact ⟨f, rfl, rfl⟩

/-- **The charge does not rise when the chain shrinks and the block stands
    still.**  The ADT-argument descent's `comp₁` obligation: the argument chain's
    nodes are a `Subperm` of the parent's (`AdtArgsChain.hnodes`) and the block's
    are *equal* (`FGen.descAdtArg_nodes`). -/
theorem FGState.comp₁_le_of_subperm {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {a b a' b' : Value}
    (c : GenChain D Δ Γ .covariant a b) (f : FGen D Δ Γ ins b)
    (c' : GenChain D Δ Γ .covariant a' b') (f' : FGen D Δ Γ ins' b')
    (hc : c'.nodes.Subperm c.nodes) (hf : f'.nodes = f.nodes) :
    FGState.comp₁ c' f' ≤ FGState.comp₁ c f := by
  refine DerivSkel.card_le_card_of_subset fun x hx => ?_
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ (hc.subset h)
  · exact List.mem_append_right _ (hf ▸ h)

set_option maxHeartbeats 1000000 in
/-- **The folded-ADT block, through `Forgettable-Adt`.**  Arm 3's driver: the
    mirror of `forgetAdt` with an `FGen` at the right end instead of a
    `ForgettableT`.

    Both endpoints must be folded ADTs of the same declaration, so
    `GenChain.asAdtArg?` — `composeAdt`'s own view — supplies one chain per type
    argument, and `FGen.descAdtArg` supplies the matching block, obtained by
    descending the *declared* type `.adt U βs σs` to its `j`-th argument.

    ⚠ **Three gates, all `Classical.propDecidable`, and the first one is forced
    by the block's `Prop` justification.**

    * **The clause gate.**  A block keeps its justification in `Prop`
      (`SubtypeTGen.lean`), and `.adt` has *two* introduction rules —
      `Forgettable-Struct` concludes `v = .adt T αs τs` as well — so inverting
      it yields a **disjunction**, which cannot be branched on while producing
      data.  Naming the premise bundle (`Forgettable.AdtClause`) and gating on it
      is the way through, and it is the device `forgetAdt` already uses below for
      its variance guard.  `Forgettable.adt_inv` records that the gate fails
      *only* on the `Forgettable-Struct` reading — the same row `forgetAdt`
      declines, for the same reason.
    * **The variance gate**, verbatim from `forgetAdt`: `asAdtArg?` hands the
      argument chain back at the *declared* variance and `FGRec` takes a
      covariant one, and the only converter at an invariant index is
      `GenChain.covHalf`, which is not measure preserving (§55.9).
    * **The totality gate**, verbatim from `forgetAdt`: every selected index must
      answer `some`.

    The step is ordered exactly as arm 2's is — `comp₁` **ties**
    (`FGen.descAdtArg_nodes` gives node *equality*, `AdtArgsChain.hnodes` a
    `Subperm`) and `declSize` pays alone, `σs[j]` being a proper subterm of
    `.adt U βs σs`. -/
noncomputable def forgetBlockAdt (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a : Value} {T_d : TypeDecl}
    {U : String} {βs : List (Option Lifetime)} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (c : GenChain D Δ Γ .covariant a ((Value.adt U βs σs).substDecl T_d αs τs))
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hfd : Forgettable D T_d.tyVarCtx Γ_d ins (.adt U βs σs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.adt U βs σs).ArityOk D)
    (hwb : ((Value.adt U βs σs).substDecl T_d αs τs).WellFormed D Δ)
    (h₁ : FGState.comp₁ c
      (FGen.subst T_d (.adt U βs σs) Γ_d αs τs C hD hC hfd hlft qs har) ≤ n₁)
    (h₂ : sizeOf (Value.adt U βs σs) ≤ n₂)
    (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match hac : GenChain.asAdtArg? c with
  | none => none
  | some ar => by
      obtain ⟨T', αsa, τsa, αsb, τsb, hA, hB, ac⟩ := ar
      have hbeq := hB.down
      simp only [Value.substDecl] at hbeq
      injection hbeq with hTU hαm hτm
      subst hTU; subst hαm; subst hτm
      have ha := hA.down
      subst ha
      simp only [Value.substDecl] at hwb
      exact match hCu : (D.lookup U).forget with
        | none => none
        | some C_u =>
            @dite _ (Forgettable.AdtClause D T_d.tyVarCtx Γ_d ins U βs σs C_u)
              (Classical.propDecidable _)
              (fun hadt =>
                @dite _
                  (∀ j (hj : j < τsa.length)
                    (hj' : j < (σs.map (fun σ => σ.substDecl T_d αs τs)).length)
                    (ij : Bool),
                    C_u.vars[j]? = some (some ij) →
                    (D.lookup U).tyVarVariance j = .covariant)
                  (Classical.propDecidable _)
                  (fun hG =>
                    @dite _
                      (∀ j (hj : j < τsa.length)
                        (hj' : j <
                          (σs.map (fun σ => σ.substDecl T_d αs τs)).length)
                        (ij : Bool) (hij : C_u.vars[j]? = some (some ij)),
                        (rec
                          (GenChain.castCovArg (hG j hj hj' ij hij)
                            (ac.args j hj hj')).1
                          (FGen.castVal (List.getElem_map _).symm
                            (FGen.descAdtArg hD hC hadt hlft qs har j
                              (by simpa using hj') hij).1).1
                          (by
                            have hwa := (Value.WellFormed.adt_iff.mp hwb).2
                            exact hwa _ (List.getElem_mem hj'))
                          (by
                            refine FGLt.of_comp₁_le_declSize ?_ ?_
                            · refine le_trans ?_ h₁
                              refine FGState.comp₁_le_of_subperm _ _ _ _ ?_ ?_
                              · exact GenChain.castCovArg_nodes_subperm
                                  (hG j hj hj' ij hij) (ac.args j hj hj')
                                  (ac.hnodes j hj hj')
                              · rw [(FGen.castVal _ _).2.1]
                                exact (FGen.descAdtArg hD hC hadt hlft qs har j
                                  (by simpa using hj') hij).2.2
                            · refine lt_of_lt_of_le ?_ h₂
                              simp only [FGState.measure]
                              rw [(FGen.castVal _ _).2.2]
                              exact FGen.descAdtArg_declSize_lt hD hC hadt hlft
                                qs har j (by simpa using hj') hij)).isSome = true)
                      (Classical.propDecidable _)
                      (fun hall =>
                        some (ForgettableT.adt (C := C_u)
                          (v := Value.adt U αsa τsa) rfl
                          (by
                            rw [hadt.1]
                            simpa only [List.length_map] using ac.hlenα.symm)
                          (by
                            rw [hadt.2.1]
                            simpa only [List.length_map] using ac.hlenτ.symm)
                          hCu hadt.2.2.2.1
                          (AdtLftForgettable.ofComp ac.hlenα
                            (fun i hi => ac.hα i hi (ac.hlenα ▸ hi))
                            ((hadt.2.2.2.2.1).substDecl hlft))
                          (fun j hj ij hij =>
                            Option.get _
                              (hall j hj (ac.hlenτ ▸ hj) ij hij))))
                      (fun _ => none))
                  (fun _ => none))
              (fun _ => none)

/-- **Is the block a substitution block over a folded ADT?**  The shape arm 3
    serves.  Named so that arm 2's `none` statement can be narrowed by exactly
    one hypothesis, keeping the increment visible. -/
def FGen.IsAdtBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {v : Value} : FGen D Δ Γ ins v → Prop
  | .base _ => False
  | .subst _ σ _ _ _ _ _ _ _ _ _ _ => ∃ U βs σs, σ = .adt U βs σs

/-! ## The field descent's charge — INV-F at the *state* level

Arms 1–3 all pay in `declSize`, and each needs `comp₁` only to **not rise**.
The field descent is the first step that cannot: `FGen.fieldBlock` moves from `σ`
to a *declared field type*, which is not a subterm, so `declSize` may rise; and
`AdtFieldsChain` — unlike `AdtArgsChain` — carries **no `hdesc`**, so the chain's
`decl` and `mass` are unbounded too.  Only a **strict `comp₁` drop** is left, and
that is what `GenChain.comp₁_lt_of_fresh` provides on the `GC` side.

⚠ **But the `GC` side's lemma is about the chain alone.**  `GenChain.comp₁` is
`card c.nodes`, because a `GC` state *is* a chain; an `FG` state's charge is
`card (c.nodes ++ f.nodes)`, so the consumed occurrence must be absent from the
**block's** nodes as well.  That needs INV-F for the whole state, not just the
chain — which is what `FGState.Fresh` below is.

⚠ It does **not** have to be a carried invariant.  The decrease at a field
descent needs freshness only *at that descent*, and a child that later performs
its own field descent gates on its own freshness independently.  So this is a
guard in the same family as the clause and variance guards, not a change to any
signature. -/

/-- **INV-F for an `FG` state.**  No stamp occurs twice among the occurrences the
    chain and the block hold between them. -/
noncomputable def FGState.Fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) : Prop :=
  (DerivSkel.stamps (FGState.nodes c f)).Nodup

/-- **A fresh state's consumed occurrence is absent from the block too.**  The
    half of the argument that `GenChain.comp₁_lt_of_fresh` does not have to make:
    the occurrence lies in the chain's part of a `Nodup` stamp list, so its stamp
    cannot reappear in the block's part. -/
theorem FGState.not_mem_block_of_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    {f : FGen D Δ Γ ins b} (hfr : FGState.Fresh c f)
    {l₁ l₂ : List DerivSkel} {x : DerivSkel} (hsplit : c.nodes = l₁ ++ x :: l₂) :
    x ∉ f.nodes := by
  rw [FGState.Fresh, FGState.nodes, hsplit] at hfr
  simp only [DerivSkel.stamps_append, DerivSkel.stamps_cons,
    List.append_assoc, List.cons_append] at hfr
  have hx := (List.nodup_cons.mp (List.nodup_middle.mp hfr)).1
  intro hmem
  exact hx (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨x, hmem, rfl⟩)))

/-- **The stamped strict drop, at the state level.**  A field descent that
    consumes one occurrence out of a fresh *state* strictly lowers the state's
    charge, whatever the block's declared type does.  The mirror of
    `GenChain.comp₁_lt_of_fresh` with the block's nodes carried along — and they
    are carried *unchanged*, which is exactly what `FGen.fieldBlock` and every
    `FGen` descent report. -/
theorem FGState.comp₁_lt_of_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {a b a' b' : Value}
    {c : GenChain D Δ Γ .covariant a b} {f : FGen D Δ Γ ins b}
    {c' : GenChain D Δ Γ .covariant a' b'} {f' : FGen D Δ Γ ins' b'}
    (hfr : FGState.Fresh c f)
    {l₁ l₂ : List DerivSkel} {x : DerivSkel} (hsplit : c.nodes = l₁ ++ x :: l₂)
    (hsub : c'.nodes.Subperm (l₁ ++ l₂)) (hnd : f'.nodes ⊆ f.nodes) :
    FGState.comp₁ c' f' < FGState.comp₁ c f := by
  have hchain : (DerivSkel.stamps (l₁ ++ x :: l₂)).Nodup := by
    rw [FGState.Fresh, FGState.nodes, hsplit, DerivSkel.stamps_append] at hfr
    exact hfr.of_append_left
  have hxc : x ∉ c'.nodes :=
    DerivSkel.not_mem_of_fresh_of_subperm hchain hsub
  have hxf : x ∉ f.nodes := FGState.not_mem_block_of_fresh hfr hsplit
  rw [FGState.comp₁, FGState.comp₁, FGState.nodes, FGState.nodes, hsplit]
  refine DerivSkel.card_lt_card_of_subset ?_
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    ?_
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp (hsub.subset h) with h' | h'
      · exact List.mem_append_left _ (List.mem_append_left _ h')
      · exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
    · exact List.mem_append_right _ (hnd h)
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hxc h
    · exact hxf (hnd h)

/-- **The field descent orders the step.**  Restating
    `FGState.comp₁_lt_of_fresh` in the recursion's own order: a strict `comp₁`
    drop needs nothing of the other four components, which is the whole point —
    at a field descent `declSize` may rise and `c.decl`/`c.mass` are unbounded. -/
theorem FGLt.of_field_consume {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {a b a' b' : Value}
    {c : GenChain D Δ Γ .covariant a b} {f : FGen D Δ Γ ins b}
    {c' : GenChain D Δ Γ .covariant a' b'} {f' : FGen D Δ Γ ins' b'}
    (hfr : FGState.Fresh c f)
    {l₁ l₂ : List DerivSkel} {x : DerivSkel} (hsplit : c.nodes = l₁ ++ x :: l₂)
    (hsub : c'.nodes.Subperm (l₁ ++ l₂)) (hnd : f'.nodes ⊆ f.nodes) :
    FGLt (FGState.measure c' f') (FGState.measure c f) :=
  FGLt.of_comp₁ (FGState.comp₁_lt_of_fresh hfr hsplit hsub hnd)

/-! ## The field arm — where it lives, and what still blocks it

⚠ **It is not a `.subst`-over-ADT arm.**  The row the two declined restrictions
name (`ForgetBack.lean:29–31`, `:809–816`) is `children_F`'s ADT arm emitting an
`FG` state — the `F → FG` edge — not `children_FG`'s.  The model says so
directly (`subtype-trans/src/step.rs:688`): at a folded target whose rule
is neither `FCons` nor `FStruct` it pushes `State::FG(c, td.ctors[n][k], qbar,
td)`, whose declared type is the *declaration's own* field type and whose premise
family is the `Forgettable-Adt` node's clause premises.  That is `FGen.fieldBlock`
verbatim — and, satisfyingly, `FGen.fieldBlock`'s value
`(((T_d.ctor n).fields[k]).substDecl T_d αs τs)` lines up **exactly** with the
`right[k]` that `Value.HasAdtFields`' folded disjunct reports, so no
substitution-composition lemma is needed.

So the arm belongs at a **`.base`** target inside `forgetBlock`, intercepting
before the delegation to `forgetBack` — which is resolution 3's option 1
(*unify*) doing what it was chosen for.  ⚠ Option 2 (*freeze*) would change
`forgetDispatch`'s signature and hence the four `composeForgetGate*` call sites
in `SubtypeTCompose.lean`; option 1 leaves that file untouched, as promised.

**The measure obstacle is now gone** — that is what this section is.  Two remain:

* ⚠ **Layering.**  `Value.fieldCtor`, which `composeField` uses to read the
  constructor index off the endpoints, is defined in `SubtypeTCompose.lean`,
  which sits *above* this module in the import graph.  A local twin is four
  lines; noted only because it shows the field guard family lives on the other
  side of the layering.
* ⚠⚠ **§67.1, and it is not a measure gap.**  `FGen.fieldBlock` requires
  `LftSubstOk T_d αs T_d.lftCtx Γ`, i.e. the declaration's lifetime constraints
  entailed at the **actual** arguments `αs`.  `Forgettable-Adt` supplies only
  `AdtLftForgettable D Γ T αs`, which entails them at a *weakened witness* `αs'`
  the arguments may be compared to — not at `αs`.  `LftSubstOk.of_entailed`
  therefore does not apply.  `TypeDecl.fieldTypes_forgettable` bridges the gap,
  but only by going to `αs'` and pulling back through `SubstHdrT.ofLft` and
  `Forgettable.substDeclTrans` — a `Prop`-level route that yields a bare
  `Forgettable` and **destroys the block structure**, which is precisely the
  circularity §67.1 records.

⚠ Gating the arm on `LftSubstOk` directly would discharge it, and must **not** be
done: it would trade the two named restrictions for a third, which is a domain
restriction and not a lifting. -/

/-! ## §67.1, re-diagnosed

⚠⚠ **The circularity §67.1 records does not apply to this route**, and the module
prose above overstated it.  `SubstHdrT.ofLft`
(`BC/Proofs/SubtypeTransport.lean:610`) builds its header from **lifetime
comparisons alone**, and its `post`/`postRev` fields are the *identity* — because
the type arguments do not move (`τs = τs`).  There is no `Subtype.trans` in it.
§67.1's circularity is about `SubstHdrT.ofPositional`, the *type-argument* route,
where `post` genuinely is a `trans` at an arbitrary derivation.  Consequently
`TypeDecl.fieldTypes_forgettable` is a fully proved, non-circular theorem of the
tree, and it concludes at the **actual** arguments `αs`.

**So the semantic fact is already available.  What is missing is a *structured*
version** — one an `FGen` block can carry, so the measure can read the clause
premises.  That is a proof-layer gap, **not** a rule change: nothing here asks
`Forgettable-Adt` to carry a stronger lifetime premise.

⚠ **The actual obstruction, stated precisely.**  `FGen.subst` needs
`LftSubstOk T_d αs T_d.lftCtx Γ` — the declared constraints entailed at `αs`.
`AdtLftForgettable D Γ T αs` entails them at a **witness** `αs''`, together with
`LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs''[i]`.  The entailment does
**not** transfer from `αs''` to `αs`: a constraint `c` needs
`LftLe Γ (lftArg αs c.shorter) (lftArg αs c.longer)`, and deriving it from the
same at `αs''` would require `c.shorter`'s binder to be **covariant** *and*
`c.longer`'s to be **contravariant** simultaneously.  A declaration's lifetime
variances are fixed independently of its constraints, so that fails in general.
This is a genuine gap, not an artefact of how any lemma is phrased.

**The route that remains open** — recorded, not taken: build the block at the
*witness* `αs''`, where `LftSubstOk` **is** available (below), and absorb the
`αs → αs''` move as an extra chain element.  That element exists and is already
proved: `TypeDecl.fieldTypes_subtype` (`BC/Proofs/Variance.lean:905`) at
`τs' := τs` gives exactly
`Subtype D Δ Γ (fieldTypes n αs τs)[k] (fieldTypes n αs'' τs)[k]`
from the very `LftComp`s the witness supplies.

⚠⚠ **What blocks it is the element's *carrier*, and this is the sharp form of the
obstruction.**  The field descent pays with a **strict `comp₁` drop**, whose
hypothesis is that the child's occurrences are a `Subperm` of the parent's minus
the consumed one.  An element appended to the child chain must therefore
contribute **no** ADT-unfolding node.

* `Gen.declSub` is node-free by construction (`Gen.nodes … | .declSub … => []`,
  `SubtypeTNodes.lean:955`) — but both its endpoints are substituted at the *same*
  `αs`, so it cannot express a change of lifetime arguments.
* `Gen.base` can carry any subtyping, but the only producer here is
  `Subtype.nonemptyT.some`, which picks an **arbitrary** sized derivation.  Its
  skeleton — and hence its node list — is entirely uncontrolled, so the `Subperm`
  bound fails.

So exactly one of two things is needed, and **neither is a rule change**:

1. a **node bound** on the lifetime-only re-instantiation — a sized version of
   `TypeDecl.fieldTypes_subtype` reporting `nodes = []` (or a `Sublist`); or
2. a **node-free symbolic carrier** for it — the exact analogue of `Gen.declSub`
   with `αs` on the left and `αs''` on the right.

⚠⚠ **Route 2 is a new `Gen` constructor, and that is another workstream's
territory.**  Route 1 stays entirely within the forgettability side and needs no
constructor.

✅ **Route 1 is taken, and it cost less than either option predicted**: no sized
`fieldTypes_subtype` was needed either.  `Gen.subst` **already is** the
node-free carrier — see the next section. -/

/-- **What `Forgettable-Adt` actually gives a block.**  The declared constraints
    are entailed — but at the *witness* the arguments are compared to, not at the
    arguments.  Stated once, because it is the exact input any field arm needs
    and the exact reason `LftSubstOk.of_entailed` cannot be applied at `αs`. -/
theorem AdtLftForgettable.lftSubstOk_witness {D : DeclCtx} {Γ : LftCtx}
    {T : String} {αs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ T αs) :
    ∃ αs'' : List (Option Lifetime), ∃ _ : αs.length = αs''.length,
      (∀ i (hi : i < αs.length),
        LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs''[i]'(by omega))) ∧
      LftSubstOk (D.lookup T) αs'' (D.lookup T).lftCtx Γ := by
  obtain ⟨αs'', hlen, hcomp, hcons⟩ := h
  exact ⟨αs'', hlen, hcomp, LftSubstOk.of_entailed hcons⟩

/-- **The lifetime bridge the transport wants**, read off the same witness.
    `SubstHdrT.ofLft`'s hypothesis is stated per *declared binder*, not per
    positional argument; `TypeDecl.lftArg_bridge` converts, and the `Nodup` side
    condition comes from the declaration context's well-formedness exactly as it
    does inside `TypeDecl.fieldTypes_forgettable`. -/
theorem AdtLftForgettable.lftArg_bridge_witness {D : DeclCtx} {Γ : LftCtx}
    {T : String} {αs αs'' : List (Option Lifetime)} (hD : D.WellFormed)
    (hmem : D.Mem T) (hlen : αs.length = αs''.length)
    (hcomp : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs''[i]'(by omega))) :
    ∀ l (hl : l < (D.lookup T).lifetimes.length),
      LftComp Γ ((D.lookup T).lifetimes[l]).variance
        ((D.lookup T).lftArg αs ((D.lookup T).lifetimes[l]).name)
        ((D.lookup T).lftArg αs'' ((D.lookup T).lifetimes[l]).name) :=
  TypeDecl.lftArg_bridge (hD T hmem).1.2.2.2.1 hlen hcomp

/-! ## Route 1 — the lifetime-only re-instantiation, carried node-free

⚠ **It needs no new lemma about `TypeDecl.fieldTypes_subtype`, and no new
constructor: `Gen.subst` already *is* the carrier.**  Its two endpoints are
`σ.substDecl T_d αs τs` and `σ.substDecl T_d αs' τs'` — **two** lifetime lists
and **two** type-argument lists — so taking `τs' := τs` gives exactly the
lifetime-only move `σ[ᾱ] ≤ σ[ᾱ']`.  Its lifetime hypothesis is stated per
*declared binder*, which is precisely the shape
`AdtLftForgettable.lftArg_bridge_witness` delivers.

And it is node-free **for a reason the measure already knows**:
`Gen.nodes (.subst …)` is the flat map of the *type-argument premises'* nodes
(`SubtypeTNodes.lean:953`), and at `τs' = τs` those premises are reflexivities,
whose skeletons hold no unfolding node (`SubtypeVT.nodes_refl_self`).  ⚠ Note
what this does **not** rely on: nothing about `σ`'s shape.  `σ` may be a folded
ADT, and the element still contributes nothing — because `SubTag.isUnfold` is
true only of `consAdt` and `adtStruct`, the two rules that change *foldedness*,
and a lifetime move changes none.

This is what makes the appended element free at the field descent: `comp₁` is
the first component, the descent pays there strictly, and an element with no
nodes cannot disturb the child's `Subperm (l₁ ++ l₂)` bound. -/

/-- A flat map that is everywhere empty is empty. -/
theorem flatMapUpTo_eq_nil {α : Type} : (n : Nat) →
    (f : (i : Nat) → i < n → List α) → (∀ i (hi : i < n), f i hi = []) →
    flatMapUpTo n f = []
  | 0, _, _ => rfl
  | n + 1, f, h => by
      simp only [flatMapUpTo, h n (Nat.lt_succ_self n), List.nil_append]
      exact flatMapUpTo_eq_nil n _ fun i hi => h i (Nat.lt_succ_of_lt hi)

/-- **The lifetime-only re-instantiation, as a node-free chain element.**
    Route 1, discharged: a `Gen` element from `σ[ᾱ]` to `σ[ᾱ']` that holds **no**
    ADT-unfolding node, built from the binder-indexed lifetime comparisons alone.

    ⚠ The producer this replaces is `Subtype.nonemptyT.some`, which picks an
    *arbitrary* sized derivation and therefore controls nothing about its
    skeleton.  Here the skeleton is determined: the only sub-derivations are the
    type-argument premises, and at `τs' = τs` they are reflexivities. -/
noncomputable def Gen.ofLftMove {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs : List Value)
    (hv : WfVariance D false p T_d σ)
    (hwf : σ.WellFormed D T_d.boundTyVarCtx)
    (har : σ.ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hok : SubstWfOk D T_d Δ τs τs) :
    { g : Gen D Δ Γ p (σ.substDecl T_d αs τs) (σ.substDecl T_d αs' τs) //
      g.nodes = [] } :=
  ⟨.subst T_d σ αs αs' τs τs hv hwf har hα
      (fun _ _ => SharedSubtypeV.refl_self) hok
      (fun _ _ => SubtypeVT.refl_self),
    by
      simp only [Gen.nodes]
      exact flatMapUpTo_eq_nil _ _ fun _ _ => SubtypeVT.nodes_refl_self⟩

/-- **Appending the move to a chain costs no node.**  The form the field descent
    consumes it in: the extended chain's occurrences are exactly the original's,
    so any `Subperm` bound — including the `l₁ ++ l₂` bound the strict `comp₁`
    drop needs — transports unchanged. -/
theorem GenChain.nodes_cons_ofLftMove {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b c : Value} (g : Gen D Δ Γ p a b)
    (hg : g.nodes = []) (t : GenChain D Δ Γ p b c) :
    (GenChain.cons g t).nodes = t.nodes := by
  simp only [GenChain.nodes, hg, List.nil_append]

/-- **Route 1, in the form the field arm consumes it.**  The node-free element
    between a declared field type instantiated at the **actual** lifetime
    arguments and the same field type at the **witness** — which is exactly the
    gap between the chain's right endpoint (`Value.HasAdtFields`' folded
    disjunct, at `αs`) and the block `FGen.fieldBlock` can be built at (at
    `αs'`, where `LftSubstOk` is available by
    `AdtLftForgettable.lftSubstOk_witness`).

    ⚠ The direction matches without adjustment: `lftArg_bridge_witness` runs
    from the actual arguments to the witness, which is the way the chain must be
    extended. -/
noncomputable def Gen.fieldLftMove {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (T_d : TypeDecl) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {αs αs' : List (Option Lifetime)} {τs : List Value}
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hok : SubstWfOk D T_d Δ τs τs)
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    { g : Gen D Δ Γ .covariant
        (((T_d.ctor n).fields[k]).substDecl T_d αs τs)
        (((T_d.ctor n).fields[k]).substDecl T_d αs' τs) // g.nodes = [] } :=
  Gen.ofLftMove T_d ((T_d.ctor n).fields[k]) αs αs' τs
    (hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))
    (hctors _ (TypeDecl.ctor_mem hn) k hk)
    (Value.WellFormed.arityOk (hctors _ (TypeDecl.ctor_mem hn) k hk))
    hα hok

/-- **The two families are the same list.**  `FGen.nodes` lists a premise family
    with `flatMapUpTo`, while `ForgettableT.skel` lists one with `listUpTo` and
    `DerivSkel.nodes` then maps and flattens it.  They agree, which is what lets
    a block built from a `Forgettable-Adt` node's premises report its nodes
    against that node's.

    ⚠ This is the last piece of bookkeeping the field arm needs; it is stated
    here rather than inlined because both shapes occur throughout and the
    identity is worth having once. -/
theorem flatMapUpTo_eq_flatten_listUpTo {α : Type} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → List α),
      flatMapUpTo n f = (listUpTo n f).flatten
  | 0, _ => rfl
  | n + 1, f => by
      simp only [flatMapUpTo, listUpTo, List.flatten_cons]
      rw [flatMapUpTo_eq_flatten_listUpTo n]

/-! ## The field arm — remaining work, precisely

Every *obstruction* is now discharged; what is left is assembly.  Recorded so the
next pass does not re-derive the inventory.

**In place and green:** the strict `comp₁` drop at the state level
(`FGState.comp₁_lt_of_fresh`, now taking a `Subperm` on the block so it composes
with anything); `LftSubstOk` at the witness plus the binder bridge
(`AdtLftForgettable.lftSubstOk_witness`, `.lftArg_bridge_witness`); the node-free
carrier for the `ᾱ → ᾱ'` move (`Gen.ofLftMove`, `Gen.fieldLftMove`); the premise
family identity (`flatMapUpTo_eq_flatten_listUpTo`); and the observation that
`FGen.fieldBlock`'s value already matches `Value.HasAdtFields`' folded disjunct.

**Still to build**, all inside this module:

* a local `Value.consIndex` — `Value.fieldCtor` is defined in
  `SubtypeTCompose.lean`, which sits *above* this module;
* the `GenChain.asAdtField?` view, and the two guards
  `GenChain.ConsumesUnfold` (which yields the split via
  `GenChain.asAdtField?_split`) and `FGState.Fresh`;
* an adapter from `ForgettableT.AdtView`'s **positional** premise family
  (indexed by `j < τs.length`, valued at `τs[j]`) to the **binder-indexed** one
  `FGen.fieldBlock` takes — `TypeDecl.tyArg_getElem` is the bridge;
* the per-field child: `GenChain.append` of the field chain with
  `Gen.fieldLftMove`, against `FGen.fieldBlock` at the witness;
* the assembly: `ForgettableT.cons` at `a`, with the flag carried from
  `C.inside` to `ins` by `ForgettableT.mono_inside` against `Forgettable-Adt`'s
  own `C.inside = true → ins = true`.

⚠ **On the guards, in the terms this module has been careful about.**  The
`asAdtField?`, `ConsumesUnfold` and totality guards are **completeness** guards:
they answer "is this input of the shape the arm serves", and inputs failing them
are genuinely not served.  `FGState.Fresh` is *also* a completeness guard rather
than a disguised side condition, and for a specific reason: the decrease needs
freshness only **at** the descent, and a child performing its own field descent
gates on its own freshness independently — so nothing is being assumed that the
construction owes.  ⚠ A guard on `LftSubstOk` at the actual arguments would be
the **bad** kind, and is now unnecessary: that side condition is discharged.

⚠ **Interaction with `FrozenGC.splice?`: none, today.**  `splice?` guards its
hand-off with a classical `dite` whose `else` branch returns `none`, so a change
to the grading it reads could shrink coverage silently.  It reads the **`F`-side**
order (`MLt` on `ForgetState`); every arm here is ordered by `FGLt` on
`FGState`, a different order, and no declaration in this module changes
`ForgetState.comp₁`, `GenChain.comp₁`, `MLt` or `Descends`.  Decisively,
`forgetBlock` has **no callers outside this module**, so it cannot affect whether
that `dite` fires.  ⚠ That changes when resolution 3's endgame re-types
`forgetBackFuel` to carry an `FGen`: at that point the `F`-side grading *is* the
five-component one and the splice's guard reads it.  **That is the moment to put
an unconditional firing test in place**, before the re-typing, not after. -/

/-! ## The field arm's adapter — positional premises to binder-indexed ones

⚠ `Forgettable-Adt` states its premise family **positionally**, indexed by
`j < τs.length` and valued at `τs[j]`; `FGen.subst` — and hence
`FGen.fieldBlock` — states its family **by binder**, indexed by
`i < T_d.typeVars.length` and valued at
`(T_d.tyArg τs (T_d.typeVars[i]).name).getD …`.  Both shapes are pervasive, and
`TypeDecl.tyArg_getElem` is the bridge: under distinct binder names the by-name
lookup *is* the positional one.

⚠ The conversion moves each premise along an equation of its **value index**, so
it must report that the measure does not move.  It does, and by `rfl` — a
`ForgettableT`'s skeleton records its value, but `DerivSkel.nodes` of a `.forg`
node reads only its children. -/

/-- **The by-name type-argument lookup, resolved.**  `TypeDecl.tyArg_getElem`
    with the `getD` discharged, which is the form both `FGen.subst`'s premise
    family and `Value.substDecl`'s variable case are stated in. -/
theorem TypeDecl.tyArg_getD_getElem {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs : List Value}
    {i : Nat} (hi : i < T_d.typeVars.length) (hi' : i < τs.length) :
    (T_d.tyArg τs (T_d.typeVars[i]).name).getD (.var (T_d.typeVars[i]).name)
      = τs[i] := by
  rw [TypeDecl.tyArg_getElem hnd hi, List.getElem?_eq_getElem hi']
  rfl

/-- **The adapter.**  `Forgettable-Adt`'s positional premise family, read as the
    binder-indexed family a forgettability block takes — with each premise's
    node list unchanged, which is what lets the block report its nodes against
    the `Forgettable-Adt` node the family came from. -/
noncomputable def ForgettableT.qsBinder {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value} {C : ForgetClause}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (qs : ∀ j (hj : j < τs.length) (ij : Bool),
      C.vars[j]? = some (some ij) → ForgettableT D Δ Γ ij τs[j]) :
    ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)) :=
  fun i hi ins_i hij =>
    (ForgettableT.castVal
      (TypeDecl.tyArg_getD_getElem hnd hi (by omega)).symm
      (qs i (by omega) ins_i hij)).1

/-- **The adapter does not move any premise's nodes.** -/
theorem ForgettableT.qsBinder_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value} {C : ForgetClause}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (qs : ∀ j (hj : j < τs.length) (ij : Bool),
      C.vars[j]? = some (some ij) → ForgettableT D Δ Γ ij τs[j])
    (i : Nat) (hi : i < T_d.typeVars.length) (ins_i : Bool)
    (hij : C.vars[i]? = some (some ins_i)) :
    (ForgettableT.qsBinder hnd hlenτ qs i hi ins_i hij).nodes
      = (qs i (by omega) ins_i hij).nodes :=
  (ForgettableT.castVal _ _).2.2

/-! ## ⚠ Where the surviving restriction actually is

Located precisely, and it is **one** restriction, not two.

* **`ForgetBack.lean:29–31` was stale.**  `Forgettable-Struct` is *served*, by
  two independent dispatched routes: `forgetStructFront` (§75.5) on a one-element
  chain, and `ForgettableT.unfoldFields?`'s `.struct` case inside
  `forgetUnfoldFront` (§75.7).  The header has been corrected in place.
* **`ForgetBack.lean:809–816` survives, and it is exactly one `none`**: the
  `.adt` case of `ForgettableT.unfoldFields?`.  At a folded target
  `b = .adt T ᾱ' τ̄'` whose forgettability came from `Forgettable-Adt`, the view
  answers `none`.

  ✅ **That row is now served here.**  `forgetBlockField` matches the same
  `hf.adtView` and serves precisely its `.adt` case, and
  `forgetBlockDispatch` routes a `.base` target at a folded ADT through it
  before falling back to `forgetBack`.  The fallback is what keeps the step
  monotone: a decline is indistinguishable from the old behaviour, and
  `forgetBlockDispatch_base` / `forgetBlock_base` now carry exactly one extra
  hypothesis — that the field arm declined — which is the same visible
  increment arms 2 and 3 each made.

⚠⚠ **And its output contract is why a block cannot simply be dropped in.**
`unfoldFields?` must return, for each field, a `ForgettableT` with
`(hs k).size < hf.size`.  `TypeDecl.fieldTypes_forgettable` supplies the field
forgettabilities — but as a bare `Forgettable` with **no size bound at all**,
which is what "unbounded in the inputs" names.  A block does not satisfy that
contract either: it changes the *state*, not the premise.  So the arm cannot be a
patch to `unfoldFields?`; it has to be an arm of a function whose state can carry
an `FGen` — which is this module, at a `.base` target, exactly as resolution 3's
option 1 intends. -/

/-! ## Two list facts and a chain extension the field arm needs

⚠ `GenChain.snoc` and a general `GenChain.nodes_append` exist in the live tree
but **not in this working copy**, and a general `append` lemma proved here would
collide with them on merge.  `GenChain.snocNodeFree` below is deliberately
*specific* — it appends a **node-free** element and reports the one fact the
field descent needs — so it neither duplicates nor collides. -/

/-- A family concatenation is contained in whatever all its components are. -/
theorem flatMapUpTo_subset {α : Type} {n : Nat} {f : (i : Nat) → i < n → List α}
    {l : List α} (h : ∀ i (hi : i < n), f i hi ⊆ l) : flatMapUpTo n f ⊆ l := by
  intro x hx
  obtain ⟨i, hi, hmem⟩ := mem_flatMapUpTo hx
  exact h i hi hmem

/-- **A block's occurrences are its premises' occurrences.**  So a block built
    from a `Forgettable-Adt` node's premise family holds nothing that node does
    not — which is the field descent's `comp₁` obligation, and the reason it needs
    only `⊆` and not a `Sublist`: `⊆` is all the strict-drop argument consumes. -/
theorem FGen.subst_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {σ : Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    {hD : D.WellFormed} {hC : T_d.forget = some C}
    {hfd : Forgettable D T_d.tyVarCtx Γ_d ins σ}
    {hlft : LftSubstOk T_d αs Γ_d Γ}
    {qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name))}
    {har : σ.ArityOk D} {l : List DerivSkel}
    (h : ∀ i (hi : i < T_d.typeVars.length) (b : Bool)
      (hc : C.vars[i]? = some (some b)), (qs i hi b hc).nodes ⊆ l) :
    (FGen.subst T_d σ Γ_d αs τs C hD hC hfd hlft qs har).nodes ⊆ l := by
  simp only [FGen.nodes]
  refine flatMapUpTo_subset fun i hi => ?_
  split
  · rename_i b hc
    exact h i hi b hc
  · exact List.nil_subset _

/-- **Extending a chain on the right by a node-free element.**  The field
    descent's use: the field chain ends at the target's `k`-th field type at the
    *actual* lifetime arguments, and the block lives at the *witness*, so one
    `Gen.fieldLftMove` closes the gap — contributing nothing to the charge. -/
noncomputable def GenChain.snocNodeFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {x y z : Value} → (t : GenChain D Δ Γ p x y) →
    (g : Gen D Δ Γ p y z) → g.nodes = [] →
    { t' : GenChain D Δ Γ p x z // t'.nodes = t.nodes }
  | _, _, _, .single g₀, g, hg =>
      ⟨.cons g₀ (.single g), by
        simp only [GenChain.nodes, hg, List.append_nil]⟩
  | _, _, _, .cons g₀ t₀, g, hg =>
      ⟨.cons g₀ (GenChain.snocNodeFree t₀ g hg).1, by
        simp only [GenChain.nodes, (GenChain.snocNodeFree t₀ g hg).2]⟩

/-! ## The binder-name `Nodup` facts, unconditionally

⚠ `ForgettableT.qsBinder` and `AdtLftForgettable.lftArg_bridge_witness` both want
a **`Nodup`** of binder names, which `D.WellFormed` supplies only *at a declared
type* — and `Forgettable-Adt` does **not** carry `D.Mem T`: it reads the
declaration through the total `DeclCtx.lookup`, precisely so that rules which
merely read a declaration need no lookup premise (`Declarations.lean:135`).

⚠⚠ Gating on `D.Mem T` would have been the **bad** kind of gate — a side
condition the construction owes, not a completeness question.  It is unnecessary:
`TypeDecl.default` has **empty** binder lists, so the `Nodup` holds outright on
the undeclared branch and the case split discharges it. -/

/-- **Type-variable binder names are distinct, whatever the name.** -/
theorem DeclCtx.typeVars_nodup {D : DeclCtx} (hD : D.WellFormed) (T : String) :
    ((D.lookup T).typeVars.map TyVarBinder.name).Nodup := by
  by_cases hmem : D.Mem T
  · exact (hD T hmem).1.2.2.2.2.1
  · rw [DeclCtx.lookup_of_not_mem hmem]
    simp only [TypeDecl.default, List.map_nil, List.nodup_nil]

/-- **The forgettability condition holds at any name.**  The two existing
    accessors `DeclCtx.WellFormed.wellFormedCtors` and `.wfVarianceCond` are
    already unconditional in exactly this way; this is the third, which
    `FGen.fieldBlock` needs. -/
theorem DeclCtx.WellFormed.wfForgettable {D : DeclCtx} (hD : D.WellFormed)
    (T : String) : (D.lookup T).WfForgettable D := by
  by_cases hmem : D.Mem T
  · exact (hD T hmem).2.2.2.2.1
  · rw [DeclCtx.lookup_of_not_mem hmem]
    exact ⟨fun C hC => by simp [TypeDecl.default] at hC,
      fun C hC => by simp [TypeDecl.default] at hC⟩

/-- **Lifetime binder names are distinct, whatever the name.** -/
theorem DeclCtx.lifetimes_nodup {D : DeclCtx} (hD : D.WellFormed) (T : String) :
    ((D.lookup T).lifetimes.map LftBinder.name).Nodup := by
  by_cases hmem : D.Mem T
  · exact (hD T hmem).1.2.2.2.1
  · rw [DeclCtx.lookup_of_not_mem hmem]
    simp only [TypeDecl.default, List.map_nil, List.nodup_nil]

/-! ## The field arm — the driver

The row `ForgetBack.lean:809–816` declines: a chain whose right end is a **folded
ADT** forgettable by `Forgettable-Adt`, descended to the target's **fields**.
`ForgettableT.unfoldFields?` cannot serve it, because its contract demands a
per-field `ForgettableT` *strictly smaller than the one carried* and the field
forgettabilities have no size bound at all.  Here the state carries an `FGen`
instead, so the premise never has to be materialised.

⚠ **Every guard below is a completeness guard**, in the sense this module has
been careful to keep separate:

* `asAdtField?`, the constructor-range guard and the totality guard answer *"is
  this input of the shape the arm serves"*.  Inputs failing them are genuinely
  not served, and `forgetBlockDispatch` falls through to `forgetBack` unchanged.
* `ConsumesUnfold` is the same: it asks whether some element really applies an
  unfolding rule, which is what makes the descent a *descent*.
* `FGState.Fresh` is **also** completeness, and this is the one worth arguing:
  the decrease needs freshness only **at** this descent, and a child that itself
  performs a field descent gates on its own freshness independently.  Nothing is
  assumed that the construction owes.

⚠⚠ A guard on `LftSubstOk` at the *actual* lifetime arguments, or on `D.Mem U`,
would be the **bad** kind — a side condition the construction owes.  Neither
appears: the first is discharged by moving the block to the witness
(`AdtLftForgettable.lftSubstOk_witness` and `Gen.fieldLftMove`), the second by
`DeclCtx.typeVars_nodup` / `lifetimes_nodup`, which hold outright because
`TypeDecl.default` has empty binder lists. -/

/-- The constructor index a value presents.  A local twin of
    `Value.fieldCtor`, which is defined in `SubtypeTCompose.lean` — *above* this
    module in the import graph. -/
def Value.consIndex : Value → Nat
  | .cons _ n _ _ _ => n
  | _ => 0

/-- **A folded ADT presents the declaration's instantiated field types.**  The
    `.cons` disjunct of `Value.HasAdtFields` is impossible at an `.adt` value, so
    the folded reading is forced. -/
theorem Value.HasAdtFields.adt_inv {D : DeclCtx} {T U : String}
    {αs αsb : List (Option Lifetime)} {τs τsb : List Value} {n : Nat}
    {fs : List Value}
    (h : (Value.adt U αsb τsb).HasAdtFields D T αs τs n fs) :
    T = U ∧ αs = αsb ∧ τs = τsb ∧ fs = (D.lookup T).fieldTypes n αs τs := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  · injection hv with h₁ h₂ h₃
    exact ⟨h₁.symm, h₂.symm, h₃.symm, hfs⟩
  · exact absurd hv (by simp)

/-- **The witness, as data.**  `AdtLftForgettable` is a `Prop`, so a
    data-producing construction cannot `obtain` its witness — the field arm needs
    `αs''` to *build* a block, not merely to reason about one.  This packages the
    choice once.

    ⚠ Distinct from `AdtLftForgettable.lftSubstOk_witness` above, which states the
    same content as a `Prop` and is the form proofs want. -/
noncomputable def AdtLftForgettable.witness {D : DeclCtx} {Γ : LftCtx}
    {T : String} {αs : List (Option Lifetime)} (h : AdtLftForgettable D Γ T αs) :
    { αs'' : List (Option Lifetime) //
      ∃ _ : αs.length = αs''.length,
        (∀ i (hi : i < αs.length),
          LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs''[i]'(by omega))) ∧
        LftSubstOk (D.lookup T) αs'' (D.lookup T).lftCtx Γ } :=
  ⟨h.choose, h.choose_spec.choose,
    h.choose_spec.choose_spec.1,
    LftSubstOk.of_entailed h.choose_spec.choose_spec.2⟩

/-! ## Hypothesis-first: the field descent's two hard sub-terms

⚠ Written with **every** input explicit, so that elaboration reports the whole
gap list in one pass rather than one gap per attempt.  The two terms below are
the only parts of the field arm whose types are not already pinned by
`ForgettableT.ofUnfoldFields?` and `GenChain.asAdtField?`. -/

/-- **The child chain**: the field chain, extended on the right to the *witness*
    lifetime arguments by the node-free re-instantiation element. -/
noncomputable def fieldChainToWitness {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : String} {αsb : List (Option Lifetime)} {τsb : List Value}
    (hD : D.WellFormed) (hlftA : AdtLftForgettable D Γ U αsb)
    (hok : SubstWfOk D (D.lookup U) Δ τsb τsb)
    (ctor k : Nat) (hn : ctor < (D.lookup U).constructors.length)
    (hkf : k < ((D.lookup U).ctor ctor).fields.length)
    {x : Value}
    (t : GenChain D Δ Γ .covariant x
      ((((D.lookup U).ctor ctor).fields[k]).substDecl (D.lookup U) αsb τsb)) :
    { t' : GenChain D Δ Γ .covariant x
        ((((D.lookup U).ctor ctor).fields[k]).substDecl (D.lookup U)
          (hlftA.witness).1 τsb) // t'.nodes = t.nodes } :=
  GenChain.snocNodeFree t
    (Gen.fieldLftMove (D.lookup U) (hD.wfVarianceCond U) (hD.wellFormedCtors U)
      (TypeDecl.lftArg_bridge (DeclCtx.lifetimes_nodup hD U)
        (hlftA.witness).2.choose (hlftA.witness).2.choose_spec.1)
      hok ctor k hn hkf).1
    (Gen.fieldLftMove (D.lookup U) (hD.wfVarianceCond U) (hD.wellFormedCtors U)
      (TypeDecl.lftArg_bridge (DeclCtx.lifetimes_nodup hD U)
        (hlftA.witness).2.choose (hlftA.witness).2.choose_spec.1)
      hok ctor k hn hkf).2

/-- **The child block**: the declaration's own forgettability for the `k`-th
    field, instantiated at the *witness* arguments, carrying the
    `Forgettable-Adt` node's clause premises unchanged. -/
noncomputable def fieldBlockAtWitness {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : String} {αsb : List (Option Lifetime)} {τsb : List Value}
    {C_u : ForgetClause}
    (hD : D.WellFormed) (hCu : (D.lookup U).forget = some C_u)
    (hlenτ : (D.lookup U).typeVars.length = τsb.length)
    (qs : ∀ j (hj : j < τsb.length) (ij : Bool),
      C_u.vars[j]? = some (some ij) → ForgettableT D Δ Γ ij τsb[j])
    (hlftA : AdtLftForgettable D Γ U αsb)
    (ctor k : Nat) (hn : ctor < (D.lookup U).constructors.length)
    (hkf : k < ((D.lookup U).ctor ctor).fields.length) :
    FGen D Δ Γ C_u.inside
      ((((D.lookup U).ctor ctor).fields[k]).substDecl (D.lookup U)
        (hlftA.witness).1 τsb) :=
  (FGen.fieldBlock hD (hD.wfForgettable U) (hD.wellFormedCtors U) hCu
    (hlftA.witness).2.choose_spec.2
    (ForgettableT.qsBinder (DeclCtx.typeVars_nodup hD U) hlenτ qs)
    ctor k hn hkf).1

/-! ## ⚠ The complete gap list, from one hypothesis-first pass

The two hard sub-terms above (`fieldChainToWitness`, `fieldBlockAtWitness`)
elaborated **first try with zero gaps**, which pins every type the field descent
needs on the block side.  Writing the outer driver with all inputs explicit then
reported the whole remainder at once.  Two gaps, one mechanical, one structural.

**GAP 1 — a carried hypothesis, not a gate.**  `Gen.fieldLftMove` needs
`SubstWfOk`, whose `args` field is `∀ v ∈ τs, v.WellFormed D Δ`.  So the field
arm needs **well-formedness of the chain's right endpoint**, which
`forgetBlockFuel` does not carry.  ⚠ This is not a guard and must not become one:
`composeFuel` carries exactly this (`hwa`/`hwb`) on the `GC` side, and the fix is
to carry it here too.  It is internal — `forgetBlock` has no callers outside this
module — and each arm can re-establish it for its child: arm 2 leaves the chain
alone, arm 3's child endpoint is a `τs[j]` supplied by `hwb` itself, and the
field arm's is an instantiated field type.

**GAP 2 — layering, and it is a coordination item, not a lemma.**
`GenChain.ConsumesUnfold`, `Gen.ConsumesUnfold` and `GenChain.asAdtField?_split`
— the machinery that turns "some element really unfolds" into the node **split**
the strict `comp₁` drop consumes — are all defined in `SubtypeTCompose.lean`
(`:2169`, `:2178`, `:2189`), which is **not** importable from here.

⚠⚠ **And it must not become importable.**  `SubtypeTCompose` imports
`ForgetBack`; resolution 3's endgame needs `ForgetBack` to reach `ForgetBlock`.
Importing `SubtypeTCompose` here would close the loop
`ForgetBack → ForgetBlock → SubtypeTCompose → ForgetBack` and **permanently
block the endgame**.

The family belongs beside `GenChain.asAdtField?` itself, in `Step/Fields.lean` —
below everything that needs it, including `composeField`.  ⚠ Only the owner of
`SubtypeTCompose.lean` can move it down; duplicating it here would leave two
copies of a genuine inductive theorem, which is worse than waiting. -/

/-- **Well-formedness survives moving to the witness lifetime arguments.**  Only
    the *lengths* of the lifetime list matter to `Value.WellFormed` at an ADT, so
    replacing `ᾱ` by a witness of the same length keeps it. -/
theorem Value.WellFormed.adt_witness {D : DeclCtx} {Δ : TyVarCtx} {U : String}
    {αsb αs'' : List (Option Lifetime)} {τsb : List Value}
    (hwb : (Value.adt U αsb τsb).WellFormed D Δ)
    (hlen : αsb.length = αs''.length) :
    (Value.adt U αs'' τsb).WellFormed D Δ := by
  rw [Value.WellFormed.adt_iff] at hwb ⊢
  exact ⟨⟨hwb.1.1, hwb.1.2.1.trans hlen, hwb.1.2.2⟩, hwb.2⟩

set_option maxHeartbeats 1000000 in
/-- **The field arm.**  The row `ForgetBack.lean:809–816` declines: a chain whose
    right end is a folded ADT forgettable by `Forgettable-Adt`, descended to the
    target's **fields**.  `ForgettableT.unfoldFields?` cannot serve it, because
    its contract demands a per-field `ForgettableT` *strictly smaller than the
    one carried* and the field forgettabilities have no size bound at all.  Here
    the state carries an `FGen`, so the premise is never materialised. -/
noncomputable def forgetBlockField (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a : Value} {U : String}
    {αsb : List (Option Lifetime)} {τsb : List Value}
    (hD : D.WellFormed) (hwb : (Value.adt U αsb τsb).WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a (.adt U αsb τsb))
    (hf : ForgettableT D Δ Γ ins (.adt U αsb τsb))
    (h₁ : FGState.comp₁ c (FGen.base hf) ≤ n₁)
    (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match hf.adtView with
  | .struct _ _ _ _ _ _ _ _ _ => none
  | .adt C_u _ hlenτ hCu hins hlftA qs _ _ hndq =>
      match hfld : GenChain.asAdtField? hD (Value.consIndex a) c with
      | none => none
      | some w =>
          @dite _ (GenChain.ConsumesUnfold hD (Value.consIndex a) c)
            (Classical.propDecidable _)
            (fun hcu =>
              @dite _ (FGState.Fresh c (FGen.base hf))
                (Classical.propDecidable _)
                (fun hfr =>
                  @dite _
                    (Value.consIndex a < (D.lookup U).constructors.length)
                    (Classical.propDecidable _)
                    (fun hn => by
                      have hinv := Value.HasAdtFields.adt_inv w.hb
                      have hright : w.right
                          = (D.lookup U).fieldTypes (Value.consIndex a)
                              αsb τsb := by
                        rw [hinv.2.2.2, hinv.1, hinv.2.1, hinv.2.2.1]
                      have hok : SubstWfOk D (D.lookup U) Δ τsb τsb :=
                        { decls := hD
                          len := (Value.WellFormed.adt_iff.mp hwb).1.2.2
                          len' := (Value.WellFormed.adt_iff.mp hwb).1.2.2
                          args := (Value.WellFormed.adt_iff.mp hwb).2
                          args' := (Value.WellFormed.adt_iff.mp hwb).2
                          shape := rfl }
                      have hsp := GenChain.asAdtField?_split hD
                        (Value.consIndex a) c hcu w (Option.mem_def.mpr hfld)
                      have hwit := (hlftA.witness).2
                      exact
                        (let F : ∀ k (hk : k < w.left.length),
                            Option (ForgettableT D Δ Γ ins w.left[k]) :=
                          fun k hk => by
                            have hk' : k < w.right.length := w.hlen ▸ hk
                            have hkf : k < ((D.lookup U).ctor
                                (Value.consIndex a)).fields.length := by
                              have h := hk'
                              rw [hright] at h
                              simpa only [TypeDecl.fieldTypes,
                                List.length_map] using h
                            have hcast : w.right[k]
                                = ((((D.lookup U).ctor
                                    (Value.consIndex a)).fields[k]).substDecl
                                    (D.lookup U) αsb τsb) := by
                              simp only [hright]
                              exact TypeDecl.fieldTypes_getElem _ _ _ _ k hkf
                            exact
                              (rec
                                (fieldChainToWitness hD hlftA hok
                                  (Value.consIndex a) k hn hkf
                                  (GenChain.castEnds rfl hcast
                                    (w.fs k hk hk')).1).1
                                (fieldBlockAtWitness hD hCu hlenτ qs hlftA
                                  (Value.consIndex a) k hn hkf)
                                (by
                                  have hwf := TypeDecl.fieldTypes_wellFormed
                                    (n := Value.consIndex a) hD
                                    (Value.WellFormed.adt_witness hwb
                                      hwit.choose) k
                                    (by
                                      simpa only [TypeDecl.fieldTypes,
                                        List.length_map] using hkf)
                                  rwa [TypeDecl.fieldTypes_getElem
                                    _ _ _ _ k hkf] at hwf)
                                (FGLt.of_comp₁
                                  (lt_of_lt_of_le
                                    (FGState.comp₁_lt_of_fresh hfr
                                      hsp.choose_spec.choose_spec.choose_spec.1
                                      (by
                                        rw [(fieldChainToWitness hD hlftA hok
                                          (Value.consIndex a) k hn hkf
                                          (GenChain.castEnds rfl hcast
                                            (w.fs k hk hk')).1).2,
                                          GenChain.castEnds_nodes]
                                        exact
                                          hsp.choose_spec.choose_spec.choose_spec.2
                                            k hk hk')
                                      (by
                                        refine FGen.subst_nodes_subset
                                          fun i hi bb hc => ?_
                                        rw [ForgettableT.qsBinder_nodes]
                                        exact (hndq i (by omega) bb hc).subset))
                                    h₁))).map
                                (fun r => r.mono_inside hins)
                        @dite _ (∀ k (hk : k < w.left.length),
                            (F k hk).isSome = true)
                          (Classical.propDecidable _)
                          (fun hall =>
                            ForgettableT.ofUnfoldFields? w.ha
                              (fun k hk => Option.get _ (hall k hk)))
                          (fun _ => none)))
                    (fun _ => none))
                (fun _ => none))
            (fun _ => none)

set_option linter.unusedVariables false in
/-- **Reading the block's constructor.**  Split out of `forgetBlockFuel` for a
    mechanical reason worth recording: matching on the block *and* on its
    declared type *and* on the two measure hypotheses inside the recursive
    definition produces a `match` whose motive Lean cannot generate unfold
    equations for, and `forgetBlockFuel.eq_def` is what every statement about
    `forgetBlock` rewrites with.  Factoring the dependent part into this
    non-recursive function keeps `forgetBlockFuel`'s own match shallow.  This is
    the same shape `forgetDispatch` has on the `F` side. -/
noncomputable def forgetBlockDispatch (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (f : FGen D Δ Γ ins b)
    (gc : FrozenGC D Δ) (hD : D.WellFormed) (hwb : b.WellFormed D Δ)
    (h₁ : FGState.comp₁ c f ≤ n₁) (h₂ : f.declSize ≤ n₂)
    (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match f, c, hwb, h₁, h₂ with
  | .base h, c, hwb, h₁, _ =>
      match b, c, h, hwb, h₁ with
      | .adt U αsb τsb, c, h, hwb, h₁ =>
          (match forgetBlockField n₁ n₂ n₃ n₄ n₅ hD hwb c h h₁ rec with
            | some r => some r
            | none => forgetBack c h gc)
      | _, c, h, _, _ => forgetBack c h gc
  | .subst T_d σ Γ_d αs τs C hD hC hfd hlft qs har, c, hwb, h₁, h₂ =>
      match σ, c, hfd, har, hwb, h₁, h₂ with
      | .adt U βs σs, c, hfd, har, hwb, h₁, h₂ =>
          forgetBlockAdt n₁ n₂ n₃ n₄ n₅ c hD hC hfd hlft qs har hwb h₁ h₂ rec
      | _, _, _, _, _, _, _ => none

/-- **`F` is the `.base` slice of the dispatch.** -/
@[simp] theorem forgetBlockDispatch_base (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (h : ForgettableT D Δ Γ ins b)
    (gc : FrozenGC D Δ) (hD : D.WellFormed) (hwb : b.WellFormed D Δ)
    (h₁ : FGState.comp₁ c (FGen.base h) ≤ n₁)
    (h₂ : (FGen.base h).declSize ≤ n₂) (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅))
    (hnf : ∀ U αsb τsb (hb : b = .adt U αsb τsb),
      forgetBlockField n₁ n₂ n₃ n₄ n₅ hD (hb ▸ hwb) (hb ▸ c) (hb ▸ h)
        (by cases hb; exact h₁) rec = none) :
    forgetBlockDispatch n₁ n₂ n₃ n₄ n₅ c (FGen.base h) gc hD hwb h₁ h₂ rec
      = forgetBack c h gc := by
  match b, c, h, hwb, h₁, hnf with
  | .adt U αsb τsb, c, h, hwb, h₁, hnf =>
      show (match forgetBlockField n₁ n₂ n₃ n₄ n₅ hD hwb c h h₁ rec with
            | some r => some r
            | none => forgetBack c h gc) = forgetBack c h gc
      rw [hnf U αsb τsb rfl]
  | .lit _, _, _, _, _, _ => rfl
  | .var _, _, _, _, _, _ => rfl
  | .tuple _, _, _, _, _, _ => rfl
  | .mutBorrow _ _ _, _, _, _, _, _ => rfl
  | .shrBorrow _ _, _, _, _, _, _ => rfl
  | .mutLoan _ _, _, _, _, _, _ => rfl
  | .shrLoan _ _, _, _, _, _, _ => rfl
  | .box _, _, _, _, _, _ => rfl
  | .cons _ _ _ _ _, _, _, _, _, _ => rfl
  | .bot _, _, _, _, _, _ => rfl

/-- **Arm 3 is wired in.**  A substitution block over a folded ADT *is*
    `forgetBlockAdt`; the dispatch adds nothing of its own. -/
theorem forgetBlockDispatch_adt (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a : Value} {T_d : TypeDecl}
    {U : String} {βs : List (Option Lifetime)} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (c : GenChain D Δ Γ .covariant a ((Value.adt U βs σs).substDecl T_d αs τs))
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hfd : Forgettable D T_d.tyVarCtx Γ_d ins (.adt U βs σs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.adt U βs σs).ArityOk D) (gc : FrozenGC D Δ)
    (hD' : D.WellFormed)
    (hwb : ((Value.adt U βs σs).substDecl T_d αs τs).WellFormed D Δ)
    (h₁ : FGState.comp₁ c
      (FGen.subst T_d (.adt U βs σs) Γ_d αs τs C hD hC hfd hlft qs har) ≤ n₁)
    (h₂ : (FGen.subst T_d (.adt U βs σs) Γ_d αs τs C hD hC hfd hlft qs
      har).declSize ≤ n₂)
    (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅)) :
    forgetBlockDispatch n₁ n₂ n₃ n₄ n₅ c
        (FGen.subst T_d (.adt U βs σs) Γ_d αs τs C hD hC hfd hlft qs har) gc
        hD' hwb h₁ h₂ rec
      = forgetBlockAdt n₁ n₂ n₃ n₄ n₅ c hD hC hfd hlft qs har hwb h₁ h₂ rec :=
  rfl

/-- **A block the dispatch does not serve answers `none`.** -/
theorem forgetBlockDispatch_eq_none (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (f : FGen D Δ Γ ins b)
    (gc : FrozenGC D Δ) (hD : D.WellFormed) (hwb : b.WellFormed D Δ)
    (h₁ : FGState.comp₁ c f ≤ n₁) (h₂ : f.declSize ≤ n₂)
    (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅))
    (hb : ∀ h, f ≠ FGen.base h) (hna : ¬ f.IsAdtBlock) :
    forgetBlockDispatch n₁ n₂ n₃ n₄ n₅ c f gc hD hwb h₁ h₂ rec = none := by
  match f, c, hwb, h₁, h₂ with
  | .base h, c, _, _, _ => exact absurd rfl (hb h)
  | .subst T_d σ Γ_d αs τs C hD hC hfd hlft qs har, c, hwb, h₁, h₂ =>
      match σ, c, hfd, har, hwb, h₁, h₂ with
      | .adt U βs σs, c, hfd, har, hwb, h₁, h₂ =>
          exact absurd ⟨U, βs, σs, rfl⟩ hna
      | .lit _, _, _, _, _, _, _ => rfl
      | .var _, _, _, _, _, _, _ => rfl
      | .tuple _, _, _, _, _, _, _ => rfl
      | .mutBorrow _ _ _, _, _, _, _, _, _ => rfl
      | .shrBorrow _ _, _, _, _, _, _, _ => rfl
      | .mutLoan _ _, _, _, _, _, _, _ => rfl
      | .shrLoan _ _, _, _, _, _, _, _ => rfl
      | .box _, _, _, _, _, _, _ => rfl
      | .cons _ _ _ _ _, _, _, _, _, _, _ => rfl
      | .bot _, _, _, _, _, _, _ => rfl

/-! ## Arm 2 — the `var` handout

The first `.subst` answer that is not `none`, and the step that makes the
function recursive.

`FGen.handOut?` (`Step/Fields.lean`) is the block's own normaliser: a block whose
declared type is a type **variable** is not symbolic at all — `Value.substDecl`
on `.var x` is a lookup, so the block simply *is* the forget clause's premise for
that parameter, weakened to the block's `inside` flag by `Forgettable-Var`'s
implication.  Its `.lit` and `.bot` arms are the same statement for the two
premise-free declared types.  In every case it hands back a `.base`, so this arm
turns a genuine block into a real derivation and the `F` recursion takes over —
which is why it is the arm that removes the *first* of the two `none`s.

⚠ **The step is ordered by `declSize` alone**, and it has to be: `handOut?`
reports its nodes only as a `Sublist`, so `comp₁` may **tie** rather than drop,
and it reports **no `realSize` clause at all**, so nothing bounds the third
component across the step.  Only the second is paid, and it is paid outright:
`sizeOf (.var x) > 0 = (FGen.base _).declSize`.  This is exactly why
`FGState.measure` was given five components rather than four — with `declSize`
folded into `c.decl`, as `subtype-trans/src/measure.rs:49` folds it, the
step is still ordered, but `FGState.measure_base`'s exact degeneration to the
`F` measure is lost.

The handout runs **before** the constructor is read.  ⚠ This is not a free
choice, and the model settles it: `children_fg`
(`subtype-trans/src/step.rs:715`) tests `Tag::Var` — and `Lit`/`Bot` —
**first**, ahead of `normalise` and ahead of every chain-element case.  Putting
it first is what lets later arms assume the block's declared type is neither a
variable nor a literal nor `⊥`. -/

set_option linter.unusedVariables false in
/-- **Transporting forgettability backwards along a chain, with a *block* at the
    right end**, in fuel form.  The fuel is the state's own measure. -/
noncomputable def forgetBlockFuel (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (f : FGen D Δ Γ ins b)
    (gc : FrozenGC D Δ) (hD : D.WellFormed) (hwb : b.WellFormed D Δ)
    (h₁ : FGState.comp₁ c f ≤ n₁) (h₂ : f.declSize ≤ n₂)
    (h₃ : f.realSize ≤ n₃) (h₄ : c.decl ≤ n₄) (h₅ : c.mass ≤ n₅) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a with
  | some r => some r
  | none =>
      match f.handOut? with
      | some w =>
          forgetBlockFuel (FGState.comp₁ c w.1) w.1.declSize w.1.realSize
            c.decl c.mass c w.1 gc hD hwb
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            (Nat.le_refl _)
      | none =>
          forgetBlockDispatch n₁ n₂ n₃ n₄ n₅ c f gc hD hwb h₁ h₂
            (fun c' f' hwb' hlt =>
              forgetBlockFuel (FGState.comp₁ c' f') f'.declSize f'.realSize
                c'.decl c'.mass c' f' gc hD hwb'
                (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                (Nat.le_refl _) (Nat.le_refl _))
termination_by (n₁, n₂, n₃, n₄, n₅)
decreasing_by
  · exact fgFuelLt (FGLt.of_handOut c f w.1 w.2.2.2 w.2.2.1) h₁ h₂ h₃ h₄ h₅
  · exact fgFuelLt hlt (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _)

/-- **Transporting forgettability backwards along a chain, with a *block* at the
    right end.**  The fuel is the state's own measure, so nothing is lost. -/
noncomputable def forgetBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) (gc : FrozenGC D Δ) (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ) :
    Option (ForgettableT D Δ Γ ins a) :=
  forgetBlockFuel (FGState.comp₁ c f) f.declSize f.realSize c.decl c.mass
    c f gc hD hwb (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)

/-- **`F` is the `.base` slice, operationally.**  On a value that is not one of
    the three trivially-forgettable shapes, `forgetBlock` at a `.base` target
    *is* `forgetBack` — the handout steps past a real derivation
    (`FGen.handOut?_base`). -/
theorem forgetBlock_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : ForgettableT D Δ Γ ins b) (gc : FrozenGC D Δ) (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ)
    (hsh : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = none)
    (hnf : ∀ (rec : FGRec D Δ (FGState.comp₁ c (FGen.base h),
        (FGen.base h).declSize, (FGen.base h).realSize, c.decl, c.mass))
      U αsb τsb (hb : b = .adt U αsb τsb),
      forgetBlockField (FGState.comp₁ c (FGen.base h)) (FGen.base h).declSize
        (FGen.base h).realSize c.decl c.mass hD (hb ▸ hwb) (hb ▸ c) (hb ▸ h)
        (by cases hb; exact Nat.le_refl _) rec = none) :
    forgetBlock c (FGen.base h) gc hD hwb = forgetBack c h gc := by
  unfold forgetBlock
  rw [forgetBlockFuel.eq_def, hsh]
  simp only [FGen.handOut?_base]
  exact forgetBlockDispatch_base _ _ _ _ _ c h gc hD hwb _ _ _ (hnf _)

/-- **The trivial shapes short-circuit**, whatever the target is — block or
    derivation.  This is `children_FG`'s `lit`/`bot` row, and it needs neither
    recursion nor the block's premise family. -/
theorem forgetBlock_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) (gc : FrozenGC D Δ) (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ) (r : ForgettableT D Δ Γ ins a)
    (hsh : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = some r) :
    forgetBlock c f gc hD hwb = some r := by
  unfold forgetBlock
  rw [forgetBlockFuel.eq_def, hsh]

/-- **Arm 2's step, as an equation.**  A block that hands a premise out is
    *replaced* by what it hands out, at the same chain — so every later fact
    about `forgetBlock` at a normalised block transports back to the block it
    came from, with no fuel bookkeeping. -/
theorem forgetBlock_handOut {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) (gc : FrozenGC D Δ) (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ)
    {w : { f' : FGen D Δ Γ ins b // f'.npromo ≤ f.npromo ∧
      f'.declSize < f.declSize ∧ f'.nodes.Sublist f.nodes }}
    (hh : f.handOut? = some w)
    (hsh : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = none) :
    forgetBlock c f gc hD hwb = forgetBlock c w.1 gc hD hwb := by
  conv_lhs => unfold forgetBlock
  rw [forgetBlockFuel.eq_def, hsh, hh]
  rfl

/-- **Arm 3 is an increment, not a correction.**  A block that hands nothing out
    *and is not a folded-ADT block* still answers `none`.  Against arm 2's
    version of this statement the only change is the added `¬ f.IsAdtBlock`
    hypothesis, which is precisely the set of blocks arm 3 moved from `none` to
    `forgetBlockAdt`. -/
theorem forgetBlock_eq_none_of_not_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (f : FGen D Δ Γ ins b) (gc : FrozenGC D Δ) (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ) (hb : ∀ h, f ≠ FGen.base h)
    (hna : ¬ f.IsAdtBlock)
    (hh : f.handOut? = none)
    (hsh : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = none) :
    forgetBlock c f gc hD hwb = none := by
  unfold forgetBlock
  rw [forgetBlockFuel.eq_def, hsh, hh]
  exact forgetBlockDispatch_eq_none _ _ _ _ _ c f gc hD hwb _ _ _ hb hna

/-- **The arm actually fires.**  A block whose declared type is a type *variable*
    hands its clause premise out — so the `.subst` `none` arm 1 recorded is
    genuinely gone on that shape, and not merely reachable in principle. -/
theorem FGen.handOut?_var_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {Γ_d : LftCtx} {x : String}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    {hD : D.WellFormed} {hC : T_d.forget = some C}
    {hf : Forgettable D T_d.tyVarCtx Γ_d ins (.var x)}
    {hlft : LftSubstOk T_d αs Γ_d Γ}
    {qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name))}
    {har : (Value.var x).ArityOk D} :
    (FGen.subst (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) T_d (.var x) Γ_d αs τs C
      hD hC hf hlft qs har).handOut?.isSome = true := rfl

/-! ## ⚠ The endgame's acceptance test

Resolution 3's last step re-types `forgetBackFuel` to carry an `FGen`, at which
point the `F`-side grading **becomes** `FGState.measure` and the splice's guard
reads it.  The sharpened constraint from the splice workstream is *"nothing may
be inserted above `mass` that can rise"* — the in-situ margin is exactly `2`, and
a margin in an unreached component is worth nothing.

`FGState.measure` inserts **two** components between `comp₁` and `c.decl`:
`f.declSize` and `f.realSize`.  On the `F` slice `f.declSize` is constantly `0`
(`FGState.measure_base`), so the whole question is `f.realSize`, which on that
slice is the carried derivation's `size`.

⚠⚠ **The property is NOT a consequence of the order**, and that is why it needs a
test: `FLt` permits the second component to rise outright whenever `comp₁` drops
strictly.  `FLt.size_may_rise` below is that counterexample, machine-checked.

⚠ It is instead a fact about the **arms**, and it holds: the `F` side reaches
`FLt` by exactly four routes, and *every one of them* requires the carried
derivation's size to be non-increasing while asking only `≤` of `comp₁`.  Each is
recorded below.  **If a future arm orders a step any other way, one of these
stops covering it and the endgame's guarantee lapses silently** — which is the
whole reason to write them down before the re-typing rather than after. -/

/-- **What the endgame must preserve**: the component that will sit above `mass`
    does not rise. -/
def FSizeNonIncreasing (m m' : Nat × Nat × Nat × Nat) : Prop := m.2.1 ≤ m'.2.1

/-- ⚠ **The order alone does not give it.**  A step that pays strictly in `comp₁`
    may raise the carried derivation's size without limit.  Closed and decidable,
    in the same form as the splice workstream's `closed_guard_fails`. -/
theorem FLt.size_may_rise :
    FLt (0, 5, 0, 0) (1, 1, 0, 0) ∧ ¬ FSizeNonIncreasing (0, 5, 0, 0) (1, 1, 0, 0) :=
  ⟨Or.inl (by omega), by simp only [FSizeNonIncreasing]; omega⟩

/-- Route 1 of 4 — the structural forget descents (`MLt.forget_step_card`). -/
theorem FSizeNonIncreasing.of_forget_step_card {k k' fs gs : Nat}
    (_hk : k ≤ k') (hfs : fs < gs) {d d' m m' : Nat} :
    FSizeNonIncreasing (k, fs, d, m) (k', gs, d', m') := by
  simp only [FSizeNonIncreasing]; omega

/-- Route 2 of 4 — the `§85` view descents (`MLt.forget_step_card_nodes`). -/
theorem FSizeNonIncreasing.of_forget_step_card_nodes {k k' fs gs : Nat}
    (_hk : k ≤ k') (hfs : fs < gs) {d d' m m' : Nat} :
    FSizeNonIncreasing (k, fs, d, m) (k', gs, d', m') := by
  simp only [FSizeNonIncreasing]; omega

/-- Route 3 of 4 — the ADT/struct/unfold fronts (`FLt.of_card_le_of_size_lt`). -/
theorem FSizeNonIncreasing.of_card_le_of_size_lt {k k' s s' : Nat}
    (_hk : k ≤ k') (hs : s < s') {d d' m m' : Nat} :
    FSizeNonIncreasing (k, s, d, m) (k', s', d', m') := by
  simp only [FSizeNonIncreasing]; omega

/-- Route 4 of 4 — the two dead-loan peels (`MLt.forget_step_card_le`), which
    hand the *same* derivation down and tie rather than drop. -/
theorem FSizeNonIncreasing.of_forget_step_card_le {k k' fs gs : Nat}
    (_hk : k ≤ k') (hfs : fs ≤ gs) {d d' m m' : Nat} :
    FSizeNonIncreasing (k, fs, d, m) (k', gs, d', m') := by
  simp only [FSizeNonIncreasing]; omega

/-- **The test, as one statement.**  Every route the `F` side actually uses
    reaches `FLt` through a hypothesis that already bounds the carried
    derivation's size — `<` in three of them, `≤` in the dead-loan peels — while
    asking only `≤` of `comp₁`.  ⚠ So no `F` arm pays in `comp₁` and lets the
    size rise, and the component the re-typing will insert above `mass` is safe
    on the stratum the splice traverses. -/
theorem FSizeNonIncreasing.covers_all_F_routes {k k' fs gs : Nat}
    (_hk : k ≤ k') (h : fs < gs ∨ fs ≤ gs) {d d' m m' : Nat} :
    FSizeNonIncreasing (k, fs, d, m) (k', gs, d', m') := by
  simp only [FSizeNonIncreasing]
  rcases h with h | h <;> omega

/-! ## ⚠ Do the two orders' slices actually line up?

The endgame's premise is that `F` is the `FG` recursion at `declSize = 0`.
`FGState.measure_base` says that of the *measure*.  It does **not** say it of the
*order*, and the two are different claims: `FGLt` compares five components and
`FLt` four, so "insert a `0`" could in principle change which steps are
accepted.

It does not — proved below, as an `↔`, so the endgame can rely on it rather than
assume it. -/

/-- **`F`'s order is `FG`'s order at a `.base` target**, exactly — not merely
    implied by it.  Inserting the constant `0` that `FGen.base` contributes in
    second place leaves the accepted steps unchanged, because `FLt`'s own first
    disjunct `0 < 0` is unsatisfiable and its second collapses to `MLt`. -/
theorem FGLt_base_iff {k k' s s' d d' m m' : Nat} :
    FGLt (k, 0, s, d, m) (k', 0, s', d', m')
      ↔ FLt (k, s, d, m) (k', s', d', m') := by
  simp only [FGLt, FLt]
  constructor
  · rintro (h | ⟨he, hf⟩)
    · exact Or.inl h
    · rcases hf with h0 | ⟨_, hm⟩
      · exact absurd h0 (by omega)
      · exact Or.inr ⟨he, hm⟩
  · rintro (h | ⟨he, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨he, Or.inr ⟨trivial, hm⟩⟩

/-- The same, on actual states: a step between two `.base` targets is accepted by
    the `FG` order exactly when `forgetBackFuel`'s own order accepts it. -/
theorem FGLt_measure_base_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {a b a' b' : Value}
    (c : GenChain D Δ Γ .covariant a b) (h : ForgettableT D Δ Γ ins b)
    (c' : GenChain D Δ Γ .covariant a' b') (h' : ForgettableT D Δ Γ ins' b') :
    FGLt (FGState.measure c' (FGen.base h')) (FGState.measure c (FGen.base h))
      ↔ FLt (ForgetState.comp₁ c' h', h'.size, c'.decl, c'.mass)
          (ForgetState.comp₁ c h, h.size, c.decl, c.mass) := by
  rw [FGState.measure_base, FGState.measure_base]
  exact FGLt_base_iff

/-! ## ⚠ Closing the acceptance test's gap: `comp₃`

The survey above constrains the component that will sit **above** `mass`.  It
says nothing about `mass` itself, and therefore could not have failed on a step
that charges `comp₃` — the "compared but not run" shape.  The three statements
below close that, and together they *are* the law, in a form that can fail.

⚠ **The law is not "no step may raise `comp₃`".**  `SubtypeTMeasure.lean:1113`
already records that normalisation raises it — materialising a premise over a
type variable, a literal or `⊥` creates a real derivation where the block charged
`declOccW` of `0`.  The law is the pair below: **`Descends` forbids a rise
outright, and `MLt` permits one only against a strictly earlier drop.** -/

/-- **`Descends` forbids a `comp₃` rise outright.**  This is the half that makes
    the law bite: a wrapper, rewrite, contraction or transport that must exhibit
    `Descends` may not charge `mass` at all — not even against a `comp₂` drop,
    because `Descends` asks `≤` of all three. -/
theorem Descends.mass_not_rise {m m' : Nat × Nat × Nat} (h : Descends m m') :
    m.2.2 ≤ m'.2.2 := h.2.2.1

/-- **`MLt` permits a `comp₃` rise only against a strictly earlier drop.**  A
    step whose `mass` grows must pay in `comp₁`, or tie there and pay in `comp₂`.
    ⚠ This is the statement the acceptance test was missing: it *fails* on a step
    that raises `mass` while tying on both earlier components. -/
theorem MLt.mass_rise_requires_earlier_drop {m m' : Nat × Nat × Nat}
    (h : MLt m m') (hmass : m'.2.2 < m.2.2) :
    m.1 < m'.1 ∨ (m.1 = m'.1 ∧ m.2.1 < m'.2.1) := by
  rcases h with h | ⟨he, h⟩
  · exact Or.inl h
  · rcases h with h | ⟨_, h⟩
    · exact Or.inr ⟨he, h⟩
    · omega

/-- **…and a strict `comp₁` drop discharges the splice guard outright.**  The
    guard `FrozenGC.splice?` tests is `MLt (k.comp₁, k.decl, k.mass) gc.X`, and
    `MLt` is lexicographic with `comp₁` first — so a step that pays strictly
    there leaves `decl` and `mass` entirely free.

    ⚠ This is why a `mass`-charging *transport* is not by itself a defect: it is
    a defect only in a step that ties on `comp₁`.  The field descent
    (`forgetBlockField`) pays strictly in `comp₁` by construction — its
    `FGState.comp₁_lt_of_fresh` obligation is gated, so the arm cannot fire
    without the drop. -/
theorem MLt.of_comp₁_lt_splice {k₁ k₂ k₃ : Nat} {X : Nat × Nat × Nat}
    (h : k₁ < X.1) : MLt (k₁, k₂, k₃) X := Or.inl h

/-! ## The re-type, as an adaptor rather than a rewrite

⚠ `forgetBlock` **already is** `forgetBackFuel` re-typed to carry an `FGen`: same
variance, same endpoints, and `F` is its `declSize = 0` slice both in the measure
(`FGState.measure_base`) and in the order (`FGLt_base_iff`).  What it lacks is the
eleven `F` arms, which it delegates to `forgetBack` at a `.base` target.

So the re-type is **not** a rewrite of `ForgetBack.lean`.  It is: hand
`forgetDispatch` a `ForgetRec` that routes back into `forgetBlockFuel` instead of
into `forgetBackFuel`.  Then an `F` arm's recursive call re-enters the `FG`
function — and the field arm becomes reachable at every nested `.base` state,
which is exactly the difference between the partial and the full lift.

`ForgetBack.lean` is untouched; everything below is additive.

⚠ **Which obligation does this step exhibit?**  None of `Descends`, `MLt` or
`MLe`: it is not a descent at all, it is a *change of recursion*.  The obligation
is only that the `F` order's decrease implies the `FG` order's — which is what
the adaptor below discharges, and why it needs no margin argument. -/

/-- **The fuel adaptor.**  An `F`-side decrease, read as an `FG`-side decrease at
    a `.base` target.

    ⚠ Note the second component is *not* required to be `0` on the right: when
    the ambient `FG` fuel still has `declSize` to spend the step is ordered by
    that alone, and when it does not (`n₂ = 0`, the `F` slice proper) the `F`
    order's own tail carries it.  Both cases are needed, because the dispatch
    sees `0 ≤ n₂`, not `n₂ = 0`. -/
theorem FGLt.of_base_FLt {k' s' d' m' m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ n₅ : Nat}
    (hlt : FLt (k', s', d', m') (m₁, m₂, m₃, m₄))
    (h₁ : m₁ ≤ n₁) (h₃ : m₂ ≤ n₃) (h₄ : m₃ ≤ n₄) (h₅ : m₄ ≤ n₅) :
    FGLt (k', 0, s', d', m') (n₁, n₂, n₃, n₄, n₅) := by
  simp only [FGLt, FLt, MLt] at hlt ⊢
  omega

/-- **The `F` arms, re-entering the `FG` recursion.**  `forgetBackFuel`'s body
    with the recursion redirected: instead of calling `forgetBackFuel` on the
    child, it calls the ambient `FGRec` at a `.base` target, so the field arm is
    reachable at every nested state — the difference between the partial and the
    full lift.

    ⚠⚠ **This is a gap record, not a finished arm.**  `childWf` as stated is
    *not provable* — it claims every value is well formed.  It is explicit
    because `ForgetRec` (`ForgetBack.lean:325`) does not carry well-formedness of
    a child's right endpoint, while `FGRec` requires it (`FGen.fieldBlock` needs
    `SubstWfOk`, whose `args` field is `∀ v ∈ τs, v.WellFormed D Δ`).

    ⚠ **That this definition otherwise elaborates is the result**: written
    hypothesis-first, with every unknown explicit, `childWf` is the **only** gap.
    The adaptor, `forgetDispatch`'s interface, the normalise/reflexivity
    structure and the measure all line up untouched.  So the re-type's real
    content is *not* re-typing a derivation slot — `forgetBlock` already carries
    the `FGen` — it is **threading well-formedness through `ForgetRec` and the
    eleven arms**.  Each arm can supply it from its parent's (`forgetBox`'s child
    is the `τ` of a well-formed `.box τ`, and so on); none of them currently
    does. -/
noncomputable def forgetBlockBaseArm (n₁ n₂ n₃ n₄ n₅ : Nat) {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (gc : FrozenGC D Δ)
    (h₁ : ForgetState.comp₁ c hf ≤ n₁) (h₃ : hf.size ≤ n₃)
    (h₄ : c.decl ≤ n₄) (h₅ : c.mass ≤ n₅)
    (rec : FGRec D Δ (n₁, n₂, n₃, n₄, n₅))
    (childWf : ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value},
      (c' : GenChain D Δ Γ' .covariant a' b') →
      (hf' : ForgettableT D Δ Γ' ins' b') → b'.WellFormed D Δ) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a with
  | some r => some r
  | none =>
      match GenChain.normaliseFull (c.decl + 1) c (Nat.lt_succ_self _) with
      | .inl g =>
          match hg : g.1.isRefl? with
          | some hab => some (hab.down ▸ hf)
          | none =>
              forgetDispatch c (GenChain.single g.1) hg hf g.2.1 g.2.2 gc
                (fun c' hf' hlt =>
                  rec c' (FGen.base hf') (childWf c' hf')
                    (FGLt.of_base_FLt hlt h₁ h₃ h₄ h₅))
      | .inr w =>
          forgetDispatch c w.1 w.2.2.2.1 hf w.2.1 w.2.2.2.2.2.1 gc
            (fun c' hf' hlt =>
              rec c' (FGen.base hf') (childWf c' hf')
                (FGLt.of_base_FLt hlt h₁ h₃ h₄ h₅))

/-! ## ⚠⚠ The wall's entry point — routing the contravariant gate into `forgetBlock`

`subtype-trans`'s `cgate` search builds §36.2's wall and reports **65/65 refused
by the `F` dispatch**, every one `cons → adt`, length 2, all-flipped. The model
states the claim condition exactly (`shapes.rs:897`):

* `asUnfoldFront?` and `asAdtStructFront?` are
  `match c with | .single g => … | .cons _ _ => none` — and that `.cons` is the
  **`GenChain` constructor**, so they refuse **every chain of length ≥ 2**,
  whatever the values;
* the only chain-level ADT guard, `GenChain.asAdtArg?`, carries
  `PLift (a = .adt …) ×' PLift (b = .adt …)` — so it claims a length-≥2 chain
  **only if both endpoints are folded ADTs**.

⚠ **`forgetBlockField` has neither restriction.** It reads the chain with
`GenChain.asAdtField?`, which recurses over `.cons g t` (no length limit), and its
left endpoint through `Value.HasAdtFields`, whose second disjunct is
`∃ υs, v = .cons T n αs τs υs` — a **constructor** left endpoint, where
`ForgettableT.ofUnfoldFields?` builds `Forgettable-Cons`.

So the guard that claims the wall already exists and is merged; nothing routes
into it. ⚠ **And the wall arrives at the *entry*, not at a nested `.base`**: it is
the reversed tail of a contravariant gate, handed to `forgetBack` whole by
`GenChain.forgetGateFront?` (`ForgetBack.lean:1737`). That is why the
well-formedness thread through `ForgetRec` — which buys *nested* states — does not
buy this residue, and why an additive entry point does.

⚠ The two inputs `forgetBlock` needs and `ForgetRec` lacks are **already
parameters of the gate**: `hD` and `b.WellFormed D Δ`. The reversed tail's own
right endpoint follows by `GenChain.wellFormed_iff`. -/

/-- **`GenChain.forgetGateFront?` with the block dispatch.**  Additive twin, in
    the house `…Walk?`/`…Or?` pattern: identical except that the reversed tail
    goes to `forgetBlock` — which tries the trivial shapes, the `var` handout,
    the ADT block and **the field arm** before falling back to `forgetBack`.

    ⚠ `ForgetBack.lean` is untouched; declining is indistinguishable from the
    old behaviour, so the step is monotone. -/
noncomputable def GenChain.forgetGateFrontBlock? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) → b.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ .contravariant a x)) ×' ForgettableT D Δ Γ false b)
  | _, _, .single g, _ => g.asForgetGateFirst?
  | _, _, .cons g t, hwb =>
      match g.asForgetGateFirst? with
      | none => none
      | some v =>
          match forgetBlock t.reverse (FGen.base v.2) gc hD
              ((GenChain.wellFormed_iff hD t.reverse).mp hwb) with
          | none => none
          | some hfb =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx (GenChain.compat hD t.reverse hwb)),
                hfb⟩

/-- **The dispatched form.**  Try the block route, fall back to the original —
    so the arm can only turn a `none` into a `some`, never the reverse. -/
noncomputable def GenChain.forgetGateFrontBlockOr? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) (gc : FrozenGC D Δ) {a b : Value}
    (c : GenChain D Δ Γ .contravariant a b) (hwb : b.WellFormed D Δ) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ .contravariant a x)) ×' ForgettableT D Δ Γ false b) :=
  match GenChain.forgetGateFrontBlock? hD gc c hwb with
  | some r => some r
  | none => GenChain.forgetGateFront? hD gc c hwb

/-- **Monotone**: whatever the original serves, the dispatched form serves. -/
theorem GenChain.forgetGateFrontBlockOr?_isSome_of_orig {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) (gc : FrozenGC D Δ)
    {a b : Value} (c : GenChain D Δ Γ .contravariant a b)
    (hwb : b.WellFormed D Δ)
    (h : (GenChain.forgetGateFront? hD gc c hwb).isSome = true) :
    (GenChain.forgetGateFrontBlockOr? hD gc c hwb).isSome = true := by
  simp only [GenChain.forgetGateFrontBlockOr?]
  cases hb : GenChain.forgetGateFrontBlock? hD gc c hwb with
  | none => simpa using h
  | some _ => simp

/-- **The contrast that makes the field arm claim the wall.**  A *constructor*
    value has a field view of itself.

    ⚠ This is the property the two front guards and `asAdtArg?` lack, stated so
    the mechanism is machine-checked rather than argued:

    * `GenChain.asUnfoldFront?` / `asAdtStructFront?` are
      `| .cons _ _ => none` on the **`GenChain`** constructor, so they refuse
      every chain of length ≥ 2 whatever the values
      (`Scratch/ForgetCoverage.lean:422`, `:427`);
    * `GenChain.asAdtArg?` carries `PLift (a = .adt …) ×' PLift (b = .adt …)`, so
      it needs **both** endpoints folded;
    * `Value.HasAdtFields` — which `GenChain.asAdtField?` and hence
      `forgetBlockField` read the left endpoint through — admits a `.cons`,
      below.

    §36.2's wall is a length-2 chain whose left endpoint is a constructor, so it
    escapes the first two by length and the third by foldedness, and is caught by
    the fourth. -/
theorem Value.HasAdtFields.cons_self {D : DeclCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value} :
    (Value.cons T n αs τs υs).HasAdtFields D T αs τs n υs :=
  Or.inr ⟨υs, rfl, rfl⟩

/-! ## ⚠ Proving the dispatch declines, rather than trusting the model

The standing rule, after six model divergences that all **inflated** apparent
residue: *before treating any residue row as a Lean gap, prove the dispatch
declines it — by `rfl` on the actual guards.*

⚠ This is doubly warranted for §36.2's wall, because the model's own test is
weaker than its label. `subtype-trans/src/shapes.rs:2709` computes

```rust
let claimed = self.as_adt_arg(&chain).is_some();
```

and prints **"UNCLAIMED by every F-side guard"** — it tests **one** guard, and
`as_adt_arg` is the only chain-level ADT guard the model has.

So the three ADT guards are discharged here in Lean instead. Two were already
proved; the third is below, and it is the one the model actually tested.

* `GenChain.asUnfoldFront?` — `| .cons _ _ => none` on the **`GenChain`**
  constructor, so `none` on every chain of length ≥ 2
  (`Scratch/ForgetCoverage.lean:427`).
* `GenChain.asAdtStructFront?` — same (`:422`).
* `GenChain.asAdtArg?` — `none` whenever the **left endpoint is a constructor
  value**, below.

Together these are exactly the wall's two escape routes — **length** for the
first two, **foldedness** for the third — and they are now facts about shipped
Lean rather than about the model. -/

/-- **The type-argument view declines a constructor left endpoint.**  It carries
    `PLift (a = .adt T αs τs)`, so a `.cons` on the left refutes any `some`.

    ⚠ This is the guard the model's `claimed` test actually evaluates, so this
    lemma is what its `UNCLAIMED` figure was reporting — now established on the
    Lean side, where the label's stronger claim ("every F-side guard") does not
    have to be taken on trust. -/
theorem GenChain.asAdtArg?_eq_none_of_cons_left {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value} {b : Value}
    (c : GenChain D Δ Γ p (.cons T n αs τs υs) b) : c.asAdtArg? = none := by
  cases h : c.asAdtArg? with
  | none => rfl
  | some w => exact absurd w.2.2.2.2.2.1.down (by simp)

end BorrowCheck.BC

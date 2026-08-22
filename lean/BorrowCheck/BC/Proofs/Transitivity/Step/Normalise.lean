/-
  BorrowCheck.BC.Proofs.Transitivity.Step.Normalise — normalising a chain.

  Reading a premise at a polarity, handing one out, dropping a reflexivity
  element, and the loop that does all of it to a fixpoint.  These are the steps
  every case of the construction performs *before* it dispatches, so they come
  first and depend on nothing else in `Step`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes

namespace BorrowCheck.BC

/-! ## Reading a premise at a polarity

A type-argument premise is checked at the parameter's *declared* variance, which
by `WfVariance-Var` is at least the polarity at which the block reaches it.  So
the block can always read the premise at its own polarity, which is what
`SubtypeVT.of_le` does: the identity when the two agree, and the selection of one
half of an invariant premise when the parameter is declared invariant.

`npromo_of_le` is the reason `Gen.npromoAt` is the right charge — what a block
hands out is exactly what it was charged for. -/

/-- **What a block hands out is exactly what it was charged for.**  The half of a
    premise selected at polarity `p` costs `npromoAt p`, which is the per-element
    charge `Gen.npromoAt` gives a `subst` element. -/
theorem SubtypeVT.npromo_of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value} (hpq : p ≤ q) (h : SubtypeVT D Δ Γ q τ τ') :
    (SubtypeVT.of_le hpq h).npromo = h.npromoAt p := by
  cases h with
  | covariant _ =>
      cases p with
      | covariant => rfl
      | contravariant => exact absurd hpq (by simp [LE.le, Variance.Le])
      | invariant => exact absurd hpq (by simp [LE.le, Variance.Le])
  | contravariant _ =>
      cases p with
      | covariant => exact absurd hpq (by simp [LE.le, Variance.Le])
      | contravariant => rfl
      | invariant => exact absurd hpq (by simp [LE.le, Variance.Le])
  | invariant _ _ =>
      cases p with
      | covariant => rfl
      | contravariant => rfl
      | invariant => rfl

/-- Reading a premise at a polarity never costs more than the premise. -/
theorem SubtypeVT.size_of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value} (hpq : p ≤ q) (h : SubtypeVT D Δ Γ q τ τ') :
    (SubtypeVT.of_le hpq h).size ≤ h.size := by
  cases h with
  | covariant _ =>
      cases p with
      | covariant => exact Nat.le_refl _
      | contravariant => exact absurd hpq (by simp [LE.le, Variance.Le])
      | invariant => exact absurd hpq (by simp [LE.le, Variance.Le])
  | contravariant _ =>
      cases p with
      | covariant => exact absurd hpq (by simp [LE.le, Variance.Le])
      | contravariant => exact Nat.le_refl _
      | invariant => exact absurd hpq (by simp [LE.le, Variance.Le])
  | invariant _ _ =>
      cases p with
      | covariant => simp only [SubtypeVT.of_le, SubtypeVT.of_both, SubtypeVT.size]; omega
      | contravariant => simp only [SubtypeVT.of_le, SubtypeVT.of_both, SubtypeVT.size]; omega
      | invariant => exact Nat.le_refl _

/-! ## Handing out a premise

A `subst` element whose declared type is a *type variable* is no longer symbolic:
`Value.substDecl` on `.var a` is a lookup, so both its endpoints are the two
instantiations of that parameter, and the element simply *is* the corresponding
type-argument premise, read at the element's own polarity.

Replacing it by that premise is the `"var"` case of `_drop_trivial` in
`reports/genchain_model.py`.  It is **`npromoAt`-neutral** — `Gen.npromoAt` charges a
`subst` element the sum over its premises of exactly the half `SubtypeVT.of_le`
hands out — and strictly decreases `comp₂`, since the declared type disappears.
That is the whole reason `comp₂` exists.  (⚠ This used to read "`comp₁`-neutral";
since the migration `GenChain.comp₁` is `DerivSkel.card nodes`, not `npromoAt`,
and neutrality of the one is not neutrality of the other.)

The literal and `⊥` cases below are the same replacement for declared types whose
derivation is premise-free.  Note that `_drop_trivial` *removes* a `⊥`-headed
block from the chain, which is unsound: `(.bot σ₀).substDecl` gives
`.bot (σ₀.substDecl …)`, and the two instantiations differ, so the element must be
replaced by a real derivation rather than dropped. -/

/-- Reading a premise at a weaker variance keeps its roots: the two directions
    an `invariant` premise carries are exactly the two roots it contributes, and
    the weaker readings select from them. -/
theorem SubtypeVT.ofV_of_both_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeT D Δ Γ τ τ')
    (h' : SubtypeT D Δ Γ τ' τ) :
    Root.ofV (SubtypeVT.of_both (p := p) h h') ⊆ [Root.sub h, Root.sub h'] := by
  cases p
  · intro x hx
    simp only [SubtypeVT.of_both, Root.ofV, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    simp only [List.mem_cons, hx, true_or]
  · intro x hx
    simp only [SubtypeVT.of_both, Root.ofV, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    simp only [List.mem_cons, hx, or_true, List.not_mem_nil, or_false]
  · intro x hx
    simp only [SubtypeVT.of_both, Root.ofV] at hx
    exact hx

/-- The same for `SubtypeVT.of_le`, which is what a var-headed block hands
    out. -/
theorem SubtypeVT.ofV_of_le_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value} (hpq : p ≤ q) (h : SubtypeVT D Δ Γ q τ τ') :
    Root.ofV (SubtypeVT.of_le hpq h) ⊆ Root.ofV h := by
  match q, h with
  | .invariant, .invariant h₀ h₁ =>
      simp only [SubtypeVT.of_le]
      simpa only [Root.ofV] using SubtypeVT.ofV_of_both_subset (p := p) h₀ h₁
  | .covariant, h =>
      have hp : p = .covariant := hpq
      subst hp
      simp only [SubtypeVT.of_le]
      exact fun _ hx => hx
  | .contravariant, h =>
      have hp : p = .contravariant := hpq
      subst hp
      simp only [SubtypeVT.of_le]
      exact fun _ hx => hx

/-- **The premise a var-headed block hands out**, with the index it comes from
    made explicit so that the charge can be read off.  Separated from
    `Gen.handOut?` because `x` has to be substituted away, which is only possible
    while it is still a bound variable. -/
def Gen.handOutVar {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (i : Nat) (hi : i < T_d.typeVars.length) (x : String)
    (hname : T_d.tyVarName i = x) (hlev : p ≤ T_d.tyVarVariance i)
    (ps : ∀ j, j < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance j)
        ((T_d.tyArg τs (T_d.tyVarName j)).getD (.var (T_d.tyVarName j)))
        ((T_d.tyArg τs' (T_d.tyVarName j)).getD (.var (T_d.tyVarName j)))) :
    { h : SubtypeVT D Δ Γ p ((Value.var x).substDecl T_d αs τs)
        ((Value.var x).substDecl T_d αs' τs') //
      h.npromo = (ps i hi).npromoAt p ∧
        Root.ofV h ⊆ Root.ofV (ps i hi) ∧
        h.nodes.Sublist (ps i hi).nodes } := by
  subst hname
  rw [Value.substDecl, Value.substDecl]
  exact ⟨SubtypeVT.of_le hlev (ps i hi), SubtypeVT.npromo_of_le hlev (ps i hi),
    SubtypeVT.ofV_of_le_subset hlev (ps i hi),
    SubtypeVT.of_le_nodes_subset hlev (ps i hi)⟩

/-- **A block over a literal is reflexivity.**  `Value.substDecl` fixes a literal,
    so both endpoints coincide and the element carries no premise at all. -/
def Gen.litRefl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (l : Literal.Ty) :
    { h : SubtypeVT D Δ Γ p ((Value.lit l).substDecl T_d αs τs)
        ((Value.lit l).substDecl T_d αs' τs') // h.npromo = 0 ∧ h.nodes = [] } := by
  rw [Value.substDecl, Value.substDecl]
  refine ⟨SubtypeVT.refl_self, ?_, SubtypeVT.nodes_refl_self⟩
  cases p with
  | covariant => rfl
  | contravariant => rfl
  | invariant => rfl

/-- **A block over a `⊥` type is compatibility.**  Both endpoints are `⊥`, which
    is forgettable outright, so the derivation is premise-free — which is what
    lets it be materialised.  Declared field types *may* be `⊥ τ`, so this case
    is not vacuous. -/
def Gen.botTrivial {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {σ₀ : Value} (hwf : (Value.bot σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.bot σ₀).ArityOk D) (hok : SubstWfOk D T_d Δ τs τs') :
    { h : SubtypeVT D Δ Γ p ((Value.bot σ₀).substDecl T_d αs τs)
        ((Value.bot σ₀).substDecl T_d αs' τs') // h.npromo = 0 ∧ h.nodes = [] } := by
  rw [Value.WellFormed.bot_iff] at hwf
  rw [Value.substDecl, Value.substDecl]
  refine ⟨SubtypeVT.botV (Value.compat_substDecl hok hwf har), ?_,
    SubtypeVT.nodes_botV _⟩
  cases p with
  | covariant => rfl
  | contravariant => rfl
  | invariant => rfl

/-- **A substitution block over a variable, a literal or `⊥` is not symbolic.**
    `some` for those three declared-type shapes, `none` otherwise, together with
    the two measure facts that justify the step.

    ⚠ **Since §69 the view is transparent to `flip` and `both`** (§69.1).  Before
    that it matched on the *outermost* constructor only, so
    `Gen.flip (.subst _ (.var x) …)` — which is exactly what
    `Gen.fieldBlockContra` builds inside a contravariant chain — answered `none`
    and was therefore accepted as `Normal`, although the block it wraps is a
    premise waiting to be handed out.  §68.4's calculation that `handOut?`
    "cannot host" the `flip` step is about *pushing* a `flip` into a `base`
    (`declSize` does not move, so the contract's `<` fails); handing the *inner*
    block out under a `flip` moves `declSize` by exactly as much as it does
    without one, because `Gen.declSize (.flip g) = g.declSize`. -/
noncomputable def Gen.handOut? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option { g' : Gen D Δ Γ p a b //
      g'.npromoAt ≤ g.npromoAt ∧ g'.declSize < g.declSize ∧
      (∀ s ∈ g'.roots, Roots.Covers g.roots s) ∧ g'.nodes.Sublist g.nodes ∧
      ∀ S : GenKinds, g.Uses S → g'.Uses S } :=
  match g with
  | .subst T_d (.var x) αs αs' _ _ hv _ _ _ _ _ ps => by
      have hinv := hv.var_inv
      have h := Gen.handOutVar (αs := αs) (αs' := αs') hinv.choose
        hinv.choose_spec.1 x hinv.choose_spec.2.1 hinv.choose_spec.2.2 ps
      refine some ⟨.base h.1, ?_, ?_, ?_, ?_, fun _ _ => trivial⟩
      · simp only [Gen.npromoAt, h.2.1]
        exact le_sumUpTo (fun j hj => (ps j hj).npromoAt p) _ hinv.choose_spec.1
      · simp only [Gen.declSize, Value.var.sizeOf_spec]
        omega
      · intro s hs
        simp only [Gen.roots] at hs ⊢
        refine Roots.Covers.refl ?_
        exact Roots.subset_ofFamL _ _ _ hinv.choose_spec.1 (h.2.2.1 hs)
      · simp only [Gen.nodes]
        exact List.Sublist.trans h.2.2.2
          (sublist_flatMapUpTo (fun i hi => (ps i hi).nodes) _ hinv.choose_spec.1)
  | .subst T_d (.lit l) αs αs' τs τs' _ _ _ _ _ _ _ => by
      have h := Gen.litRefl (D := D) (Δ := Δ) (Γ := Γ) (p := p) (T_d := T_d)
        (αs := αs) (αs' := αs') (τs := τs) (τs' := τs') l
      refine some ⟨.base h.1, ?_, ?_, ?_, ?_, fun _ _ => trivial⟩
      · simp only [Gen.npromoAt, h.2.1]
        exact Nat.zero_le _
      · simp only [Gen.declSize, Value.lit.sizeOf_spec]
        omega
      · simpa only [Gen.roots] using Roots.covers_ofV_of_npromo_zero h.2.1 _
      · simp only [Gen.nodes, h.2.2]
        exact List.nil_sublist _
  | .subst _ (.bot _) αs αs' _ _ _ hwf har _ _ hok _ => by
      have h := Gen.botTrivial (Γ := Γ) (p := p) (αs := αs) (αs' := αs') hwf har hok
      refine some ⟨.base h.1, ?_, ?_, ?_, ?_, fun _ _ => trivial⟩
      · simp only [Gen.npromoAt, h.2.1]
        exact Nat.zero_le _
      · simp only [Gen.declSize, Value.bot.sizeOf_spec]
        omega
      · simpa only [Gen.roots] using Roots.covers_ofV_of_npromo_zero h.2.1 _
      · simp only [Gen.nodes, h.2.2]
        exact List.nil_sublist _
  | .flip g₀ => (Gen.handOut? g₀).map fun w =>
      ⟨.flip w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
        fun S hS => Gen.Uses.flip hS (w.2.2.2.2.2 S (Gen.Uses.of_flip hS))⟩
  | .both g₀ g₁ =>
      ((Gen.handOut? g₀).map (fun w => ⟨.both w.1 g₁, by
          have := w.2.1
          simp only [Gen.npromoAt]; omega, by
          have := w.2.2.1
          simp only [Gen.declSize]; omega, by
          intro s hs
          simp only [Gen.roots, List.mem_append] at hs
          rcases hs with hs | hs
          · exact (w.2.2.2.1 s hs).mono (by
              simp only [Gen.roots]; exact List.subset_append_left _ _)
          · exact Roots.Covers.refl (by
              simp only [Gen.roots, List.mem_append]; exact Or.inr hs), by
          simp only [Gen.nodes]
          exact append_sublist_append w.2.2.2.2.1 (List.Sublist.refl _),
          fun S hS => Gen.Uses.both hS (w.2.2.2.2.2 S (Gen.Uses.of_both hS).1)
            (Gen.Uses.of_both hS).2⟩)).orElse
        (fun _ => (Gen.handOut? g₁).map (fun v => ⟨.both g₀ v.1, by
          have := v.2.1
          simp only [Gen.npromoAt]; omega, by
          have := v.2.2.1
          simp only [Gen.declSize]; omega, by
          intro s hs
          simp only [Gen.roots, List.mem_append] at hs
          rcases hs with hs | hs
          · exact Roots.Covers.refl (by
              simp only [Gen.roots, List.mem_append]; exact Or.inl hs)
          · exact (v.2.2.2.1 s hs).mono (by
              simp only [Gen.roots]; exact List.subset_append_right _ _), by
          simp only [Gen.nodes]
          exact append_sublist_append (List.Sublist.refl _) v.2.2.2.2.1,
          fun S hS => Gen.Uses.both hS (Gen.Uses.of_both hS).1
            (v.2.2.2.2.2 S (Gen.Uses.of_both hS).2)⟩))
  | _ => none

/-! ### Computing `Gen.handOut?` through `flip` and `both`

`Gen.handOut?` admits **no equational theorems** — its `subst` branches match on
the declared type, and the equation generator cannot discharge the overlap
assumptions — so a caller cannot `rw` it.  The four facts below are what the
`flip`/`both` transparency is actually used for downstream (§69.2), and each is
a definitional unfolding of exactly one constructor, so `show` reaches it. -/

/-- Handing out under a `flip` declines exactly when it declines underneath. -/
theorem Gen.handOut?_flip_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b} (hn : g.handOut? = none) :
    (Gen.flip g).handOut? = none := by
  show Option.map _ (Gen.handOut? g) = none
  rw [hn]
  rfl

/-- …and conversely. -/
theorem Gen.handOut?_of_flip_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b}
    (hn : (Gen.flip g).handOut? = none) : g.handOut? = none := by
  cases hg : Gen.handOut? g with
  | none => rfl
  | some w =>
      exfalso
      have hs : ((Gen.flip g).handOut?).isSome = true := by
        show (Option.map _ (Gen.handOut? g)).isSome = true
        rw [hg]
        rfl
      rw [hn] at hs
      exact absurd hs (by simp)

/-- Handing out under a `both` declines exactly when it declines on both
    sides. -/
theorem Gen.handOut?_both_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {g₀ : Gen D Δ Γ .covariant a b} {g₁ : Gen D Δ Γ .covariant b a}
    (h₀ : g₀.handOut? = none) (h₁ : g₁.handOut? = none) :
    (Gen.both g₀ g₁).handOut? = none := by
  show ((Option.map _ (Gen.handOut? g₀)).orElse _) = none
  rw [h₀, h₁]
  rfl

/-- …and conversely, on both sides at once. -/
theorem Gen.handOut?_of_both_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {g₀ : Gen D Δ Γ .covariant a b} {g₁ : Gen D Δ Γ .covariant b a}
    (hn : (Gen.both g₀ g₁).handOut? = none) :
    g₀.handOut? = none ∧ g₁.handOut? = none := by
  have hg₀ : g₀.handOut? = none := by
    cases hg : Gen.handOut? g₀ with
    | none => rfl
    | some w =>
        exfalso
        have hs : ((Gen.both g₀ g₁).handOut?).isSome = true := by
          show ((Option.map _ (Gen.handOut? g₀)).orElse _).isSome = true
          rw [hg]
          rfl
        rw [hn] at hs
        exact absurd hs (by simp)
  refine ⟨hg₀, ?_⟩
  cases hg : Gen.handOut? g₁ with
  | none => rfl
  | some v =>
      exfalso
      have hs : ((Gen.both g₀ g₁).handOut?).isSome = true := by
        show ((Option.map _ (Gen.handOut? g₀)).orElse _).isSome = true
        rw [hg₀, hg]
        rfl
      rw [hn] at hs
      exact absurd hs (by simp)

/-! ## Handing out along a chain

`_drop_trivial` in the model normalises one element at a time; in Lean it is
simpler to normalise the whole chain at once, which is the same thing since the
step is `comp₁`-neutral and each element's `comp₂` drops independently.

As with `GenChain.dropReflCons`, the *failure* carries information — that no
element is a block over a variable, a literal or `⊥` — and returning it as a
certificate rather than as `none` is what lets the descents rule those declared
types out. -/

/-- No element of the chain is a `subst` block whose declared type is a type
    variable, a literal or `⊥`. -/
def GenChain.Normal {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.handOut? = none
  | _, _, .cons g c => g.handOut? = none ∧ c.Normal

/-- **Handing out every premise the chain is ready to hand out**, or certifying
    that there is none to hand out.  The chain keeps its endpoints, `comp₁` does
    not rise and `comp₂` strictly drops — stronger than `MLt`, and stated that
    way because the two facts are what compose along the chain.  `MLt.of_lt₂`
    turns them into the decrease `decreasing_by` wants. -/
noncomputable def GenChain.handOut {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    { c' : GenChain D Δ Γ p a b // c'.npromoAt ≤ c.npromoAt ∧ c'.decl < c.decl ∧
      (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Sublist c.nodes ∧
      ∀ S : GenKinds, c.AllUses S → c'.AllUses S } ⊕'
      PLift c.Normal
  | _, _, .single g =>
      match hg : g.handOut? with
      | none => .inr ⟨hg⟩
      | some w => .inl ⟨.single w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
          fun S hS => w.2.2.2.2.2 S hS⟩
  | _, _, .cons g c =>
      match hg : g.handOut?, GenChain.handOut c with
      | none, .inr hn => .inr ⟨hg, hn.down⟩
      | none, .inl v => by
          refine .inl ⟨.cons g v.1, ?_, ?_, ?_, ?_, ?_⟩
          · have := v.2.1
            simp only [GenChain.npromoAt]
            omega
          · have := v.2.2.1
            simp only [GenChain.decl]
            omega
          · exact GenChain.covers_cons g.covers_self v.2.2.2.1
          · simp only [GenChain.nodes]
            exact append_sublist_append (List.Sublist.refl _) v.2.2.2.2.1
          · exact fun S hS => ⟨hS.1, v.2.2.2.2.2 S hS.2⟩
      | some w, .inr _ => by
          refine .inl ⟨.cons w.1 c, ?_, ?_, ?_, ?_, ?_⟩
          · have := w.2.1
            simp only [GenChain.npromoAt]
            omega
          · have := w.2.2.1
            simp only [GenChain.decl]
            omega
          · exact GenChain.covers_cons w.2.2.2.1 c.covers_self
          · simp only [GenChain.nodes]
            exact append_sublist_append w.2.2.2.2.1 (List.Sublist.refl _)
          · exact fun S hS => ⟨w.2.2.2.2.2 S hS.1, hS.2⟩
      | some w, .inl v => by
          refine .inl ⟨.cons w.1 v.1, ?_, ?_, ?_, ?_, ?_⟩
          · have := w.2.1
            have := v.2.1
            simp only [GenChain.npromoAt]
            omega
          · have := w.2.2.1
            have := v.2.2.1
            simp only [GenChain.decl]
            omega
          · exact GenChain.covers_cons w.2.2.2.1 v.2.2.2.1
          · simp only [GenChain.nodes]
            exact append_sublist_append w.2.2.2.2.1 v.2.2.2.2.1
          · exact fun S hS => ⟨w.2.2.2.2.2 S hS.1, v.2.2.2.2.2 S hS.2⟩

/-! ## Dropping a reflexivity element

An element that denotes `a = b` can be removed from a chain outright.  Every
`Gen` has strictly positive `comp₂ + comp₃` — a `base` element carries a
derivation of size at least one, and the symbolic ones carry a declared type — so
removing one always orders the step, by `comp₂` when the element was symbolic and
by `comp₃` when it was real.

A one-element chain is never dropped: `compose` answers it with `Gen.denote`,
which is not a recursive call and so needs no measure. -/

/-- Every value has positive size. -/
theorem Value.sizeOf_pos (v : Value) : 0 < sizeOf v := by
  cases v with
  | lit _ => simp; omega
  | var _ => simp; omega
  | tuple _ => simp; omega
  | mutBorrow _ _ _ => simp; omega
  | shrBorrow _ _ => simp; omega
  | mutLoan _ _ => simp; omega
  | shrLoan _ _ => simp; omega
  | box _ => simp; omega
  | adt _ _ _ => simp; omega
  | cons _ _ _ _ _ => simp; omega
  | bot _ => simp; omega

/-- Every derivation has positive size. -/
theorem SubtypeVT.size_pos {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) : 0 < h.size := by
  cases h with
  | covariant _ => simp only [SubtypeVT.size]; omega
  | contravariant _ => simp only [SubtypeVT.size]; omega
  | invariant _ _ => simp only [SubtypeVT.size]; omega

/-- **No element is free.**  Which is what makes removing one order the step:
    either its declared type or its derivation has to go. -/
theorem Gen.declSize_add_mass_pos {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    0 < g.declSize + g.mass := by
  induction g with
  | base h =>
      simp only [Gen.declSize, Gen.mass]
      have := h.size_pos
      omega
  | subst _ σ =>
      simp only [Gen.declSize]
      have := Value.sizeOf_pos σ
      omega
  | declSub _ σ_c _ _ _ =>
      simp only [Gen.declSize]
      have := Value.sizeOf_pos σ_c
      omega
  | flip _ ih => simpa only [Gen.declSize, Gen.mass] using ih
  | both _ _ ih _ =>
      simp only [Gen.declSize, Gen.mass]
      omega

/-- **Recognising an element that denotes reflexivity.**  A `base` element built
    by `Subtype-Refl`, or a `declSub` element whose two declared types agree. -/
noncomputable def Gen.isRefl? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Option (PLift (a = b))
  | .base h =>
      match p, h with
      | _, .covariant (.refl he) => some ⟨he⟩
      | _, .contravariant (.refl he) => some ⟨he.symm⟩
      | _, .invariant (.refl he) _ => some ⟨he⟩
      | _, .invariant _ (.refl he) => some ⟨he.symm⟩
      | _, _ => none
  | .subst .. => none
  | .declSub _ σ_c σ_p _ _ _ _ _ _ _ _ _ _ =>
      @dite _ (σ_c = σ_p) (Classical.propDecidable _)
        (fun h => some ⟨by rw [h]⟩) (fun _ => none)
  | .flip g =>
      match g.isRefl? with
      | none => none
      | some h => some ⟨h.down.symm⟩
  | .both g g' =>
      match g.isRefl?, g'.isRefl? with
      | some h, _ => some ⟨h.down⟩
      | _, some h => some ⟨h.down.symm⟩
      | _, _ => none

/-- Reflexivity under a `flip` is reflexivity underneath. -/
theorem Gen.isRefl?_of_flip_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b}
    (hn : (Gen.flip g).isRefl? = none) : g.isRefl? = none := by
  simp only [Gen.isRefl?] at hn
  cases hg : Gen.isRefl? g with
  | none => rfl
  | some v => rw [hg] at hn; exact absurd hn (Option.some_ne_none _)

/-- …and it is rebuilt by a `flip`. -/
theorem Gen.isRefl?_flip_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {g : Gen D Δ Γ p a b} (hn : g.isRefl? = none) :
    (Gen.flip g).isRefl? = none := by
  simp only [Gen.isRefl?, hn]

/-- Reflexivity under a `both` is reflexivity of its first component. -/
theorem Gen.isRefl?_of_both_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {g₀ : Gen D Δ Γ .covariant a b} {g₁ : Gen D Δ Γ .covariant b a}
    (hn : (Gen.both g₀ g₁).isRefl? = none) : g₀.isRefl? = none := by
  simp only [Gen.isRefl?] at hn
  cases hg : Gen.isRefl? g₀ with
  | none => rfl
  | some v => rw [hg] at hn; exact absurd hn (Option.some_ne_none _)

/-- ⚠ **§71: reflexivity under a `both` is reflexivity of *either* component.**
    `Gen.isRefl?` used to read the first component only, which is what §69.8 and
    §70.6 recorded as the `both` blindness.  It now reads both, so that
    normalisation removes an element whose endpoints are equal *because the
    second half is a `Subtype-Refl`* — R5's `refl` sub-row (§70.8). -/
theorem Gen.isRefl?_of_both_eq_none_right {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {g₀ : Gen D Δ Γ .covariant a b}
    {g₁ : Gen D Δ Γ .covariant b a}
    (hn : (Gen.both g₀ g₁).isRefl? = none) : g₁.isRefl? = none := by
  simp only [Gen.isRefl?] at hn
  cases hg : Gen.isRefl? g₁ with
  | none => rfl
  | some v =>
      rw [hg] at hn
      cases hg' : Gen.isRefl? g₀ with
      | none => rw [hg'] at hn; exact absurd hn (Option.some_ne_none _)
      | some v' => rw [hg'] at hn; exact absurd hn (Option.some_ne_none _)

/-- …and it is rebuilt by a `both` — ⚠ from **both** components since §71. -/
theorem Gen.isRefl?_both_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {g₀ : Gen D Δ Γ .covariant a b} {g₁ : Gen D Δ Γ .covariant b a}
    (hn : g₀.isRefl? = none) (hn' : g₁.isRefl? = none) :
    (Gen.both g₀ g₁).isRefl? = none := by
  simp only [Gen.isRefl?, hn, hn']

/-- Every element of the chain is a non-reflexivity element.  Descending a
    `Subtype-Refl` node is the one descent that does not shrink it, so every
    descent asks for this. -/
def GenChain.NoRefl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.isRefl? = none
  | _, _, .cons g c => g.isRefl? = none ∧ c.NoRefl

/-- **Dropping the first element that denotes reflexivity, or certifying that
    there is none.**

    Stated on a `cons` chain, because a one-element chain may itself *be* a
    reflexivity element and there is nothing to drop then — `compose` answers
    `.single g` with `Gen.denote`, which is not a recursive call and needs no
    measure.

    Producing the `NoRefl` certificate here, rather than deriving it afterwards
    from a `none` answer, is what lets the descents ask for it: each branch that
    finds no reflexivity element already holds the two facts that make it up. -/
noncomputable def GenChain.dropReflCons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a m b : Value} → (g : Gen D Δ Γ p a m) →
    (c : GenChain D Δ Γ p m b) → (GenChain.cons g c).Normal →
    { c' : GenChain D Δ Γ p a b //
      c'.npromoAt ≤ (GenChain.cons g c).npromoAt ∧
      c'.decl ≤ (GenChain.cons g c).decl ∧
      c'.mass ≤ (GenChain.cons g c).mass ∧
      c'.decl + c'.mass < (GenChain.cons g c).decl + (GenChain.cons g c).mass ∧
      c'.Normal ∧
      (∀ s ∈ c'.roots, Roots.Covers (GenChain.cons g c).roots s) ∧
      c'.nodes.Sublist (GenChain.cons g c).nodes ∧
      ∀ S : GenKinds, (GenChain.cons g c).AllUses S → c'.AllUses S } ⊕'
      PLift (GenChain.cons g c).NoRefl
  | _, _, _, g, c, hnorm =>
      match hg : g.isRefl? with
      | some h => by
          have he := h.down
          subst he
          have hpos := g.declSize_add_mass_pos
          refine .inl ⟨c, ?_, ?_, ?_, ?_, hnorm.2, ?_, ?_, fun _ hS => hS.2⟩
          · simp only [GenChain.npromoAt]; omega
          · simp only [GenChain.decl]; omega
          · simp only [GenChain.mass]; omega
          · simp only [GenChain.decl, GenChain.mass]; omega
          · refine GenChain.covers_of_subset ?_
            intro x hx
            simp only [GenChain.roots, List.mem_append]
            exact Or.inr hx
          · simp only [GenChain.nodes]
            exact List.sublist_append_right _ _
      | none => by
          exact match c, hnorm with
          | .single g', hnorm =>
              match hg' : g'.isRefl? with
              | some h => by
                  have he := h.down
                  subst he
                  have hpos := g'.declSize_add_mass_pos
                  refine .inl ⟨.single g, ?_, ?_, ?_, ?_, hnorm.1, ?_, ?_,
                    fun _ hS => hS.1⟩
                  · simp only [GenChain.npromoAt]; omega
                  · simp only [GenChain.decl]; omega
                  · simp only [GenChain.mass]; omega
                  · simp only [GenChain.decl, GenChain.mass]; omega
                  · refine GenChain.covers_of_subset ?_
                    intro x hx
                    simp only [GenChain.roots, List.mem_append]
                    exact Or.inl hx
                  · simp only [GenChain.nodes]
                    exact List.sublist_append_left _ _
              | none => .inr ⟨hg, hg'⟩
          | .cons g' c', hnorm =>
              match GenChain.dropReflCons g' c' hnorm.2 with
              | .inr hn => .inr ⟨hg, hn.down⟩
              | .inl w => by
                  have h₁ := w.2.1
                  have h₂ := w.2.2.1
                  have h₃ := w.2.2.2.1
                  have h₄ := w.2.2.2.2.1
                  simp only [GenChain.npromoAt, GenChain.decl, GenChain.mass]
                    at h₁ h₂ h₃ h₄
                  refine .inl ⟨.cons g w.1, ?_, ?_, ?_, ?_,
                    ⟨hnorm.1, w.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
                  · simp only [GenChain.npromoAt]; omega
                  · simp only [GenChain.decl]; omega
                  · simp only [GenChain.mass]; omega
                  · simp only [GenChain.decl, GenChain.mass]; omega
                  · exact GenChain.covers_cons g.covers_self w.2.2.2.2.2.2.1
                  · simp only [GenChain.nodes]
                    exact append_sublist_append (List.Sublist.refl _)
                      w.2.2.2.2.2.2.2.1
                  · exact fun S hS => ⟨hS.1, w.2.2.2.2.2.2.2.2 S hS.2⟩

/-- **Dropping reflexivity elements to a fixpoint.**  Ordered by `comp₂ + comp₃`:
    removing an element takes away its contribution to both, and at least one
    strictly (`Gen.declSize_add_mass_pos`).  `Normal` is preserved, since dropping
    only removes elements.

    Nothing rises, so the step is an `MLe` — which is what lets the *caller* order
    a descent performed after normalisation against the state it was given
    (`Descends.trans_MLe`). -/
noncomputable def GenChain.dropRefls {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.Normal → c.decl + c.mass < n →
    { g : Gen D Δ Γ p a b // MLe (GenChain.single g).measure c.measure ∧
      (GenChain.single g).nodes.Sublist c.nodes } ⊕'
    { c' : GenChain D Δ Γ p a b //
      MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
      (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Sublist c.nodes ∧
      ∀ S : GenKinds, c.AllUses S → c'.AllUses S }
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, _, _, c, hnorm, h => by
      exact match c, hnorm, h with
        | .single g, _, _ => .inl ⟨g, MLe.rfl _, List.Sublist.refl _⟩
        | .cons g c', hnorm, h =>
            match GenChain.dropReflCons g c' hnorm with
            | .inr hnr => .inr ⟨.cons g c', MLe.rfl _, hnorm, hnr.down,
                (GenChain.cons g c').covers_self, List.Sublist.refl _,
                fun _ hS => hS⟩
            | .inl w => by
                have hf := w.2.2.2.2.1
                have hstep : MLe w.1.measure (GenChain.cons g c').measure :=
                  MLe.of_le w.2.1 w.2.2.1 w.2.2.2.1
                exact match GenChain.dropRefls n w.1 w.2.2.2.2.2.1 (by omega) with
                  | .inl r => .inl ⟨r.1, MLe.trans r.2.1 hstep,
                      List.Sublist.trans r.2.2 w.2.2.2.2.2.2.2.1⟩
                  | .inr r => .inr ⟨r.1, MLe.trans r.2.1 hstep, r.2.2.1, r.2.2.2.1,
                      GenChain.covers_trans r.2.2.2.2.1 w.2.2.2.2.2.2.1,
                      List.Sublist.trans r.2.2.2.2.2.1 w.2.2.2.2.2.2.2.1,
                      fun S hS => r.2.2.2.2.2.2 S (w.2.2.2.2.2.2.2.2 S hS)⟩

/-! ## Normalisation as a loop

The first place the measure actually *orders a recursion*.  `GenChain.handOut`
strictly decreases `comp₂` every time it fires, so handing out repeatedly
terminates on `comp₂` alone — no interaction with `comp₁` or `comp₃`.

Written in fuel form, matching `Subtype.trans` and `SharedSubtype.trans`
(see the header of `BC.Proofs.SubtypeTTrans`). -/

/-- **Normalise a chain: hand out until nothing is left to hand out.**  The result
    has the same endpoints, no larger `comp₁`, and is `Normal` — no element is a
    block over a type variable, a literal or `⊥`. -/
noncomputable def GenChain.normalize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.decl < n →
    { c' : GenChain D Δ Γ p a b // c'.npromoAt ≤ c.npromoAt ∧ c'.Normal }
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, _, _, c, h =>
      match GenChain.handOut c with
      | .inr hn => ⟨c, Nat.le_refl _, hn.down⟩
      | .inl w =>
          let r := GenChain.normalize n w.1 (by have := w.2.2.1; omega)
          ⟨r.1, Nat.le_trans r.2.1 w.2.1, r.2.2⟩

/-- **Full normalisation.**  Hand out until nothing is left to hand out, then drop
    reflexivity elements to a fixpoint.  The result is either a single element —
    which `compose` answers with `Gen.denote`, needing no measure — or a chain
    that is both `Normal` and `NoRefl`, which is exactly the hypothesis every
    descent asks for.

    Ordered by `comp₂`: `GenChain.handOut` strictly decreases it, and
    `GenChain.dropRefls` (ordered by `comp₂ + comp₃`) does not increase it.

    The postcondition is `MLe`, not a componentwise `≤`: handing out a premise
    over a type variable, a literal or `⊥` **raises `comp₃`** while dropping
    `comp₂`.  `Descends.trans_MLe` is what turns that into a decrease for the
    caller. -/
noncomputable def GenChain.normaliseFull {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) → c.decl < n →
    { g : Gen D Δ Γ p a b // MLe (GenChain.single g).measure c.measure ∧
      (GenChain.single g).nodes.Sublist c.nodes } ⊕'
    { c' : GenChain D Δ Γ p a b //
      MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
      (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Sublist c.nodes ∧
      ∀ S : GenKinds, c.AllUses S → c'.AllUses S }
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, _, _, c, h =>
      match GenChain.handOut c with
      | .inl w =>
          match GenChain.normaliseFull n w.1 (by have := w.2.2.1; omega) with
          | .inl r => .inl ⟨r.1, MLe.trans r.2.1 (MLe.of_lt₂ w.2.1 w.2.2.1),
              List.Sublist.trans r.2.2 w.2.2.2.2.1⟩
          | .inr r =>
              .inr ⟨r.1, MLe.trans r.2.1 (MLe.of_lt₂ w.2.1 w.2.2.1), r.2.2.1,
                r.2.2.2.1, GenChain.covers_trans r.2.2.2.2.1 w.2.2.2.1,
                List.Sublist.trans r.2.2.2.2.2.1 w.2.2.2.2.1,
                fun S hS => r.2.2.2.2.2.2 S (w.2.2.2.2.2 S hS)⟩
      | .inr hnorm =>
          GenChain.dropRefls (c.decl + c.mass + 1) c hnorm.down
            (Nat.lt_succ_self _)

end BorrowCheck.BC

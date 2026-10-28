module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetIte

@[expose] public section

/-!
# The `chain_forget` head decomposition at a tuple (D-TUP)

As at an if-then-else (`ChainForgetIte.lean`), a chain from `tuple(σ⃗)` may wrap it in loans,
step under them, remove them, step the components (ExtSubtype-Tuple), compose in the sealed
context, or forget the whole wrapped value (a *stop*). `TupSpine a ρ⃗` relates such a wrapped
tuple to its components, each under the shared-loan wrappers of `a`.

All components are followed at once: a step binding `X` is simulated by one step (or none) per
component, the components binding pairwise disjoint parts of `X` (ExtSubtype-Tuple splits the
bindable lifetimes, ExtForgettable-Tuple too). Along the chain this splits the budget: the
components' chains bind, together, at most what the chain binds (`chainForget.tuple_inv`).

The components' chains and forgettability are obtained in `ext(Γ₀)` (each step of a component
drops the lifetimes its siblings bind in that step from the consumed set). Whether they also hold
when the siblings' budgets are consumed (Forgettable-Tuple / HasType-Tuple) is a separate
question (W-GROW), deliberately kept out of this decomposition: the result records exactly the
budget each component's chain binds, which is what a consumed-set argument needs.

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `a` is a tuple wrapped in loans, and `ρ⃗` are its components under the shared-loan wrappers of
    `a` (the mutable and reserved loan wrappers are dropped). Proof-only. -/
inductive TupSpine : BC.Value → List BC.Value → Prop where
  | head {a : BC.Value} {τs : List BC.Value} : a = .tuple τs → TupSpine a τs
  | mutLoan {a a' : BC.Value} {ρs : List BC.Value} {α : Option Lifetime} :
      a = .mutLoan α a' → TupSpine a' ρs → TupSpine a ρs
  | resLoan {a a' τ_p τ_c : BC.Value} {ρs : List BC.Value} {α β : Option Lifetime} :
      a = .resLoan α τ_p τ_c β a' → TupSpine a' ρs → TupSpine a ρs
  | shrLoan {a a' : BC.Value} {ρs ρs' : List BC.Value} {α : Option Lifetime} :
      a = .shrLoan α a' → ρs = ρs'.map (.shrLoan α) → TupSpine a' ρs' → TupSpine a ρs

/-- The heads a `TupSpine` source may have. -/
def TupSpineHead : BC.Value → Prop
  | .tuple _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace TupSpine

theorem head_ok {a : BC.Value} {ρs : List BC.Value} (h : TupSpine a ρs) : TupSpineHead a := by
  cases h with
  | head he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ _ => subst he; trivial

theorem tuple_inv {τs ρs : List BC.Value} (h : TupSpine (.tuple τs) ρs) : ρs = τs := by
  cases h with
  | head he => cases he; rfl
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem mutLoan_inv {α : Option BC.LftVar} {τ : BC.Value} {ρs : List BC.Value}
    (h : TupSpine (.mutLoan α τ) ρs) : TupSpine τ ρs := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem resLoan_inv {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value} {ρs : List BC.Value}
    (h : TupSpine (.resLoan α τ_p τ_c β τ_f) ρs) : TupSpine τ_f ρs := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ : BC.Value} {ρs : List BC.Value}
    (h : TupSpine (.shrLoan α τ) ρs) : ∃ ρs', ρs = ρs'.map (.shrLoan α) ∧ TupSpine τ ρs' := by
  cases h with
  | shrLoan he hρ hi =>
    injection he with hα hτ
    rw [BC.LftVar.monadLift_inj] at hα
    subst hα hτ
    exact ⟨_, hρ, hi⟩
  | head he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he

end TupSpine

/-- Replacing dead lifetimes keeps a `TupSpine` head. -/
theorem TupSpineHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : TupSpineHead τ) {Γ : BC.LftCtx}
    {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | tuple _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | lit _ | var _ | ifThenElse _ _ _ | mutBorrow _ _ _ | shrBorrow _ _ | resBorrow _ _ _ _
  | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _ | box _ =>
    simp [TupSpineHead] at h

/-! ### Disjoint parts of the bindable lifetimes -/

/-- `Xs` assigns to each component a part of `E`, the parts being pairwise disjoint.
    Proof-only. -/
def XsOk (E : Finset Lifetime) (Xs : Nat → Finset Lifetime) : Prop :=
  (∀ i, Xs i ⊆ E) ∧ ∀ i j, i ≠ j → Disjoint (Xs i) (Xs j)

namespace XsOk

theorem mono {E E' : Finset Lifetime} {Xs : Nat → Finset Lifetime} (h : XsOk E Xs)
    (hE : E ⊆ E') : XsOk E' Xs :=
  ⟨fun i => (h.1 i).trans hE, h.2⟩

theorem empty (E : Finset Lifetime) : XsOk E (fun _ => ∅) :=
  ⟨fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _⟩

/-- At most one part contains a given lifetime, and only if `E` does. -/
theorem sum_le {E : Finset Lifetime} {Xs : Nat → Finset Lifetime} (h : XsOk E Xs)
    (γ : Lifetime) (k : Nat) :
    ∑ i ∈ Finset.range k, (if γ ∈ Xs i then 1 else 0) ≤ if γ ∈ E then 1 else 0 := by
  rw [← Finset.card_filter]
  by_cases hγ : γ ∈ E
  case pos =>
    rw [if_pos hγ, Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (h.2 i j hne) hi.2 hj.2
  case neg =>
    rw [if_neg hγ, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hγ (h.1 i hi)

end XsOk

/-- The parts of a split. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Split.xsOk {Γ : BC.ExtLftCtx} {Γs : List BC.ExtLftCtx}
    (hs : Γ.Split Γs) :
    XsOk Γ.exists (fun i => if h : i < Γs.length then Γs[i].exists else ∅) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i < Γs.length
    case pos =>
      simp only [hi, dif_pos]
      intro x hx
      exact hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hx⟩)
    case neg =>
      simp only [hi, dif_neg, not_false_eq_true]
      exact Finset.empty_subset _
  · by_cases hi : i < Γs.length
    case pos =>
      by_cases hj : j < Γs.length
      case pos =>
        simp only [hi, hj, dif_pos]
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact hs.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij (Fin.val_eq_of_eq he))
      case neg =>
        simp only [hj, dif_neg, not_false_eq_true]
        exact Finset.disjoint_empty_right _
    case neg =>
      simp only [hi, dif_neg, not_false_eq_true]
      exact Finset.disjoint_empty_left _

/-- Dropping the consumed lifetimes of a context: the context with the same lifetime context and
    bindable lifetimes, consuming nothing, is equivalent. -/
theorem extCtx_equiv_plain (Γ : BC.ExtLftCtx) :
    Γ.Equiv ⟨Γ.ctx, Γ.exists, ∅⟩ :=
  ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl, Finset.empty_subset _⟩

/-! ### Forgetting a wrapped tuple -/

section Forget

variable {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}

theorem _root_.BorrowCheck.BC.ExtForgettable.tuple_inv' {τs : List BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.tuple τs)) :
    ∃ Γs : List BC.ExtLftCtx, Γ.Split Γs ∧ Γs.length = τs.length ∧
      ∀ i (hi : i < τs.length) (hi' : i < Γs.length),
        BC.ExtForgettable D Δ Γs[i] μ Α inside τs[i] := by
  cases h with
  | tuple hv hsplit hlenΓ hfields =>
    cases hv
    exact ⟨_, hsplit, hlenΓ, fun i hi _ => hfields i hi⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

end Forget

/-- **Forgetting a wrapped tuple forgets its components**, at the same `μ^?` and `inside`, in
    contexts binding pairwise disjoint parts of the bindable lifetimes. -/
theorem TupSpine.xf {Γ₀ : BC.LftCtx} :
    ∀ {a : BC.Value} {ρs : List BC.Value}, TupSpine a ρs → ∀ {Γ : BC.ExtLftCtx}
      {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}, Γ.ctx = Γ₀ →
      BC.ExtForgettable D Δ Γ μ Α inside a →
      ∃ Xs, XsOk Γ.exists Xs ∧ ∀ i (hi : i < ρs.length),
        BC.ExtForgettable D Δ ⟨Γ₀, Xs i, ∅⟩ μ Α inside ρs[i] := by
  intro a ρs h
  induction h with
  | head he =>
    intro Γ μ Α inside hΓ hf
    subst he hΓ
    obtain ⟨Γs, hsplit, hlen, hfields⟩ := hf.tuple_inv'
    refine ⟨_, hsplit.xsOk, fun i hi => ?_⟩
    have hi' : i < Γs.length := by omega
    have hx := (BC.ExtSubtype.equiv_all.2 (hfields i hi hi') _ (extCtx_equiv_plain _))
    rw [hsplit.ctx_eq i hi'] at hx
    simp only [hi', dif_pos]
    exact hx
  | mutLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨Xs, hXs, hx⟩ := ih (Γ := Γ.seal) hΓ hf.mutLoan_inv'
    exact ⟨Xs, hXs.mono (by simp), hx⟩
  | resLoan he _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he
    obtain ⟨Xs, hXs, hx⟩ := ih (Γ := Γ.seal) hΓ hf.resLoan_inv'.mutLoan_inv'
    exact ⟨Xs, hXs.mono (by simp), hx⟩
  | @shrLoan a a' ρs ρs' α he hρ _ ih =>
    intro Γ μ Α inside hΓ hf
    subst he hρ hΓ
    obtain ⟨hnf, hin, hor⟩ := hf.shrLoan_inv_full
    obtain ⟨Xs, hXs, hx⟩ := ih (Γ := Γ.restrict α) rfl hin
    refine ⟨Xs, hXs.mono (restrict_exists_subset Γ α), fun i hi => ?_⟩
    have hi' : i < ρs'.length := by simpa using hi
    simp only [List.getElem_map]
    exact xf_shrLoan_rewrap (fun a ha hmem => hnf a ha
      (Finset.mem_union_left _ (restrict_exists_subset Γ α (hXs.1 i hmem)))) (hXs.1 i)
      (hx i hi') hor

/-! ### One step -/

/-- The outcome of one step from a wrapped tuple, binding a part of `E`: every component follows
    by at most one step (`BoxSeg`), or every component stops (`IteStop`), the components binding
    pairwise disjoint parts of `E`. Proof-only. -/
def TupStepResult (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ₀ : BC.LftCtx) (E : Finset Lifetime)
    (Α : BC.LftSet) (b : BC.Value) (ρs : List BC.Value) : Prop :=
  ∃ Xs, XsOk E Xs ∧
    ((∃ ρs', TupSpine b ρs' ∧ ρs'.length = ρs.length ∧
        ∀ i (hi : i < ρs.length) (hi' : i < ρs'.length),
          BoxSeg D Δ Γ₀ ⟨Γ₀, Xs i, ∅⟩ Α ρs[i] ρs'[i]) ∨
      ∀ i (hi : i < ρs.length), IteStop D Δ Γ₀ ⟨Γ₀, Xs i, ∅⟩ Α b ρs[i])

/-- Transforming a step result componentwise (a wrapper rule around the step). -/
theorem TupStepResult.map {Γ₀ : BC.LftCtx} {E E' : Finset Lifetime} {Α Α' : BC.LftSet}
    {b b' : BC.Value} {ρs : List BC.Value} (g g' : BC.Value → BC.Value)
    (h : TupStepResult D Δ Γ₀ E Α b ρs) (hE : E ⊆ E')
    (hsp : ∀ ρs', TupSpine b ρs' → TupSpine b' (ρs'.map g'))
    (hseg : ∀ X ⊆ E, ∀ ρ ρ', BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α ρ ρ' →
      BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' (g ρ) (g' ρ'))
    (hstop : ∀ X ⊆ E, ∀ ρ, IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α b ρ →
      IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' b' (g ρ)) :
    TupStepResult D Δ Γ₀ E' Α' b' (ρs.map g) := by
  obtain ⟨Xs, hXs, h⟩ := h
  refine ⟨Xs, hXs.mono hE, ?_⟩
  rcases h with ⟨ρs', hR, hlen, hs⟩ | hst
  case inl =>
    refine Or.inl ⟨ρs'.map g', hsp ρs' hR, by simp [hlen], fun i hi hi' => ?_⟩
    simp only [List.getElem_map]
    exact hseg (Xs i) (hXs.1 i) _ _ (hs i (by simpa using hi) (by simpa using hi'))
  case inr =>
    refine Or.inr fun i hi => ?_
    simp only [List.getElem_map]
    exact hstop (Xs i) (hXs.1 i) _ (hst i (by simpa using hi))

/-- `TupStepResult.map` with the identity on the components. -/
theorem TupStepResult.mapId {Γ₀ : BC.LftCtx} {E E' : Finset Lifetime} {Α Α' : BC.LftSet}
    {b b' : BC.Value} {ρs : List BC.Value}
    (h : TupStepResult D Δ Γ₀ E Α b ρs) (hE : E ⊆ E')
    (hsp : ∀ ρs', TupSpine b ρs' → TupSpine b' ρs')
    (hseg : ∀ X ⊆ E, ∀ ρ ρ', BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α ρ ρ' → BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' ρ ρ')
    (hstop : ∀ X ⊆ E, ∀ ρ, IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α b ρ → IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' b' ρ) :
    TupStepResult D Δ Γ₀ E' Α' b' ρs := by
  have h' := h.map id id hE (fun ρs' hR => by rw [List.map_id]; exact hsp ρs' hR) hseg hstop
  rwa [List.map_id] at h'

/-- A segment in a context binding a part of nothing binds nothing. -/
theorem BoxSeg.ofEmpty {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {Α : BC.LftSet} {ρ ρ' : BC.Value}
    (hX : X ⊆ ∅) (h : BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α ρ ρ') : BoxBaseSeg D Δ Γ₀ Α ρ ρ' := by
  have hX0 : X = ∅ := Finset.subset_empty.mp hX
  subst hX0
  rcases h with h | h | h
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr h
  case inr.inr => exact Or.inr h

/-- A segment binding nothing followed by a stop binding nothing is a stop binding nothing. -/
theorem IteStop.after_base {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {Α : BC.LftSet}
    {b ρ ρ₁ : BC.Value} (hX : X ⊆ ∅) (hs : BoxBaseSeg D Δ Γ₀ Α ρ ρ₁)
    (h : IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α b ρ₁) : IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α b ρ := by
  have hX0 : X = ∅ := Finset.subset_empty.mp hX
  subst hX0
  rcases hs with rfl | hs
  case inl => exact h
  case inr =>
    rcases h with ⟨X, hX, i, hx, hb⟩ | ⟨ρ', hs', i, hx, hb⟩
    case inl =>
      have hX0 : X = ∅ := Finset.subset_empty.mp hX
      subst hX0
      exact Or.inr ⟨ρ₁, hs, i, hx, hb⟩
    case inr =>
      rcases BoxBaseSeg.trans (Or.inr hs) (Or.inr hs') with h | h
      case inl =>
        subst h
        exact Or.inl ⟨∅, Finset.empty_subset _, i, hx, hb⟩
      case inr => exact Or.inr ⟨_, h, i, hx, hb⟩

/-! #### Componentwise wrapper lemmas (a part `X` of the restricted bindable lifetimes) -/

section Wrap

variable {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {α β : Option Lifetime} {X : Finset Lifetime}

private theorem le_of_restrict (hX : X ⊆ (Γ.restrict α).exists) :
    ∀ γ ∈ X, BC.LftLe Γ.ctx α (some γ) := by
  intro γ hγ
  have := hX hγ
  simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at this
  exact this.2

private theorem nf_part (hX : X ⊆ (Γ.restrict α).exists) {δ : Option Lifetime}
    (hδ : Γ.NotForbidden δ) : (⟨Γ.ctx, X, ∅⟩ : BC.ExtLftCtx).NotForbidden δ :=
  notForbidden_sub hδ (hX.trans (restrict_exists_subset Γ α))

private theorem nf_not_mem (hX : X ⊆ (Γ.restrict α).exists) {δ : Option Lifetime}
    (hδ : Γ.NotForbidden δ) : ∀ a, δ = some a → a ∉ X :=
  fun a ha hmem => hδ a ha (Finset.mem_union_left _ (restrict_exists_subset Γ α (hX hmem)))

/-- A component segment under ExtSubtype-SharedLoan (`α ≤ β`). -/
theorem BoxSeg.wrap_shrLoan (hX : X ⊆ (Γ.restrict α).exists) (hle : BC.LftLe Γ.ctx α β)
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β) {ρ ρ' : BC.Value}
    (h : BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ (insert β Α) ρ ρ') :
    BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α (.shrLoan α ρ) (.shrLoan β ρ') := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
  rcases h with rfl | hs | hs
  case inl =>
    refine Or.inr (Or.inr (.shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact BC.ExtSubtype.refl_ext _
  case inr.inl =>
    refine Or.inr (Or.inl (.shrLoan rfl rfl hle ⟨nf_part hX hnf.1, nf_part hX hnf.2⟩ ?_))
    rw [restrict_of_le (le_of_restrict hX)]
    exact hs
  case inr.inr =>
    refine Or.inr (Or.inr (.shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component stop under ExtSubtype-SharedLoan (`α ≤ β`). -/
theorem IteStop.wrap_shrLoan (hX : X ⊆ (Γ.restrict α).exists) (hle : BC.LftLe Γ.ctx α β)
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β) (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ)
    {b ρ : BC.Value} (h : IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ (insert β Α) b ρ) :
    IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α (.shrLoan β b) (.shrLoan α ρ) := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
  rcases h with ⟨X', hX', i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
  case inl =>
    have hX'' : X' ⊆ (Γ.restrict α).exists := (hX' : X' ⊆ X).trans hX
    obtain ⟨i', hx', hb'⟩ := rewrap_first (b := .shrLoan β b) (nf_not_mem hX'' hnf.1)
      hX'' hx subset_rfl hle (shr_side hnfΑ) hb (fun hB => .shrLoanInner rfl hB)
    exact Or.inl ⟨X', hX', i', hx', hb'⟩
  case inr =>
    obtain ⟨i', hx', hb'⟩ := rewrap_ext (b := .shrLoan β b) hx shr_side_ext hb
      (fun hB => .shrLoanInner rfl hB)
    refine Or.inr ⟨.shrLoan β ρ', .shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_, i', hx', hb'⟩
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component segment under ExtSubtype-SharedLoan-Subsumed (`α ≤ β ∈ Α`). -/
theorem BoxSeg.wrap_subsumed (hX : X ⊆ (Γ.restrict α).exists) (hβ : β ∈ Α)
    (hle : BC.LftLe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β) {ρ ρ' : BC.Value}
    (h : BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α ρ ρ') :
    BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α (.shrLoan α ρ) ρ' := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
  have hfn : BC.ExtSubtypeMode.regular ≠ .fnptr := by simp
  rcases h with rfl | hs | hs
  case inl =>
    refine Or.inr (Or.inr (.shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact BC.ExtSubtype.refl_ext _
  case inr.inl =>
    refine Or.inr (Or.inl (.shrLoanSubsumed rfl rfl hfn hβ hle
      ⟨nf_part hX hnf.1, nf_part hX hnf.2⟩ ?_))
    rw [restrict_of_le (le_of_restrict hX)]
    exact hs
  case inr.inr =>
    refine Or.inr (Or.inr (.shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component stop under ExtSubtype-SharedLoan-Subsumed (`α ≤ β ∈ Α`). -/
theorem IteStop.wrap_subsumed (hX : X ⊆ (Γ.restrict α).exists) (hβ : β ∈ Α)
    (hle : BC.LftLe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    {b ρ : BC.Value} (h : IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α b ρ) :
    IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α b (.shrLoan α ρ) := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
  have hfn : BC.ExtSubtypeMode.regular ≠ .fnptr := by simp
  rcases h with ⟨X', hX', i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
  case inl =>
    have hX'' : X' ⊆ (Γ.restrict α).exists := (hX' : X' ⊆ X).trans hX
    obtain ⟨i', hx', hb'⟩ := rewrap_first (β := β) (nf_not_mem hX'' hnf.1) hX'' hx
      (Finset.subset_insert _ _) hle (Or.inl (Or.inr ⟨β, hβ, hnf.2, .refl rfl⟩)) hb id
    exact Or.inl ⟨X', hX', i', hx', hb'⟩
  case inr =>
    refine Or.inr ⟨ρ', .shrLoanSubsumed rfl rfl hfn hβ hle ⟨nf _, nf _⟩ ?_, i, hx, hb⟩
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component segment under ExtSubtype-SharedLoan-Dead-Left. -/
theorem BoxSeg.wrap_deadLeft (hX : X ⊆ (Γ.restrict α).exists) (hdead : BC.LftDead Γ.ctx α)
    {ρ ρ' : BC.Value} (h : BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α ρ ρ') :
    BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α (.shrLoan α ρ) ρ' := by
  have hfn : BC.ExtSubtypeMode.regular ≠ .fnptr := by simp
  rcases h with rfl | hs | hs
  case inl =>
    refine Or.inr (Or.inr (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact BC.ExtSubtype.refl_ext _
  case inr.inl =>
    refine Or.inr (Or.inl (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
    rw [restrict_of_le (le_of_restrict hX)]
    exact hs
  case inr.inr =>
    refine Or.inr (Or.inr (.shrLoanDeadLeft rfl rfl hfn hdead ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component stop under ExtSubtype-SharedLoan-Dead-Left (no bindable lifetime is dead). -/
theorem IteStop.wrap_deadLeft (hX : X ⊆ (Γ.restrict α).exists) (hdead : BC.LftDead Γ.ctx α)
    (hlive : ∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ.ctx (some γ))
    {b ρ : BC.Value} (h : IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α b ρ) :
    IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α b (.shrLoan α ρ) := by
  have hfn : BC.ExtSubtypeMode.regular ≠ .fnptr := by simp
  rcases h with ⟨X', hX', i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
  case inl =>
    have hX'' : X' ⊆ (Γ.restrict α).exists := (hX' : X' ⊆ X).trans hX
    obtain ⟨i', hx', hb'⟩ := rewrap_first (β := α)
      (fun a ha hmem => by
        subst ha
        exact hlive a (restrict_exists_subset Γ _ (hX'' hmem)) hdead)
      hX'' hx (Finset.subset_insert _ _) (.refl rfl) (Or.inl (Or.inl hdead)) hb id
    exact Or.inl ⟨X', hX', i', hx', hb'⟩
  case inr =>
    refine Or.inr ⟨ρ', .shrLoanDeadLeft rfl rfl hfn hdead ?_, i, hx, hb⟩
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component segment under ExtSubtype-SharedLoan-Right. -/
theorem BoxSeg.wrap_right (hX : X ⊆ (Γ.restrict α).exists) (hnf : Γ.NotForbidden α)
    {ρ ρ' : BC.Value} (h : BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ (insert α Α) ρ ρ') :
    BoxSeg D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α ρ (.shrLoan α ρ') := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
  rcases h with rfl | hs | hs
  case inl =>
    refine Or.inr (Or.inr (.shrLoanRight rfl rfl (nf _) ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact BC.ExtSubtype.refl_ext _
  case inr.inl =>
    refine Or.inr (Or.inl (.shrLoanRight rfl rfl (nf_part hX hnf) ?_))
    rw [restrict_of_le (le_of_restrict hX)]
    exact hs
  case inr.inr =>
    refine Or.inr (Or.inr (.shrLoanRight rfl rfl (nf _) ?_))
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

/-- A component stop under ExtSubtype-SharedLoan-Right. -/
theorem IteStop.wrap_right (hX : X ⊆ (Γ.restrict α).exists) (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ)
    {b ρ : BC.Value} (h : IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ (insert α Α) b ρ) :
    IteStop D Δ Γ.ctx ⟨Γ.ctx, X, ∅⟩ Α (.shrLoan α b) ρ := by
  have nf := BC.ExtLftCtx.notForbidden_ext Γ.ctx
  rcases h with ⟨X', hX', i, hx, hb⟩ | ⟨ρ', hs, i, hx, hb⟩
  case inl =>
    have hX'' : X' ⊆ (Γ.restrict α).exists := (hX' : X' ⊆ X).trans hX
    have hXΓ : X' ⊆ Γ.exists := hX''.trans (restrict_exists_subset Γ α)
    refine Or.inl ⟨X', hX', ?_⟩
    rcases hb with rfl | hB
    case inr => exact ⟨true, (xf_true_of hx).change_alpha_inside, Or.inr (.shrLoanInner rfl hB)⟩
    case inl =>
      rcases shr_side (τ := b) hnfΑ with hgood | hB
      case inr => exact ⟨true, hx.inside_true.change_alpha_inside, Or.inr hB⟩
      case inl =>
        refine ⟨false, hx.change_alpha fun γ hγ => ?_, Or.inl rfl⟩
        rcases Finset.mem_insert.mp hγ with rfl | hγ'
        case inl =>
          rcases hgood with hd | ⟨δ, hδ, hnfδ, hαδ⟩
          case inl => exact Or.inr (Or.inl hd)
          case inr => exact Or.inr (Or.inr (Or.inr ⟨δ, hδ, notForbidden_sub hnfδ hXΓ, hαδ⟩))
        case inr => exact Or.inr (Or.inr (Or.inl hγ'))
  case inr =>
    obtain ⟨i', hx', hb'⟩ := rewrap_ext (b := .shrLoan α b) hx shr_side_ext hb
      (fun hB => .shrLoanInner rfl hB)
    refine Or.inr ⟨.shrLoan α ρ', .shrLoanRight rfl rfl (nf _) ?_, i', hx', hb'⟩
    rw [BC.ExtLftCtx.restrict_ext]
    exact hs

end Wrap

/-- **One step from a wrapped tuple** in a regular-mode chain context: the step is simulated on
    every component by at most one step, the components binding pairwise disjoint parts of the
    step's bindable lifetimes, or is a stop. The bindable lifetimes are not dead, and the enclosing
    shared-loan lifetimes are not forbidden. -/
theorem TupSpine.step {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hm : m = .regular) (hΓ : Γ.ctx = Γ₀) (hlive : ∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ₀ (some γ))
    (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ)
    {ρs : List BC.Value} (hR : TupSpine a ρs) : TupStepResult D Δ Γ₀ Γ.exists Α b ρs := by
  subst hΓ
  revert hR
  revert ρs
  revert hnfΑ
  revert hlive
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular →
      (∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ.ctx (some γ)) → (∀ γ ∈ Α, Γ.NotForbidden γ) →
      ∀ ρs : List BC.Value, TupSpine a ρs → TupStepResult D Δ Γ.ctx Γ.exists Α b ρs)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | ifThenElse | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype | box =>
    intros
    subst_vars
    exact absurd ‹TupSpine _ _›.head_ok (by simp [TupSpineHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹TupSpine _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ ρs hR
    subst he₀ he₁
    exact ⟨fun _ => ∅, XsOk.empty _, Or.inl ⟨ρs, hR, rfl, fun _ _ _ => Or.inl rfl⟩⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm hlive hnfΑ ρs hR
    subst hm
    have hnfS := nfA_seal hnfΑ
    have hE : Γ.seal.exists ⊆ Γ.exists := by simp
    obtain ⟨Xs₀, hXs₀, h₀⟩ := ih₀ rfl live_seal hnfS ρs hR
    have hE₀ : ∀ i, Xs₀ i ⊆ ∅ := fun i => hXs₀.1 i
    rcases h₀ with ⟨ρs₁, hR₁, hlen₁, hs₁⟩ | hst
    case inl =>
      obtain ⟨Xs₁, hXs₁, h₁⟩ := ih₁ rfl live_seal hnfS ρs₁ hR₁
      have hE₁ : ∀ i, Xs₁ i ⊆ ∅ := fun i => hXs₁.1 i
      refine ⟨Xs₁, hXs₁.mono hE, ?_⟩
      rcases h₁ with ⟨ρs₂, hR₂, hlen₂, hs₂⟩ | hst
      case inl =>
        refine Or.inl ⟨ρs₂, hR₂, hlen₂.trans hlen₁, fun i hi hi' => ?_⟩
        have hi₁ : i < ρs₁.length := by omega
        exact (((hs₁ i hi hi₁).ofEmpty (hE₀ i)).trans ((hs₂ i hi₁ hi').ofEmpty (hE₁ i))).toSeg
      case inr =>
        refine Or.inr fun i hi => ?_
        have hi₁ : i < ρs₁.length := by omega
        exact IteStop.after_base (hE₁ i) ((hs₁ i hi hi₁).ofEmpty (hE₀ i)) (hst i hi₁)
    case inr =>
      exact ⟨Xs₀, hXs₀.mono hE, Or.inr fun i hi => (hst i hi).mapB (fun hB =>
        s₁.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB)⟩
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ hsteps _ hm _ _ ρs hR
    subst he₀ he₁ hm
    rw [hR.tuple_inv]
    refine ⟨_, hsplit.xsOk, Or.inl ⟨τs', .head rfl, hlen.symm, fun i hi hi' => ?_⟩⟩
    have hi'' : i < Γs.length := by omega
    have hs := BC.ExtSubtype.equiv_all.1 (hsteps i hi) _ (extCtx_equiv_plain _)
    rw [hsplit.ctx_eq i hi''] at hs
    simp only [hi'', dif_pos]
    exact Or.inr (Or.inl hs)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf _ _ _ _ _ _ ρs hR
    subst he₀
    obtain ⟨Xs, hXs, hx⟩ := hR.xf rfl hxf
    exact ⟨Xs, hXs, Or.inr fun i hi => Or.inl ⟨Xs i, subset_rfl, false, hx i hi, Or.inl rfl⟩⟩
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ hxf ih _ hm _ hnfΑ ρs hR
    subst he₀ he₁ hm
    by_cases hd : BC.LftDead Γ.ctx α
    case pos =>
      have hk : Γ.seal.kill α = Γ.seal := by
        simp [BC.ExtLftCtx.kill, BC.ExtLftCtx.seal, BC.LftCtx.kill_eq_of_dead hd]
      have ih' := ih rfl (by rw [hk]; exact live_seal) (by rw [hk]; exact nfA_seal hnfΑ) ρs hR
      rw [hk] at ih'
      exact ih'.mapId (by simp) (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
        (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
    case neg =>
      obtain ⟨Xs, hXs, hx⟩ := hR.xf rfl hxf
      exact ⟨Xs, hXs, Or.inr fun i hi =>
        Or.inl ⟨Xs i, subset_rfl, true, hx i hi, Or.inr (.mutLoanLive rfl hd)⟩⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm _ hnfΑ ρs hR
    subst he₀ he₁ hm
    exact (ih rfl live_seal (nfA_seal hnfΑ) ρs hR.mutLoan_inv).mapId (by simp)
      (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm _ hnfΑ ρs hR
    subst he₀ he₁ hm
    exact (ih rfl live_seal (nfA_seal hnfΑ) ρs hR).mapId (by simp)
      (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      _ hnfΑ ρs hR
    subst he₀ he₁ hm
    exact (ihf rfl live_seal (nfA_seal hnfΑ) ρs hR.resLoan_inv).mapId (by simp)
      (fun ρs' hR' => .resLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .resLoanInner rfl hB))
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm _ hnfΑ ρs hR
    subst he₀ he₁ hm
    exact (ihf rfl live_seal (nfA_seal hnfΑ) ρs hR.resLoan_inv).mapId (by simp)
      (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ ρs hR
    subst he₀ he₁
    exact ⟨fun _ => ∅, XsOk.empty _,
      Or.inl ⟨ρs, .resLoan rfl hR.mutLoan_inv, rfl, fun _ _ _ => Or.inl rfl⟩⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hlive hnfΑ ρs hR
    subst he₀ he₁ hm
    exact ih rfl hlive hnfΑ ρs hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hm hlive hnfΑ ρs hR
    subst he₀ he₁ hm
    obtain ⟨ρs_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert β Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf.2)
    exact (ih rfl hlR hnfR ρs_in hR').map _ _ (restrict_exists_subset Γ α)
      (fun ρs' hR'' => .shrLoan rfl rfl hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_shrLoan hX hle hnf hs)
      (fun _ hX _ hst => IteStop.wrap_shrLoan hX hle hnf hnfΑ hst)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hfn hβ hle hnf _ ih hm hlive hnfΑ ρs hR
    subst he₀ he₁ hm
    obtain ⟨ρs_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    exact (ih rfl hlR (nfA_restrict α hnfΑ) ρs_in hR').map _ id (restrict_exists_subset Γ α)
      (fun ρs' hR'' => by rw [List.map_id]; exact hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_subsumed hX hβ hle hnf hs)
      (fun _ hX _ hst => IteStop.wrap_subsumed hX hβ hle hnf hst)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hfn hdead _ ih hm hlive hnfΑ ρs hR
    subst he₀ he₁ hm
    obtain ⟨ρs_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    exact (ih rfl hlR (nfA_restrict α hnfΑ) ρs_in hR').map _ id (restrict_exists_subset Γ α)
      (fun ρs' hR'' => by rw [List.map_id]; exact hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_deadLeft hX hdead hs)
      (fun _ hX _ hst => IteStop.wrap_deadLeft hX hdead hlive hst)
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm hlive hnfΑ ρs hR
    subst he₀ he₁ hm
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert α Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf)
    have h' := (ih rfl hlR hnfR ρs hR).map id _ (restrict_exists_subset Γ α)
      (fun ρs' hR'' => .shrLoan rfl rfl hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_right hX hnf hs)
      (fun _ hX _ hst => IteStop.wrap_right hX hnfΑ hst)
    rwa [List.map_id] at h'

/-! ### Along a chain -/

section ChainLevel

variable {Δ : TyVarCtx}

private theorem tup_count_finset_val (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- The outcome of a chain from a wrapped tuple: every component follows the chain, or every
    component stops (forgotten at `μ^? = ∅`, at `inside = false` or while the chain's end holds a
    blocking loan), the components' budgets (and stop parts) summing to at most the chain's
    budget. Proof-only. -/
def TupChainResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Α : BC.LftSet)
    (Y : LftMultiset) (b : BC.Value) (ρs : List BC.Value) : Prop :=
  ∃ Ys : Nat → Multiset Lifetime,
    (∃ ρs', TupSpine b ρs' ∧ ρs'.length = ρs.length ∧
        (∀ γ, ∑ i ∈ Finset.range ρs.length, (Ys i).count γ ≤ Y.count γ) ∧
        ∀ i (hi : i < ρs.length) (hi' : i < ρs'.length),
          Chain D Δ (.ext Γ₀) (Ys i) Α .regular ρs[i] ρs'[i]) ∨
      ∃ Xs : Nat → Finset Lifetime,
        (∀ γ, ∑ i ∈ Finset.range ρs.length, ((Ys i).count γ + if γ ∈ Xs i then 1 else 0) ≤
          Y.count γ) ∧
        ∀ i (hi : i < ρs.length), ∃ ρ', Chain D Δ (.ext Γ₀) (Ys i) Α .regular ρs[i] ρ' ∧
          ∃ X ⊆ Xs i, ∃ j : Bool, BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ none Α j ρ' ∧
            (j = false ∨ FalseBlock Γ₀ Α b)

private theorem TupSpine.chain_aux {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {a : BC.Value}
    {ρs : List BC.Value} (hR : TupSpine a ρs) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      τs 0 = a →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftDead Γ₀ (some γ)) →
      (∀ i, ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Xs i) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      TupChainResult D Δ Γ₀ Α Y (τs (Fin.last n)) ρs := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y h0 _ _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e, h0]
    exact ⟨fun _ => 0, Or.inl ⟨ρs, hR, rfl, fun γ => by simp, fun i _ _ => Chain.refl _⟩⟩
  | succ n ih =>
    intro τs Xs Y h0 hY hlive hnfΑ hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre h0 (fun _ => le_rfl)
      (fun i => hlive i.castSucc) (fun i => hnfΑ i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [extCtx_withExists] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    have hnfL : ∀ γ ∈ Α, (⟨Γ₀, Xs (Fin.last n), ∅⟩ : BC.ExtLftCtx).NotForbidden γ := by
      intro γ hγ a ha hmem
      simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
      exact hnfΑ (Fin.last n) γ hγ a ha hmem
    obtain ⟨Ys, hpre⟩ := hpre
    rcases hpre with ⟨ρs₁, hR₁, hlen₁, hb, hc⟩ | ⟨Xs', hb, hst⟩
    case inr =>
      refine ⟨Ys, Or.inr ⟨Xs', fun γ => (hb γ).trans ?_, fun i hi => ?_⟩⟩
      · have h₂ := hYpre γ
        change Ypre.count γ ≤ Y.count γ
        omega
      · obtain ⟨ρ', hc', X, hX, j, hx, hB⟩ := hst i hi
        exact ⟨ρ', hc', X, hX, j, hx,
          hB.imp_right fun hB => hlast.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB⟩
    case inl =>
      obtain ⟨Zs, hZs, hstep⟩ :=
        TupSpine.step hlast rfl rfl (hlive (Fin.last n)) hnfL hR₁
      have hsum : ∀ γ, ∑ i ∈ Finset.range ρs.length,
          ((Ys i).count γ + if γ ∈ Zs i then 1 else 0) ≤ Y.count γ := by
        intro γ
        rw [Finset.sum_add_distrib]
        have h₁ := hb γ
        have h₂ : ∑ i ∈ Finset.range ρs.length, (if γ ∈ Zs i then 1 else 0) ≤
            if γ ∈ Xs (Fin.last n) then 1 else 0 := hZs.sum_le γ ρs.length
        have h₃ := hYpre γ
        change _ ≤ Ypre.count γ at h₁
        omega
      rcases hstep with ⟨ρs₂, hR₂, hlen₂, hs⟩ | hst
      case inl =>
        refine ⟨fun i => Ys i + (Zs i).val, Or.inl ⟨ρs₂, hR₂, hlen₂.trans hlen₁, fun γ => ?_,
          fun i hi hi' => ?_⟩⟩
        · simp only [Multiset.count_add, tup_count_finset_val]
          exact hsum γ
        · have hi₁ : i < ρs₁.length := by omega
          have hle : ∀ γ, (LftMultiset.ofMultiset (Ys i)).count γ ≤
              (LftMultiset.ofMultiset (Ys i + (Zs i).val)).count γ := by
            intro γ
            change (Ys i).count γ ≤ (Ys i + (Zs i).val).count γ
            rw [Multiset.count_add]
            exact Nat.le_add_right _ _
          rcases hs i hi₁ hi' with he | hs | hs
          case inl =>
            rw [← he]
            exact (hc i hi hi₁).mono_budget hle
          case inr.inl =>
            refine (hc i hi hi₁).snoc_bind (X := Zs i) ?_ (fun γ => ?_)
            · rw [extCtx_withExists]
              exact hs
            · change (Ys i).count γ + _ ≤ (Ys i + (Zs i).val).count γ
              rw [Multiset.count_add, tup_count_finset_val]
          case inr.inr =>
            exact ((hc i hi hi₁).snoc hs).mono_budget hle
      case inr =>
        refine ⟨Ys, Or.inr ⟨Zs, hsum, fun i hi => ?_⟩⟩
        have hi₁ : i < ρs₁.length := by omega
        rcases hst i hi₁ with ⟨X, hX, j, hx, hB⟩ | ⟨ρ₂, hs, j, hx, hB⟩
        case inl => exact ⟨ρs₁[i], hc i hi hi₁, X, hX, j, hx, hB⟩
        case inr =>
          exact ⟨ρ₂, (hc i hi hi₁).snoc hs, ∅, Finset.empty_subset _, j, hx, hB⟩

/-- **A chain from a wrapped tuple**, whose bindable lifetimes are not dead and avoid the
    enclosing shared-loan lifetimes. -/
theorem TupSpine.chain {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {Y : LftMultiset}
    {a b : BC.Value} {ρs : List BC.Value} (h : Chain D Δ (.ext Γ₀) Y Α .regular a b)
    (hlive : ∀ γ, 0 < Y.count γ → ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < Y.count a) (hR : TupSpine a ρs) :
    TupChainResult D Δ Γ₀ Α Y b ρs := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  rw [← hn]
  exact TupSpine.chain_aux hR n τs Xs Y h0 hX
    (fun i γ hγ => hlive γ (LftMultiset.Covers.bounds hX i γ hγ))
    (fun i γ hγ a ha hmem => hΑY γ hγ a ha (LftMultiset.Covers.bounds hX i a hmem)) hsteps

private theorem tup_le_sum : ∀ {l : List (Multiset Lifetime)} {x : Multiset Lifetime},
    x ∈ l → x ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    case inl => exact Multiset.le_add_right _ _
    case inr => exact le_trans (tup_le_sum h) (Multiset.le_add_left _ _)

/-- The components' budgets, listed. -/
private theorem tup_budget {n : Nat} {Ys : Nat → Multiset Lifetime} {Xs : Nat → Finset Lifetime}
    {Y Y₁ : Multiset Lifetime} {X : Finset Lifetime}
    (hb : ∀ γ, ∑ i ∈ Finset.range n, ((Ys i).count γ + if γ ∈ Xs i then 1 else 0) ≤
      Y₁.count γ + if γ ∈ X then 1 else 0) (hle : Y₁ + X.val ≤ Y) :
    lftBudgetSum (List.ofFn (fun i : Fin n => Ys i + (Xs i).val)) ≤ Y := by
  unfold lftBudgetSum
  rw [List.sum_ofFn, Multiset.le_iff_count]
  intro γ
  rw [Multiset.count_sum', Fin.sum_univ_eq_sum_range (fun i => Multiset.count γ (Ys i + (Xs i).val)) n]
  simp only [Multiset.count_add, tup_count_finset_val]
  have h₁ := hb γ
  have h₂ := Multiset.le_iff_count.mp hle γ
  rw [Multiset.count_add, tup_count_finset_val] at h₂
  omega

/-- **The `chain_forget` decomposition at a tuple head (budget split)**: a `chain_forget` of
    `tuple(σ⃗)` in `ext(Γ₀)` gives one of each component in `ext(Γ₀)`, at the same `inside`, at
    the same `μ^?` (or at `μ^? = ∅` for every component when the chain stops), with budgets
    `Y⃗` summing to at most `Y`: each component's budget is exactly what its own chain and
    forgettability bind. The budget binds no dead lifetime and no enclosing shared-loan
    lifetime. -/
theorem chainForget.tuple_inv {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {τs : List BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.tuple τs))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) :
    ∃ Ys : List (Multiset Lifetime), Ys.length = τs.length ∧ lftBudgetSum Ys ≤ Y ∧
      ((∀ i (hi : i < τs.length) (hi' : i < Ys.length),
          chainForget D Δ (.ext Γ₀) μ Α Ys[i] inside τs[i]) ∨
        ∀ i (hi : i < τs.length) (hi' : i < Ys.length),
          chainForget D Δ (.ext Γ₀) none Α Ys[i] inside τs[i]) := by
  obtain ⟨Y₁, X, τ', hle, _, hc, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  have hlive₁ : ∀ γ, 0 < (LftMultiset.ofMultiset Y₁).count γ → ¬ BC.LftDead Γ₀ (some γ) :=
    fun γ hγ => hlive γ (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hγ))
  have hΑY₁ : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < (LftMultiset.ofMultiset Y₁).count a :=
    fun γ hγ a ha hpos => hΑY γ hγ a ha (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hpos))
  rw [extCtx_withExists] at hxf
  obtain ⟨Ys, hres⟩ := TupSpine.chain hc hlive₁ hΑY₁ (.head rfl)
  rcases hres with ⟨ρs', hR, hlen, hb, hcs⟩ | ⟨Xs, hb, hst⟩
  case inl =>
    obtain ⟨Zs, hZs, hx⟩ := hR.xf rfl hxf
    refine ⟨List.ofFn (fun i : Fin τs.length => Ys i + (Zs i).val), by simp,
      tup_budget (fun γ => ?_) hle, Or.inl fun i hi hi' => ?_⟩
    · rw [Finset.sum_add_distrib]
      have h₁ := hb γ
      have h₂ : ∑ i ∈ Finset.range τs.length, (if γ ∈ Zs i then 1 else 0) ≤
          if γ ∈ X then 1 else 0 := hZs.sum_le γ τs.length
      change _ ≤ Y₁.count γ at h₁
      omega
    · have hi'' : i < ρs'.length := by omega
      simp only [List.getElem_ofFn]
      refine ⟨Ys i, Zs i, ρs'[i], le_rfl, by simp [BC.ExtLftCtx.ext], hcs i hi hi'', ?_⟩
      rw [extCtx_withExists]
      exact hx i hi''
  case inr =>
    refine ⟨List.ofFn (fun i : Fin τs.length => Ys i + (Xs i).val), by simp,
      tup_budget (fun γ => (hb γ).trans (Nat.le_add_right _ _)) hle, Or.inr fun i hi hi' => ?_⟩
    obtain ⟨ρ', hc', X', hX', j, hx, hB⟩ := hst i hi
    have hx' : BC.ExtForgettable D Δ.toBC ⟨Γ₀, X', ∅⟩ none Α inside ρ' := by
      cases inside with
      | true => exact xf_true_of hx
      | false =>
        rcases hB with rfl | hB
        case inl => exact hx
        case inr => exact absurd hB (hxf.not_falseBlock rfl)
    simp only [List.getElem_ofFn]
    refine ⟨Ys i, X', ρ', Multiset.add_le_add_left (Finset.val_le_iff.mpr hX'),
      by simp [BC.ExtLftCtx.ext], hc', ?_⟩
    rw [extCtx_withExists]
    exact hx'

/-- `chainForget.tuple_inv` without residual: the stop branch moved from `μ^? = ∅` to `μ^?` by
    `chainForget.none_mu` (no lifetime of the budget below `μ^?`). -/
theorem chainForget.tuple_inv_mu (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τs : List BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.tuple τs))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ) :
    ∃ Ys : List (Multiset Lifetime), Ys.length = τs.length ∧ lftBudgetSum Ys ≤ Y ∧
      ∀ i (hi : i < τs.length) (hi' : i < Ys.length),
        chainForget D Δ (.ext Γ₀) μ Α Ys[i] inside τs[i] := by
  obtain ⟨Ys, hlen, hsum, hres⟩ := h.tuple_inv hlive hΑY
  refine ⟨Ys, hlen, hsum, ?_⟩
  rcases hres with hres | hres
  case inl => exact hres
  case inr =>
    intro i hi hi'
    have hYi : Ys[i] ≤ Y := by
      refine le_trans ?_ hsum
      unfold lftBudgetSum
      exact tup_le_sum (List.getElem_mem hi')
    exact (hres i hi hi').none_mu hD (hw _ (List.getElem_mem hi))
      (fun x hx => hnb x (Multiset.mem_of_le hYi hx))

end ChainLevel

end BorrowCheck.LLBCA

end

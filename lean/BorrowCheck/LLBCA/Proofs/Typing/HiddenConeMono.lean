/-
  BorrowCheck.LLBCA.Proofs.Typing.HiddenConeMono — one-way transport of the LLBCα typing,
  forgettability and value well-formedness along a context weakening which gives the lifetimes
  of a set `E` no new upper bound (the cone condition of `BC.ExtSubtype.mono_gen` on `E`).

  The typing derivations bind only lifetimes of their budgets, which are hidden lifetimes of
  the typed value. Taking for `E` the hidden lifetimes of the context, the weakening by hidden
  constraints `λ ≤ η` (`λ` not hidden, `η` hidden: `LftCtx.HiddenExt`) satisfies the cone
  condition, since a hidden lifetime is only below hidden lifetimes. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Typing.PositionalWrite
public import BorrowCheck.BC.Proofs.ExtMonoMu
public import BorrowCheck.BC.Proofs.FnPtrOpen

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The cone condition on a set of lifetimes -/

/-- `Γ'` gives the lifetimes of `E` no upper bound which `Γ` does not give. Proof-only. -/
def ConeOn (E : Finset Lifetime) (Γ Γ' : BC.LftCtx) : Prop :=
  ∀ γ ∈ E, ∀ δ, BC.LftLe Γ' (some γ) δ → BC.LftLe Γ (some γ) δ

theorem ConeOn.kill {E : Finset Lifetime} {Γ Γ' : BC.LftCtx} (hc : ConeOn E Γ Γ')
    (α : Option Lifetime) : ConeOn E (Γ.kill α) (Γ'.kill α) := by
  intro γ hγ δ hδ
  by_cases hl : γ ∈ (Γ.kill α).live
  · have hc' := BC.ExtLftCtx.Cone.kill (Γ := ⟨Γ, E, ∅⟩) (Γ' := ⟨Γ', E, ∅⟩) hc α
    exact hc' γ (Finset.mem_inter.mpr ⟨hγ, hl⟩) δ hδ
  · exact .deadLe (.mem hl)

theorem ConeOn.extend {E : Finset Lifetime} {Γ Γ' : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ')
    (hc : ConeOn E Γ Γ') {μ : Option Lifetime} {ηs : List Lifetime} (hηs : ∀ η ∈ ηs, η ∈ E) :
    ConeOn E (Γ.extend [] (BC.LftOptConstraint.leEach μ ηs))
      (Γ'.extend [] (BC.LftOptConstraint.leEach μ ηs)) := by
  intro γ hγ δ hδ
  by_cases hl : γ ∈ (Γ.extend [] (BC.LftOptConstraint.leEach μ ηs)).live
  · exact BC.LftLe.cone_extend hle hηs hc hγ hl hδ
  · exact .deadLe (.mem hl)

/-! ### Extended contexts binding nothing -/

/-- `Γ'` weakens `Γ` (two extended contexts binding nothing, with the same consumed
    lifetimes) under the cone condition on `E`. Proof-only. -/
def ExtConeLe (E : Finset Lifetime) (Γ Γ' : BC.ExtLftCtx) : Prop :=
  Γ.exists = ∅ ∧ Γ'.exists = ∅ ∧ Γ'.consumed = Γ.consumed ∧ BC.Ctx.Le Γ.ctx Γ'.ctx ∧
    ConeOn E Γ.ctx Γ'.ctx

/-- A set disjoint from `C` (as `toFinset`) avoids `C`. -/
theorem Multiset.not_mem_of_inter_empty {Y : Multiset Lifetime} {C : Finset Lifetime}
    (h : Y.toFinset ∩ C = ∅) : ∀ x ∈ Y, x ∉ C := by
  intro x hx hC
  have hm : x ∈ Y.toFinset ∩ C := Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hx, hC⟩
  rw [h] at hm
  exact Finset.notMem_empty x hm

namespace ExtConeLe

variable {E : Finset Lifetime} {Γ Γ' : BC.ExtLftCtx}

theorem forbidden_eq (h : ExtConeLe E Γ Γ') : Γ'.forbidden = Γ.forbidden := by
  simp only [BC.ExtLftCtx.forbidden, h.1, h.2.1, h.2.2.1]

theorem notForbidden (h : ExtConeLe E Γ Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden α := by
  intro a ha hm
  rw [h.forbidden_eq] at hm
  exact hα a ha hm

theorem noForbidden (h : ExtConeLe E Γ Γ') {τ : BC.Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold BC.ExtLftCtx.NoForbidden at hτ ⊢
  rw [h.forbidden_eq]
  exact hτ

theorem monoLeX (h : ExtConeLe E Γ Γ') : Γ.MonoLeX Γ' := by
  refine ⟨h.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [h.1]
    exact Finset.empty_subset _
  · rw [h.2.2.1]
  · rw [h.forbidden_eq]
  · intro x hx
    rw [h.1] at hx
    exact absurd hx (Finset.notMem_empty x)

theorem withConsumed (h : ExtConeLe E Γ Γ') (s : Finset Lifetime) :
    ExtConeLe E (Γ.withConsumed (Γ.consumed ∪ s)) (Γ'.withConsumed (Γ'.consumed ∪ s)) := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  show Γ'.consumed ∪ s = Γ.consumed ∪ s
  rw [h.2.2.1]

/-- The field contexts of Forgettable-Adt (consumed `cs(Γ)` for a constructor application,
    `∅` for a folded value). -/
theorem withConsumedAdt (h : ExtConeLe E Γ Γ') (cons : Bool) :
    ExtConeLe E (Γ.withConsumed (if cons then Γ.consumed else ∅))
      (Γ'.withConsumed (if cons then Γ'.consumed else ∅)) := by
  cases cons with
  | true => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | false => exact ⟨h.1, h.2.1, rfl, h.2.2.2.1, h.2.2.2.2⟩

theorem kill (h : ExtConeLe E Γ Γ') (α : Option Lifetime) :
    ExtConeLe E (Γ.kill α) (Γ'.kill α) := by
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1.kill α, h.2.2.2.2.kill α⟩
  · show Γ.exists ∩ _ = ∅
    rw [h.1, Finset.empty_inter]
  · show Γ'.exists ∩ _ = ∅
    rw [h.2.1, Finset.empty_inter]

/-- The cone relation between the contexts with nothing bound or consumed. -/
theorem ext_ctx (h : ExtConeLe E Γ Γ') :
    ExtConeLe E (BC.ExtLftCtx.ext Γ.ctx) (BC.ExtLftCtx.ext Γ'.ctx) :=
  ⟨rfl, rfl, rfl, h.2.2.2.1, h.2.2.2.2⟩

theorem extendC (h : ExtConeLe E Γ Γ') {μ : Option Lifetime} {ηs : List Lifetime}
    (hηs : ∀ η ∈ ηs, η ∈ E) :
    ExtConeLe E (Γ.extendC (BC.LftOptConstraint.leEach μ ηs))
      (Γ'.extendC (BC.LftOptConstraint.leEach μ ηs)) := by
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1.extend (fun _ hβ => absurd hβ List.not_mem_nil) _,
    ConeOn.extend h.2.2.2.1 h.2.2.2.2 hηs⟩
  · show Γ.exists ∩ _ = ∅
    rw [h.1, Finset.empty_inter]
  · show Γ'.exists ∩ _ = ∅
    rw [h.2.1, Finset.empty_inter]

/-- The contexts of a step binding `X ⊆ E` (disjoint from the consumed lifetimes) satisfy the
    hypotheses of `BC.ExtSubtype.mono_gen`. -/
theorem step (h : ExtConeLe E Γ Γ') {X : Finset Lifetime} (hX : X ⊆ E)
    (hXc : ∀ x ∈ X, x ∉ Γ.consumed) :
    (Γ.withExists (Γ.exists ∪ X)).MonoLeX (Γ'.withExists (Γ'.exists ∪ X)) ∧
      (Γ.withExists (Γ.exists ∪ X)).Cone (Γ'.withExists (Γ'.exists ∪ X)) := by
  refine ⟨⟨h.2.2.2.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show Γ.exists ∪ X ⊆ Γ'.exists ∪ X
    rw [h.1, h.2.1]
  · show Γ'.consumed ⊆ Γ.consumed
    rw [h.2.2.1]
  · show (Γ'.exists ∪ X) ∪ Γ'.consumed ⊆ (Γ.exists ∪ X) ∪ Γ.consumed
    rw [h.1, h.2.1, h.2.2.1]
  · intro x hx
    show x ∉ Γ'.consumed
    have hx' : x ∈ X := by
      have hx₀ : x ∈ Γ.exists ∪ X := hx
      rw [h.1, Finset.empty_union] at hx₀
      exact hx₀
    rw [h.2.2.1]
    exact hXc x hx'
  · intro γ hγ δ hδ
    have hγ' : γ ∈ X := by
      have hγ₀ : γ ∈ Γ.exists ∪ X := hγ
      rw [h.1, Finset.empty_union] at hγ₀
      exact hγ₀
    exact h.2.2.2.2 γ (hX hγ') δ hδ

end ExtConeLe

/-! ### Re-targeting the enclosing set -/

theorem LftSet.Retarget.refl' {Γ : BC.LftCtx} (Α : BC.LftSet) : BC.LftSet.Retarget Γ Α Α :=
  fun _ hβ => Or.inl hβ

theorem LftSet.Retarget.insert' {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    (h : BC.LftSet.Retarget Γ Α Α') (β : Option Lifetime) :
    BC.LftSet.Retarget Γ (insert β Α) (insert β Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inl (Finset.mem_insert_self _ _)
  · rcases h γ hγ with hin | hd
    · exact Or.inl (Finset.mem_insert_of_mem hin)
    · exact Or.inr hd

theorem LftSet.Retarget.mono' {Γ Γ₂ : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ₂) {Α Α' : BC.LftSet}
    (h : BC.LftSet.Retarget Γ Α Α') : BC.LftSet.Retarget Γ₂ Α Α' := by
  intro β hβ
  rcases h β hβ with hin | hd
  · exact Or.inl hin
  · exact Or.inr (hle.lftDead hd)

/-- The filter below `μ` re-targets along a weakening. -/
theorem LftSet.Retarget.filterLe' {Γ Γ' : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ')
    {Α Α' : BC.LftSet} (h : BC.LftSet.Retarget Γ' Α Α') (μ : Option Lifetime) :
    BC.LftSet.Retarget Γ' (BC.LftSet.filterLe Γ μ Α) (BC.LftSet.filterLe Γ' μ Α') := by
  intro β hβ
  obtain ⟨hv, hβμ, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases β with _ | b
  · exact absurd hv id
  · by_cases hb : b ∈ Γ'.live
    · rcases h γ hγ with hin | hd
      · exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hb, hle.lftLe hβμ, γ, hin, hle.lftLe hβγ⟩)
      · exact Or.inr (hd.leDead (hle.lftLe hβγ))
    · exact Or.inr (.mem hb)

/-! ### Extended subtyping steps, chains and leaf forgettability -/

/-- The change of the innermost forgotten borrow from `μ₀` into `μ^?` along a weakening into
    `Γ'`: kept, or changed into a longer `μ^?` (in `Γ'`) above no lifetime of `E`. Proof-only. -/
def MuChange (E : Finset Lifetime) (Γ' : BC.ExtLftCtx) (μ₀ μ : Option Lifetime) : Prop :=
  μ = μ₀ ∨ (BC.LftLe Γ'.ctx μ₀ μ ∧ ∀ x ∈ E, ¬ BC.LftLe Γ'.ctx (some x) μ)

variable {D : BC.DeclCtx}

namespace ExtConeLe

variable {E : Finset Lifetime} {Γ Γ' : BC.ExtLftCtx} {Δ : TyVarCtx}

theorem extSubtype_step (hD : D.WellFormed) (h : ExtConeLe E Γ Γ') {X : Finset Lifetime}
    (hX : X ⊆ E) (hXc : ∀ x ∈ X, x ∉ Γ.consumed) {Α Α' : BC.LftSet}
    (hA : BC.LftSet.Retarget Γ'.ctx Α Α') {a b : BC.Value} (hw : a.WellFormed D Δ.toBC)
    (hab : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α .regular a b) :
    BC.ExtSubtype D Δ.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' .regular a b :=
  BC.ExtSubtype.mono_gen.1 hab hD hw (hab.wf_fwd hD hw) _ Α' .regular (h.step hX hXc).1
    (Or.inr (h.step hX hXc).2) hA (.refl _) (fun _ hm => by cases hm)

theorem extForgettable_step (hD : D.WellFormed) (h : ExtConeLe E Γ Γ') {X : Finset Lifetime}
    (hX : X ⊆ E) (hXc : ∀ x ∈ X, x ∉ Γ.consumed) {Α Α' : BC.LftSet}
    (hA : BC.LftSet.Retarget Γ'.ctx Α Α') {μ : Option Lifetime} {inside : Bool}
    {a : BC.Value} (hw : a.WellFormed D Δ.toBC)
    (ha : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) μ Α inside a) :
    BC.ExtForgettable D Δ.toBC (Γ'.withExists (Γ'.exists ∪ X)) μ Α' inside a :=
  BC.ExtSubtype.mono_gen.2 ha hD hw _ Α' (h.step hX hXc).1 (h.step hX hXc).2 hA

theorem extSubtype_seal (hD : D.WellFormed) (h : ExtConeLe E Γ Γ') {Α Α' : BC.LftSet}
    (hA : BC.LftSet.Retarget Γ'.ctx Α Α') {a b : BC.Value} (hw : a.WellFormed D Δ.toBC)
    (hab : BC.ExtSubtype D Δ.toBC Γ.seal Α .regular a b) :
    BC.ExtSubtype D Δ.toBC Γ'.seal Α' .regular a b :=
  BC.ExtSubtype.mono_gen.1 hab hD hw (hab.wf_fwd hD hw) _ Α' .regular h.monoLeX.sealed
    (Or.inr BC.ExtLftCtx.Cone.sealed) hA (.refl _) (fun _ hm => by cases hm)

theorem chain (hD : D.WellFormed) (h : ExtConeLe E Γ Γ') {Y : Multiset Lifetime}
    (hY : ∀ x ∈ Y, x ∈ E) (hYc : ∀ x ∈ Y, x ∉ Γ.consumed) {Α Α' : BC.LftSet}
    (hA : BC.LftSet.Retarget Γ'.ctx Α Α') {a b : BC.Value} (hw : a.WellFormed D Δ.toBC)
    (hc : Chain D Δ Γ Y Α .regular a b) : Chain D Δ Γ' Y Α' .regular a b := by
  obtain ⟨n, τs, Xs, h0, hl, hcount, hs⟩ := hc
  have hwf : ∀ i : Fin (n + 1), (τs i).WellFormed D Δ.toBC := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h0]; exact hw
    | succ i ih => exact (hs i).wf_fwd hD ih
  refine ⟨n, τs, Xs, h0, hl, hcount, fun i => ?_⟩
  have hb : ∀ γ ∈ Xs i, 0 < Y.count γ :=
    LftMultiset.Covers.bounds (Y := LftMultiset.ofMultiset Y) hcount i
  exact h.extSubtype_step hD (fun x hx => hY x (Multiset.count_pos.mp (hb x hx)))
    (fun x hx => hYc x (Multiset.count_pos.mp (hb x hx))) hA (hwf _) (hs i)

theorem chainForget (hD : D.WellFormed) (h : ExtConeLe E Γ Γ') {μ : Option Lifetime}
    {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (hY : ∀ x ∈ Y, x ∈ E) (hA : BC.LftSet.Retarget Γ'.ctx Α Α')
    (hw : τ.WellFormed D Δ.toBC) (hc : LLBCA.chainForget D Δ Γ μ Α Y inside τ) :
    LLBCA.chainForget D Δ Γ' μ Α' Y inside τ := by
  obtain ⟨Y₁, X, τ', hle, hcons, hch, hf⟩ := hc
  have hsub : ∀ x ∈ Y₁ + X.val, x ∈ Y := fun x hx => Multiset.mem_of_le hle hx
  have hnc := Multiset.not_mem_of_inter_empty hcons
  refine ⟨Y₁, X, τ', hle, by rw [h.2.2.1]; exact hcons, ?_, ?_⟩
  · exact h.chain hD (fun x hx => hY x (hsub x (Multiset.mem_add.mpr (Or.inl hx))))
      (fun x hx => hnc x (Multiset.mem_add.mpr (Or.inl hx))) hA hw hch
  · exact h.extForgettable_step hD
      (fun x hx => hY x (hsub x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))))
      (fun x hx => hnc x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))) hA
      (hch.wf_fwd hD hw) hf

theorem chainForget_mu (hD : D.WellFormed) (h : ExtConeLe E Γ Γ') {μ₀ μ : Option Lifetime}
    (hμ : MuChange E Γ' μ₀ μ) {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ : BC.Value} (hY : ∀ x ∈ Y, x ∈ E) (hA : BC.LftSet.Retarget Γ'.ctx Α Α')
    (hw : τ.WellFormed D Δ.toBC) (hc : LLBCA.chainForget D Δ Γ μ₀ Α Y inside τ) :
    LLBCA.chainForget D Δ Γ' μ Α' Y inside τ := by
  obtain ⟨Y₁, X, τ', hle, hcons, hch, hf⟩ := hc
  have hsub : ∀ x ∈ Y₁ + X.val, x ∈ Y := fun x hx => Multiset.mem_of_le hle hx
  have hnc := Multiset.not_mem_of_inter_empty hcons
  have hXE : X ⊆ E := fun x hx =>
    hY x (hsub x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx))))
  have hXc : ∀ x ∈ X, x ∉ Γ.consumed := fun x hx =>
    hnc x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))
  refine ⟨Y₁, X, τ', hle, by rw [h.2.2.1]; exact hcons, ?_, ?_⟩
  · exact h.chain hD (fun x hx => hY x (hsub x (Multiset.mem_add.mpr (Or.inl hx))))
      (fun x hx => hnc x (Multiset.mem_add.mpr (Or.inl hx))) hA hw hch
  · refine hf.mono_mu hD (hch.wf_fwd hD hw) _ Α' μ (h.step hXE hXc).1 (h.step hXE hXc).2 hA ?_
    rcases hμ with rfl | ⟨hle, hnb⟩
    case inl => exact Or.inl rfl
    case inr =>
      refine Or.inr ⟨hle, fun x hx => hnb x (hXE ?_)⟩
      have hx' : x ∈ Γ'.exists ∪ X := hx
      rw [h.2.1, Finset.empty_union] at hx'
      exact hx'

end ExtConeLe

namespace MuChange

variable {E : Finset Lifetime}

/-- A lifetime not below `μ^?` is live. -/
private theorem live_of_not_le {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {x : Lifetime}
    (h : ¬ BC.LftLe Γ₀ (some x) μ) : x ∈ Γ₀.live := by
  by_contra hn
  exact h (.deadLe (.mem hn))

/-- **The field contexts of Forgettable-Adt along a change of `μ₀` into `μ^?`**: the context
    extended by `μ^? ≤ η⃗` weakens the one extended by `μ₀ ≤ η⃗`, with the cone on `E ⊇ η⃗`, and the
    change persists. -/
theorem extendC {Γ Γ' : BC.ExtLftCtx} {μ₀ μ : Option Lifetime} (h : ExtConeLe E Γ Γ')
    (hμ : MuChange E Γ' μ₀ μ) {ηs : List Lifetime} (hηs : ∀ η ∈ ηs, η ∈ E) :
    ExtConeLe E (Γ.extendC (BC.LftOptConstraint.leEach μ₀ ηs))
        (Γ'.extendC (BC.LftOptConstraint.leEach μ ηs)) ∧
      MuChange E (Γ'.extendC (BC.LftOptConstraint.leEach μ ηs)) μ₀ μ := by
  rcases hμ with rfl | ⟨hle, hnb⟩
  case inl => exact ⟨h.extendC hηs, Or.inl rfl⟩
  case inr =>
    have hctx : ∀ (Γ₁ : BC.ExtLftCtx) (ν : Option Lifetime),
        (Γ₁.extendC (BC.LftOptConstraint.leEach ν ηs)).ctx =
          Γ₁.ctx.extend [] (BC.LftOptConstraint.leEach ν ηs) := by
      intro Γ₁ ν
      simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend]
    have h₀ := h.extendC (μ := μ₀) hηs
    have hsat : (Γ'.ctx.extend [] (BC.LftOptConstraint.leEach μ ηs)).SatisfiesList
        (BC.LftOptConstraint.leEach μ₀ ηs) := by
      intro c hcC
      simp only [BC.LftOptConstraint.leEach, List.mem_map] at hcC
      obtain ⟨γ, hγ, rfl⟩ := hcC
      have hμγ : BC.LftLe (Γ'.ctx.extend [] (BC.LftOptConstraint.leEach μ ηs)) μ (some γ) :=
        BC.LftCtx.extend_satisfies_of_mem Γ'.ctx [] (c := ⟨μ, some γ⟩)
          (by simp only [BC.LftOptConstraint.leEach, List.mem_map]; exact ⟨γ, hγ, rfl⟩)
      exact ((BC.Ctx.Le.self_extend_nil _ _).lftLe hle).trans hμγ
    have hle₂ : BC.Ctx.Le (Γ'.ctx.extend [] (BC.LftOptConstraint.leEach μ₀ ηs))
        (Γ'.ctx.extend [] (BC.LftOptConstraint.leEach μ ηs)) :=
      BC.LftCtx.extend_ctxLe_of_satisfies Γ'.ctx [] hsat
    have hnb' : ∀ x ∈ E, ∀ δ,
        BC.LftLe (Γ'.ctx.extend [] (BC.LftOptConstraint.leEach μ ηs)) (some x) δ →
        BC.LftLe Γ'.ctx (some x) δ := fun x hx δ hδ =>
      BC.LftLe.extend_leEach_inv (hnb x hx) (live_of_not_le (hnb x hx)) hδ
    refine ⟨⟨?_, ?_, h₀.2.2.1, ?_, ?_⟩, Or.inr ⟨?_, fun x hx hxμ => ?_⟩⟩
    · exact h₀.1
    · show Γ'.exists ∩ _ = ∅
      rw [h.2.1, Finset.empty_inter]
    · rw [hctx, hctx]
      exact (BC.Ctx.Le.extend h.2.2.2.1 (fun _ hβ => absurd hβ List.not_mem_nil) _).trans hle₂
    · intro x hx δ hδ
      rw [hctx] at hδ
      exact h₀.2.2.2.2 x hx δ
        ((hctx Γ' μ₀).symm ▸ (BC.Ctx.Le.self_extend_nil _ _).lftLe (hnb' x hx δ hδ))
    · rw [hctx]
      exact (BC.Ctx.Le.self_extend_nil _ _).lftLe hle
    · rw [hctx] at hxμ
      exact hnb x hx (hnb' x hx μ hxμ)

end MuChange

/-! ### LLBCα forgettability -/

/-- The hidden lifetimes of a child lie in any set containing those of its parent. -/
theorem Value.hiddenOf_child_sub {u c : Value} {e : PathElem} (h : u.childAt e = some c)
    {E : Finset Lifetime} (hE : ∀ x ∈ u.hiddenOf, x ∈ E) : ∀ x ∈ c.hiddenOf, x ∈ E :=
  fun _ hx => hE _ (Value.mem_hiddenOf_of_childAt h hx)

theorem BC.Value.WellFormed.mutLoan' {Δ : TyVarCtx} {α : Option BC.LftVar} {τ : BC.Value}
    (h : τ.WellFormed D Δ.toBC) (hα : ∀ x, α ≠ some (.bound x) := by simp) :
    (BC.Value.mutLoan α τ).WellFormed D Δ.toBC := by
  refine BC.Value.WellFormed.mutLoan_iff.mpr ⟨h, ?_⟩
  rcases α with _ | (a | x)
  · trivial
  · trivial
  · exact absurd rfl (hα x)

theorem list_bind_pure_ofOpt (αs : List (Option Lifetime)) :
    (do let a ← αs; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) =
      αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons, List.map_cons,
        List.singleton_append] at ih ⊢
      rw [ih]

/-- A multiset below one covered by `E` is covered by `E`. -/
private theorem mem_of_le_mem {E : Finset Lifetime} {U Y : Multiset Lifetime} (h : U ≤ Y)
    (hY : ∀ x ∈ Y, x ∈ E) : ∀ x ∈ U, x ∈ E :=
  fun x hx => hY x (Multiset.mem_of_le h hx)

/-- **One-way transport of LLBCα forgettability** along a weakening of a context binding
    nothing which gives the lifetimes of `E` no new upper bound, when the budget and the hidden
    lifetimes of the value lie in `E` and the value is well formed (its stored BC types are),
    with the change of the innermost forgotten borrow `μ₀` into a longer `μ^?` above no lifetime
    of `E` (`MuChange`; e.g. from `∅`): the fields of a folded ADT move from `Γ ∪ {μ₀ ≤ η⃗}` to
    `Γ' ∪ {μ^? ≤ η⃗}` (`MuChange.extendC`), the contents of borrows keep their own `μ^?`. -/
theorem ForgettableU.mono_cone_mu {Δ : TyVarCtx} (hD : D.WellFormed) {E : Finset Lifetime}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} {v : Value} (hf : ForgettableU D Δ Γ μ Α Y U inside v) :
    ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet} {μ' : Option Lifetime}, ExtConeLe E Γ Γ' →
      MuChange E Γ' μ μ' → BC.LftSet.Retarget Γ'.ctx Α Α' → U ≤ Y → (∀ x ∈ Y, x ∈ E) →
      (∀ x ∈ v.hiddenOf, x ∈ E) →
      (∃ Γ₀ Α₀ ad, v.WellFormed D Δ Γ₀ Α₀ ad) → ForgettableU D Δ Γ' μ' Α' Y U inside v := by
  induction hf with
  | var hv ht => exact fun _ _ _ _ _ _ _ => .var hv ht
  | lit hv => exact fun _ _ _ _ _ _ _ => .lit hv
  | deadMutBorrow hv hnf => exact fun hR _ _ _ _ _ _ => .deadMutBorrow hv (hR.notForbidden hnf)
  | mutLoan hv hbc =>
      intro Γ' Α' μ' hR hμ hA hUY hY _ hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .mutLoan rfl (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA
        (BC.Value.WellFormed.mutLoan' (BC.Value.WellFormed.latestFuture hw.2.2.2.1 hw.2.2.2.2))
        hbc)
  | cyclicMutLoan hv hbc =>
      intro Γ' Α' μ' hR hμ hA hUY hY _ hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .cyclicMutLoan rfl (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA
        (BC.Value.WellFormed.mutLoan' (BC.Value.WellFormed.latestFuture hw.2.2.2.1 hw.2.2.2.2))
        hbc)
  | cyclicMutBorrow hv hY₁ hcs hch _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      have hY₁E : ∀ x ∈ _, x ∈ E := fun x hx => hY x (Multiset.mem_of_le (hY₁.trans hUY) hx)
      refine .cyclicMutBorrow rfl hY₁ (by rw [hR.2.2.1]; exact hcs)
        (hR.chain hD hY₁E (Multiset.not_mem_of_inter_empty hcs) (LftSet.Retarget.refl' ∅)
          hw.2.2.2.2.2.1 hch) ?_
      have hcE := Value.hiddenOf_child_sub (e := .cycle) rfl hvE
      exact ih hR (Or.inl rfl) (LftSet.Retarget.refl' _) (add_le_add le_rfl hUY)
        (fun x hx => (Multiset.mem_add.mp hx).elim (hcE x) (hY x)) hcE ⟨_, _, _, hw.2.2.2.1⟩
  | virtualMutLoan hv hbc _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .virtualMutLoan rfl (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA
          (BC.Value.WellFormed.mutLoan'
            (BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2)) hbc)
        (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw.1⟩)
  | fakeMutLoan hv hallow _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .fakeMutLoan rfl (hallow.imp_right hR.2.2.2.1.lftDead)
        (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw⟩)
  | shrLoan hv hvis _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      refine .shrLoan rfl (fun hvt => ?_)
        (ih hR hμ ?_ hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw.2⟩)
      · rcases hvis hvt with hin | hdead | ⟨γ, hγ, hβγ⟩
        · exact Or.inl hin
        · exact Or.inr (Or.inl (hR.2.2.2.1.lftDead hdead))
        · rcases hA γ hγ with hγ' | hdγ
          · exact Or.inr (Or.inr ⟨γ, hγ', hR.2.2.2.1.lftLe hβγ⟩)
          · exact Or.inr (Or.inl (hdγ.leDead (hR.2.2.2.1.lftLe hβγ)))
      · split
        · exact LftSet.Retarget.insert' hA _
        · exact hA
  | shrBorrow hv => exact fun _ _ _ _ _ _ _ => .shrBorrow hv
  | deadShrBorrow hv => exact fun _ _ _ _ _ _ _ => .deadShrBorrow hv
  | resBorrow hv hbcT hbcF =>
      intro Γ' Α' μ' hR hμ hA hUY hY _ hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      obtain ⟨-, -, -, -, -, hcomp, -, hwp, hwf', hws⟩ := hw
      have hwl := BC.Value.WellFormed.latestFuture hwp hws
      refine .resBorrow rfl (fun h => hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA ?_ (hbcT h))
        (fun h => hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA ?_ (hbcF h))
      · exact BC.Value.WellFormed.resBorrow_iff.mpr ⟨hcomp, hwl, hwf', by simp, by simp⟩
      · exact BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hcomp.symm, hwf', hwl, by simp⟩
  | activatedResBorrow hv hbc _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .activatedResBorrow rfl (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA hw.1 hbc)
        (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw.2.1⟩)
  | cyclicResBorrow hv hbc =>
      intro Γ' Α' μ' hR hμ hA hUY hY _ hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      obtain ⟨-, -, hcomp, -, -, hwf', hwp, hws⟩ := hw
      exact .cyclicResBorrow rfl (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA
        (BC.Value.WellFormed.mutBorrow_iff.mpr
          ⟨hcomp, hwf', BC.Value.WellFormed.latestFuture hwp hws, by simp⟩) hbc)
  | resLoan hv hY₁ hcs hch hnf _ hbc ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      obtain ⟨-, -, -, hwc, -, -, -, -, -, -, hwfut, hws⟩ := hw
      have hY₁E : ∀ x ∈ _, x ∈ E := fun x hx => hY x (Multiset.mem_of_le (hY₁.trans hUY) hx)
      have hwcBC := (Value.WellFormed.toBC hwc hD).toWF (Value.WellFormed.toBC_closed hwc hD)
      refine .resLoan rfl hY₁ (by rw [hR.2.2.1]; exact hcs)
        ((hR.kill _).chain hD hY₁E (Multiset.not_mem_of_inter_empty hcs)
          (LftSet.Retarget.refl' ∅) hwcBC hch) ((hR.kill _).noForbidden hnf) ?_
        (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA
          (BC.Value.WellFormed.mutLoan' (BC.Value.WellFormed.latestFuture hwfut hws)) hbc)
      exact ih hR (Or.inl rfl) (LftSet.Retarget.filterLe' hR.2.2.2.1 hA _) hUY hY
        (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hwc⟩
  | activatedResLoan hv hnf hbc _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      have hwt := (BC.Value.WellFormed.resLoan_iff.mp hw.2.1).2.2.2.2.1
      exact .activatedResLoan rfl (hR.notForbidden hnf)
        (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA (BC.Value.WellFormed.mutLoan' hwt) hbc)
        (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw.2.2.1⟩)
  | ghost hv _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .ghost rfl (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw⟩)
  | cyclicResLoan hv hbc =>
      intro Γ' Α' μ' hR hμ hA hUY hY _ hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      obtain ⟨-, -, -, -, -, hwfut, hws⟩ := hw
      exact .cyclicResLoan rfl (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA
        (BC.Value.WellFormed.mutLoan' (BC.Value.WellFormed.latestFuture hwfut hws)) hbc)
  | box hv _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .box rfl (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .deref) rfl hvE) ⟨_, _, _, hw⟩)
  | bot hv => exact fun _ _ _ _ _ _ _ => .bot hv
  | fnPtr hv => exact fun _ _ _ _ _ _ _ => .fnPtr hv
  | tuple hv hlenY hsum hfund hlenU hsumU hUs _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      refine .tuple rfl hlenY hsum hfund hlenU hsumU hUs (fun i hi hi' hi'' => ?_)
      have hYi : ∀ x ∈ _, x ∈ E := fun x hx =>
        hY x (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hi') hsum) hx)
      refine ih i hi hi' hi'' hR hμ hA (hUs i hi'' hi') hYi
        (Value.hiddenOf_child_sub (u := .tuple _) (e := .field i)
          (List.getElem?_eq_getElem hi) hvE)
        ⟨_, _, _, Values.WellFormed.get hw i hi⟩
  | mutBorrow hv hY₁ hcs hch hnf _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      have hwc := hw.2.2.2.1
      have hY₁E : ∀ x ∈ _, x ∈ E := fun x hx => hY x (Multiset.mem_of_le (hY₁.trans hUY) hx)
      have hwcBC := (Value.WellFormed.toBC hwc hD).toWF (Value.WellFormed.toBC_closed hwc hD)
      refine .mutBorrow rfl hY₁ (by rw [hR.2.2.1]; exact hcs)
        ((hR.kill _).chain hD hY₁E (Multiset.not_mem_of_inter_empty hcs)
          (LftSet.Retarget.refl' ∅) hwcBC hch) ((hR.kill _).noForbidden hnf) ?_
      exact ih hR (Or.inl rfl) (LftSet.Retarget.filterLe' hR.2.2.2.1 hA _) hUY hY
        (Value.hiddenOf_child_sub (e := .deref) rfl hvE) ⟨_, _, _, hwc⟩
  | @adt Γ μ₀ _ _ _ _ _ _ _ _ cons _ _ _ ηs γs _ Ys Us hv hd hshape hlenτ hm hlenvs hclause hnil hγ
      hγcs hΓ₁ hlenY hlenU hconsY hnconsY hUs _ ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv hΓ₁
      obtain ⟨_, _, _, hw⟩ := hwf
      have hηs : ∀ η ∈ ηs, η ∈ E := fun η hη => hvE η (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
          Finset.mem_union, List.mem_toFinset]
        exact Or.inl (Or.inr hη))
      have hγE : ∀ γ ∈ γs, γ ∈ E := by
        intro γ hγ'
        cases hcons : cons
        case false =>
          rw [hnil hcons] at hγ'
          exact absurd hγ' List.not_mem_nil
        case true =>
          exact hY γ (Multiset.mem_of_le hUY (Multiset.mem_of_le
            ((Multiset.le_add_right _ _).trans (hconsY hcons).2.1) (by simpa using hγ')))
      have hηγ : ∀ η ∈ ηs ++ γs, η ∈ E := fun η h =>
        (List.mem_append.mp h).elim (hηs η) (hγE η)
      refine .adt rfl hd hshape hlenτ hm hlenvs (fun hc => ?_) hnil hγ
        (by rw [hR.2.2.1]; exact hγcs) rfl hlenY hlenU hconsY hnconsY hUs
        (fun k hk hk' hk'' => ?_)
      · obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        refine ⟨αs, hsome, hlenα, hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA ?_ hforget⟩
        have hwBC := (Value.WellFormed.toBC hw hD).toWF (Value.WellFormed.toBC_closed hw hD)
        subst hsome hc
        simp only [Value.toBC] at hwBC
        rw [list_bind_pure_ofOpt] at hwBC
        exact hwBC
      · have hvk : ∀ x ∈ _, x ∈ E :=
          Value.hiddenOf_child_sub (u := .adt _ _ _ _ _ _ _) (e := .field k)
            (List.getElem?_eq_getElem hk) hvE
        have hYk : ∀ x ∈ Ys[k], x ∈ E := by
          cases hcons : cons
          case false =>
            rw [hnconsY hcons k hk hk']
            exact hvk
          case true =>
            exact fun x hx =>
              hY x (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hk') (hconsY hcons).1) hx)
        obtain ⟨hR', hμ'⟩ := hμ.extendC hR hηγ
        rw [← BC.ExtLftCtx.extendC_leEach_union, ← BC.ExtLftCtx.extendC_leEach_union] at hR'
        rw [← BC.ExtLftCtx.extendC_leEach_union] at hμ'
        exact ih k hk hk' hk'' (hR'.withConsumedAdt cons) hμ'
          (LftSet.Retarget.mono' (BC.ExtLftCtx.ctxLe_extendC Γ' _) hA) (hUs k hk'' hk') hYk hvk
          ⟨_, _, _, Values.WellFormed.get hw.2.1 k hk⟩
  | ifThenElse hv _ hbc ih =>
      intro Γ' Α' μ' hR hμ hA hUY hY hvE hwf
      subst hv
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .ifThenElse rfl
        (ih hR hμ hA hUY hY (Value.hiddenOf_child_sub (e := .ifThenElse) rfl hvE) ⟨_, _, _, hw.1⟩)
        (hR.chainForget_mu hD hμ (mem_of_le_mem hUY hY) hA hw.2.1 hbc)

/-- **One-way transport of LLBCα forgettability** along a weakening of a context binding
    nothing which gives the lifetimes of `E` no new upper bound, when the budget and the hidden
    lifetimes of the value lie in `E` and the value is well formed (its stored BC types are). -/
theorem ForgettableU.mono_cone {Δ : TyVarCtx} (hD : D.WellFormed) {E : Finset Lifetime}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} {v : Value} (hf : ForgettableU D Δ Γ μ Α Y U inside v)
    {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet} (hR : ExtConeLe E Γ Γ')
    (hA : BC.LftSet.Retarget Γ'.ctx Α Α') (hUY : U ≤ Y) (hY : ∀ x ∈ Y, x ∈ E)
    (hvE : ∀ x ∈ v.hiddenOf, x ∈ E) (hwf : ∃ Γ₀ Α₀ ad, v.WellFormed D Δ Γ₀ Α₀ ad) :
    ForgettableU D Δ Γ' μ Α' Y U inside v :=
  hf.mono_cone_mu hD hR (Or.inl rfl) hA hUY hY hvE hwf

/-- `ForgettableU.mono_cone` at `U = Y`. -/
theorem Forgettable.mono_cone {Δ : TyVarCtx} (hD : D.WellFormed) {E : Finset Lifetime}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {v : Value} (hf : Forgettable D Δ Γ μ Α Y inside v)
    {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet} (hR : ExtConeLe E Γ Γ')
    (hA : BC.LftSet.Retarget Γ'.ctx Α Α') (hY : ∀ x ∈ Y, x ∈ E) (hvE : ∀ x ∈ v.hiddenOf, x ∈ E)
    (hwf : ∃ Γ₀ Α₀ ad, v.WellFormed D Δ Γ₀ Α₀ ad) : Forgettable D Δ Γ' μ Α' Y inside v :=
  ForgettableU.mono_cone hD hf hR hA le_rfl hY hvE hwf

/-- Freezing more lifetimes keeps a type frozen (as `BC.Value.AllFrozen.mono` of
    `CopyableCycle.lean`, which this module does not import). -/
theorem BC.Value.AllFrozen.mono_frozen
    {Γ Γ' : BC.LftCtx} {τ : BC.Value}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (h : τ.AllFrozen Γ) :
    τ.AllFrozen Γ' := by
  have hopt : ∀ α : Option BC.LftVar,
      BC.LftFrozenOptOrBound Γ α → BC.LftFrozenOptOrBound Γ' α := by
    intro α hα
    match α, hα with
    | none, hα => exact hα
    | some (.free a), hα => exact hfrozen hα
    | some (.bound b), hα => exact hα
  induction τ using BC.Value.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Value.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨fun α hα => hfrozen (h.1 α hα), fun τ' hmem => ihs τ' hmem (h.2.1 τ' hmem),
        ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact ihs τ hmem (h.2 τ hmem)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact fun υ hmem => ihυ υ hmem (h υ hmem)

/-! ### LLBCα positional typing -/

/-- The image of a well-formed LLBCα value is a well-formed BC type. -/
theorem Value.WellFormed.toBC_wf {Δ : TyVarCtx} (hD : D.WellFormed) {Γ₀ : LftCtx}
    {Α₀ : BC.LftSet} {ad : Bool} {v : Value} (hw : v.WellFormed D Δ Γ₀ Α₀ ad) :
    v.toBC.WellFormed D Δ.toBC :=
  (Value.WellFormed.toBC hw hD).toWF (Value.WellFormed.toBC_closed hw hD)

/-- **One-way transport of LLBCα positional typing** along a weakening of a context binding
    nothing which gives the lifetimes of `E` no new upper bound, when the budget and the hidden
    lifetimes of the value lie in `E` and the value is well formed. -/
theorem HasTypeY.mono_cone {Δ : TyVarCtx} (hD : D.WellFormed) {E : Finset Lifetime}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet}, ExtConeLe E Γ Γ' →
      BC.LftSet.Retarget Γ'.ctx Α Α' → U ≤ Y → (∀ x ∈ Y, x ∈ E) → (∀ x ∈ v.hiddenOf, x ∈ E) →
      (∃ Γ₀ Α₀ ad, v.WellFormed D Δ Γ₀ Α₀ ad) → HasTypeY D Δ Γ' Α' Y U v τ := by
  induction h with
  | exact htgt hY hnf => exact fun hR _ _ _ _ _ => .exact htgt hY (hR.noForbidden hnf)
  | tail hsub hch hYle hU hU₁ hbind hcons hnf ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      have hτ := (hsub.toChain hR.1).wf_fwd hD (Value.WellFormed.toBC_wf hD hw)
      have hY₁ : ∀ x ∈ _, x ∈ E := fun x hx =>
        hY x (Multiset.mem_of_le hYle (Multiset.mem_add.mpr (Or.inl hx)))
      have hY₂ : ∀ x ∈ _, x ∈ E := fun x hx =>
        hY x (Multiset.mem_of_le hYle (Multiset.mem_add.mpr (Or.inr hx)))
      exact .tail (ih hR hA hU₁ hY₁ hvE ⟨_, _, _, hw⟩)
        (hR.chain hD hY₂ (Multiset.not_mem_of_inter_empty hcons) hA hτ hch) hYle hU hU₁ hbind
        (by rw [hR.2.2.1]; exact hcons) (hR.noForbidden hnf)
  | tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      refine .tuple rfl htgt hlen hlenY hsum hfund hlenU hsumU hUs
        (fun i hi hi' hi'' hi''' => ?_)
      exact ih i hi hi' hi'' hi''' (hR.withConsumed _) hA (hUs i hi''' hi'')
        (fun x hx => hY x (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hi'') hsum) hx))
        (Value.hiddenOf_child_sub (u := .tuple _) (e := .field i)
          (List.getElem?_eq_getElem hi) hvE)
        ⟨_, _, _, Values.WellFormed.get hw i hi⟩
  | @cons _ _ _ _ _ _ _ _ _ _ _ ηs _ _ Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      refine .cons rfl htgt hlen hlenY hsum hfund hlenU hsumU hUs
        (fun k hk hk' hk'' hk''' => ?_)
      exact ih k hk hk' hk'' hk''' (by
          simpa only [Finset.union_assoc] using
            hR.withConsumed (ηs.toFinset ∪ (lftBudgetSumExcept Us k).toFinset)) hA (hUs k hk''' hk'')
        (fun x hx => hY x (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hk'') hsum) hx))
        (Value.hiddenOf_child_sub (u := .adt _ _ _ _ _ _ _) (e := .field k)
          (List.getElem?_eq_getElem hk) hvE)
        ⟨_, _, _, Values.WellFormed.get hw.2.1 k hk⟩
  | fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum
      hfund hlenU hsumU hUs hdisjU _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      refine .fold rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup
        (by rw [hR.2.2.1]; exact hcs) (fun i hi => hR.notForbidden (hnfα i hi))
        (fun j hj => hR.noForbidden (hnfτ j hj)) hηd hσ hlenυ hlenY hsum hfund hlenU hsumU hUs
        hdisjU (fun k hk hk' hk'' hk''' => ?_)
      exact ih k hk hk' hk'' hk''' (hR.withConsumed _) hA (hUs k hk''' hk'')
        (fun x hx => hY x (Multiset.mem_of_le
          (le_trans (lftBudgetSum_ge hk'') ((Multiset.le_add_left _ _).trans hsum)) hx))
        (Value.hiddenOf_child_sub (u := .adt _ _ _ _ _ _ _) (e := .field k)
          (List.getElem?_eq_getElem hk) hvE)
        ⟨_, _, _, Values.WellFormed.get hw.2.1 k hk⟩
  | cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hsub ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc htgt
      obtain ⟨_, _, _, hw⟩ := hwf
      have htw := ((HasTypeY.cyclicMutBorrow (Α := Α) (Y := Y) rfl rfl hge hnf hp hnfp hnfp' hY₂
        hY₂U hcs hY₂d hch hnfc_c hnfc hsub).toChain hR.1).wf_fwd hD (Value.WellFormed.toBC_wf hD hw)
      have htw' := BC.Value.WellFormed.mutBorrow_iff.mp htw
      have hvw := BC.Value.WellFormed.mutBorrow_iff.mp
        (by simpa only [Value.toBC] using Value.WellFormed.toBC_wf hD hw)
      have hvcE := Value.hiddenOf_child_sub (e := .cycle) rfl hvE
      exact .cyclicMutBorrow rfl rfl (hR.2.2.2.1.lftLe hge)
        ⟨hR.notForbidden hnf.1, hR.notForbidden hnf.2⟩
        (hR.extSubtype_seal hD (LftSet.Retarget.refl' ∅) htw'.2.1 hp) (hR.noForbidden hnfp)
        (hR.noForbidden hnfp') hY₂ hY₂U (by rw [hR.2.2.1]; exact hcs) hY₂d
        (hR.chain hD (fun x hx => hvcE x (Multiset.mem_of_le hY₂ hx))
          (Multiset.not_mem_of_inter_empty hcs) (LftSet.Retarget.refl' ∅) hvw.2.2.1 hch)
        (hR.noForbidden hnfc_c) (hR.noForbidden hnfc)
        (ih hR.ext_ctx (LftSet.Retarget.refl' ∅) le_rfl hvcE hvcE ⟨_, _, _, hw.2.2.2.1⟩)
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj hsub ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc htgt
      obtain ⟨_, _, _, hw⟩ := hwf
      have htw := ((HasTypeY.mutBorrow rfl rfl hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj hsub).toChain
        hR.1).wf_fwd hD (Value.WellFormed.toBC_wf hD hw)
      have htw' := BC.Value.WellFormed.mutBorrow_iff.mp htw
      exact .mutBorrow rfl rfl (hR.2.2.2.1.lftLe hge)
        ⟨hR.notForbidden hnf.1, hR.notForbidden hnf.2⟩
        (hR.extSubtype_seal hD (LftSet.Retarget.refl' ∅) htw'.2.1 hp) (hR.noForbidden hnfp)
        (hR.noForbidden hnfp') hYc hUc hUcY hdisj
        (ih hR (LftSet.Retarget.filterLe' hR.2.2.2.1 hA _) hUcY
          (fun x hx => hY x (Multiset.mem_of_le hYc hx))
          (Value.hiddenOf_child_sub (e := .deref) rfl hvE) ⟨_, _, _, hw.2.2.2.1⟩)
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hsub ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc htgt
      obtain ⟨_, _, _, hw⟩ := hwf
      have htw := ((HasTypeY.resLoan rfl rfl hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc
        hUcY hdisj hsub).toChain hR.1).wf_fwd hD (Value.WellFormed.toBC_wf hD hw)
      have htw' := BC.Value.WellFormed.resLoan_iff.mp htw
      exact .resLoan rfl rfl (hR.2.2.2.1.lftLe hge) (hR.2.2.2.1.lftLe hle)
        ⟨hR.notForbidden hnf.1, hR.notForbidden hnf.2.1, hR.notForbidden hnf.2.2.1,
          hR.notForbidden hnf.2.2.2⟩
        (hR.extSubtype_seal hD (LftSet.Retarget.refl' ∅) htw'.2.2.1 hp)
        (hR.extSubtype_seal hD hA (hf.wf_bwd hD htw'.2.2.2.2.1) hf)
        (hR.noForbidden hnfp) (hR.noForbidden hnfp') (hR.noForbidden hnff)
        (hR.noForbidden hnff') hYc hUc hUcY hdisj
        (ih hR (LftSet.Retarget.filterLe' hR.2.2.2.1 hA _) hUcY
          (fun x hx => hY x (Multiset.mem_of_le hYc hx))
          (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw.2.2.2.1⟩)
  | shrLoanHidden hsrc _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .shrLoanHidden rfl
        (ih hR hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw.2⟩)
  | ghost hsrc _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .ghost rfl
        (ih hR hA hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE) ⟨_, _, _, hw⟩)
  | box hsrc htgt _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .box rfl htgt
        (ih hR hA hUY hY (Value.hiddenOf_child_sub (e := .deref) rfl hvE) ⟨_, _, _, hw⟩)
  | bot htgt hYle hYh hcons hch hxf hcompat hf hct hnf =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      obtain ⟨_, _, _, hw⟩ := hwf
      have hwv := Value.WellFormed.toBC_wf hD hw
      have hsub : ∀ x ∈ _, x ∈ _ := fun x hx => Multiset.mem_of_le (hYle.trans hUY) hx
      have hnc := Multiset.not_mem_of_inter_empty hcons
      exact .bot htgt hYle hYh (by rw [hR.2.2.1]; exact hcons)
        (hR.chain hD (fun x hx => hY x (hsub x (Multiset.mem_add.mpr (Or.inl hx))))
          (fun x hx => hnc x (Multiset.mem_add.mpr (Or.inl hx))) hA hwv hch)
        (hR.extForgettable_step hD
          (fun x hx => hY x (hsub x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))))
          (fun x hx => hnc x (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))) hA
          (hch.wf_fwd hD hwv) hxf)
        hcompat (ForgettableU.mono_cone hD hf hR.ext_ctx hA le_rfl hvE hvE ⟨_, _, _, hw⟩) hct
        (hR.noForbidden hnf)
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj (hR.noForbidden hnf)
        (ih hR hA hUvY (fun x hx => hY x (Multiset.mem_of_le hYv hx))
          (Value.hiddenOf_child_sub (e := .ifThenElse) rfl hvE) ⟨_, _, _, hw.1⟩)
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
      intro Γ' Α' hR hA hUY hY hvE hwf
      subst hsrc
      obtain ⟨_, _, _, hw⟩ := hwf
      exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj (hR.noForbidden hnf)
        (ih hR hA hUvY (fun x hx => hY x (Multiset.mem_of_le hYv hx))
          (Value.hiddenOf_child_sub (e := .ifThenElse) rfl hvE) ⟨_, _, _, hw.1⟩)

/-! ### Value well-formedness -/

theorem Value.hiddenOf_mem_tuple {E : Finset Lifetime} {vs : List Value} {w : Value}
    (hw : w ∈ vs) (hE : ∀ x ∈ (Value.tuple vs).hiddenOf, x ∈ E) :
    ∀ x ∈ w.hiddenOf, x ∈ E := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact Value.hiddenOf_child_sub (u := .tuple vs) (e := .field i)
    (List.getElem?_eq_getElem hi) hE

theorem Value.hiddenOf_mem_adt {E : Finset Lifetime} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {w : Value} (hw : w ∈ vs)
    (hE : ∀ x ∈ (Value.adt T n cons αs? τs vs ηs).hiddenOf, x ∈ E) :
    ∀ x ∈ w.hiddenOf, x ∈ E := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact Value.hiddenOf_child_sub (u := .adt T n cons αs? τs vs ηs) (e := .field i)
    (List.getElem?_eq_getElem hi) hE

/-- **One-way transport of value well-formedness** along a weakening which gives the
    lifetimes of `E` (containing the hidden lifetimes of the value) no new upper bound: the
    counterpart of `Value.WellFormed.mono` without the reverse weakening. The typings and
    forgettability premises transport by `HasTypeY.mono_cone` / `Forgettable.mono_cone`, the
    pinned views (in `shared-strict`) by `Pin.mono_sharedStrict`. -/
theorem Value.WellFormed.mono_cone {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed) {E : Finset Lifetime}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hcone : ConeOn E Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hHiddenSubset : Γ.hidden ⊆ Γ'.hidden)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hvE : ∀ x ∈ v.hiddenOf, x ∈ E)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have tyT : ∀ {Γ₁ Γ₁' : BC.LftCtx}, BC.Ctx.Le Γ₁ Γ₁' → ConeOn E Γ₁ Γ₁' →
      ∀ {w : Value} {Α' : BC.LftSet} {τ : BC.Value} {Γ₀ : LftCtx} {Α₀ : BC.LftSet} {ad : Bool},
      w.WellFormed D Δ Γ₀ Α₀ ad → (∀ x ∈ w.hiddenOf, x ∈ E) →
      HasType D Δ Γ₁ Α' w τ → HasType D Δ Γ₁' Α' w τ :=
    fun hle hc _ _ _ _ _ _ hw hE ht =>
      HasTypeY.mono_cone hD ht (Γ' := .ext _) ⟨rfl, rfl, rfl, hle, hc⟩
        (LftSet.Retarget.refl' _) le_rfl hE hE ⟨_, _, _, hw⟩
  have fgT : ∀ {w : Value} {Α' : BC.LftSet} {inside : Bool} {Γ₀ : LftCtx} {Α₀ : BC.LftSet}
      {ad : Bool}, w.WellFormed D Δ Γ₀ Α₀ ad → (∀ x ∈ w.hiddenOf, x ∈ E) →
      Forgettable₀ D Δ (.ext Γ) Α' inside w → Forgettable₀ D Δ (.ext Γ') Α' inside w :=
    fun hw hE hf =>
      Forgettable.mono_cone hD hf (Γ' := .ext Γ') ⟨rfl, rfl, rfl, hΓΓ', hcone⟩
        (LftSet.Retarget.refl' _) hE hE ⟨_, _, _, hw⟩
  have pinT : ∀ {a b : BC.Value}, b.WellFormed D Δ.toBC →
      Pin D Δ (.ext Γ) ∅ .sharedStrict a b → Pin D Δ (.ext Γ') ∅ .sharedStrict a b :=
    fun hw hp => Pin.mono_sharedStrict hD hΓΓ' hw hp
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      (∀ x ∈ v.hiddenOf, x ∈ E) →
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.WellFormed D Δ Γ' Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hDeadBack hvE hwf hsize
        omega
    | succ n ih =>
        intro v Α allowDead hDeadBack hvE hwf hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono hD hΓΓ' hDeadBack hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hDeadBack (Value.hiddenOf_child_sub (e := .ifThenElse) rfl hvE) hwf.1
                (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              pinT hwf.2.1 hwf.2.2.2.1, hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget⟩ := hwf
            have hv' := Value.hiddenOf_child_sub (e := .var) rfl hvE
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hv' hwfInner (by simp_all; omega),
              tyT hΓΓ' hcone hwfInner hv' htype,
              hvalueFrozen.mono hFrozenSubset hHiddenSubset, hwfτ,
              fun hconstraint => fgT hwfInner hv' (hforget hconstraint)⟩
        | tuple vs =>
            have listKey : ∀ ws : List Value, (∀ w ∈ ws, ∀ x ∈ w.hiddenOf, x ∈ E) →
                Values.WellFormed D Δ Γ Α ws allowDead →
                sizeOf ws < sizeOf vs + 1 →
                Values.WellFormed D Δ Γ' Α ws allowDead := by
              intro ws
              induction ws with
              | nil =>
                  intro _ _ _
                  trivial
              | cons w ws ihTail =>
                  intro hE hwf' hsize'
                  exact ⟨ih hDeadBack (hE w List.mem_cons_self) hwf'.1
                      (by simp at hsize hsize' ⊢; omega),
                    ihTail (fun w' hw' => hE w' (List.mem_cons_of_mem _ hw')) hwf'.2
                      (by simp at hsize' ⊢; omega)⟩
            exact listKey vs (fun w hw => Value.hiddenOf_mem_tuple hw hvE) hwf (by omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2,
              (ih hDeadBack (Value.hiddenOf_child_sub (e := .deref) rfl hvE) hwf.2.2.2.1
                (by simp_all; omega)).change_alpha_core
                (AlphaRetargetHidden.filterLe_ctxLe hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            have hvc := Value.hiddenOf_child_sub (e := .loan) rfl hvE
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih hDeadBack hvc hc (by simp at hsize; omega)).change_alpha_core
                (AlphaRetargetHidden.filterLe_ctxLe hΓΓ'), hcp, hpf, hs.mono_ext hD hΓΓ' hf,
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, tyT hΓΓ' hcone hc hvc (hh hv).2.1,
                (fgT hc hvc (hh hv).2.2).change_alpha_core
                  (AlphaRetargetHidden.filterLe_ctxLe hΓΓ')
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
                  (fun _ ha => Multiset.mem_toFinset.mpr ha)
                  (fun _ ha => Multiset.mem_toFinset.mpr ha)⟩,
              fun hv => hΓΓ'.lftDead (hvis hv), hp, hf,
              hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono_ext hD hΓΓ' hp).retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono_ext hD hΓΓ' hf, hp, hf, hts⟩
        | activatedResLoan =>
            have hvl := Value.hiddenOf_child_sub (e := .loan) rfl hvE
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hDeadBack hvl hwf.2.2.1 (by simp at hsize; omega),
              tyT hΓΓ' hcone hwf.2.2.1 hvl hwf.2.2.2⟩
        | ghost w ηs =>
            exact ih (v := w) hDeadBack (Value.hiddenOf_child_sub (e := .loan) rfl hvE) hwf
              (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
        | activatedResBorrow =>
            have hvb := Value.hiddenOf_child_sub (e := .loan) rfl hvE
            exact ⟨hwf.1, ih hDeadBack hvb hwf.2.1 (by simp at hsize; omega),
              tyT hΓΓ' hcone hwf.2.1 hvb hwf.2.2⟩
        | cyclicResLoan =>
            have hvc := Value.hiddenOf_child_sub (e := .loan) rfl hvE
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1,
              ih (fun h => absurd h (by simp)) hvc hwf.2.2.2.1 (by simp at hsize; omega),
              fgT hwf.2.2.2.1 hvc hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1,
              (hwf.2.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hwf.2.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.1,
              pinT hwf.2.2.2.1 hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hDeadBack hwf.2.1,
              hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            have hvc := Value.hiddenOf_child_sub (e := .cycle) rfl hvE
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              tyT hΓΓ' hcone hwf.2.2.2.1 hvc hwf.2.2.1,
              ih (fun h => absurd h (by simp)) hvc hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.1,
              pinT hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ _ v _ _ =>
            have hvv := Value.hiddenOf_child_sub (e := .loan) rfl hvE
            have hconeKill : ConeOn E (Γ.kill (some α₀)) (Γ'.kill (some α₀)) := by
              rw [LftCtx.kill_toLftCtx, LftCtx.kill_toLftCtx]
              exact hcone.kill _
            exact ⟨ih hDeadBack hvv hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              tyT (LftCtx.ctxLe_kill hΓΓ' _) hconeKill hwf.1 hvv hwf.2.2.1,
              hwf.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1,
              fgT hwf.1 hvv hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack (Value.hiddenOf_child_sub (e := .loan) rfl hvE) hwf
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α v =>
            have hvSize : sizeOf v < n := by
              have hvBound :
                  sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_,
              ih hDeadBack (Value.hiddenOf_child_sub (e := .loan) rfl hvE) hwf.2 hvSize⟩
            rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
            · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
            · by_cases hdγ : BC.LftDead Γ' γ
              · by_cases hAD : allowDead = true
                · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
                · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hwf.1.mono_ext hD hΓΓ' (.shrBorrow (α := some _) rfl hwf.2.2.1), hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hwf.1.mono_ext hD hΓΓ' (.shrBorrow rfl hwf.2.2.2), hΓΓ'.lftDead hwf.2.1, hwf.2.2.1,
              hwf.2.2.2⟩
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack (Value.hiddenOf_child_sub (e := .deref) rfl hvE) hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                have hvb := Value.hiddenOf_child_sub (e := .bot) rfl hvE
                exact ⟨fgT hwf.2.2.1 hvb hwf.1, hwf.2.1,
                  ih hDeadBack hvb hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ ws : List Value, (∀ w ∈ ws, ∀ x ∈ w.hiddenOf, x ∈ E) →
                Values.WellFormed D Δ Γ Α ws allowDead →
                sizeOf ws < n + 1 →
                Values.WellFormed D Δ Γ' Α ws allowDead := by
              intro ws
              induction ws with
              | nil =>
                  intro _ _ _
                  trivial
              | cons w ws ihTail =>
                  intro hE hwf' hsize'
                  exact ⟨ih hDeadBack (hE w List.mem_cons_self) hwf'.1
                      (by simp at hsize'; omega),
                    ihTail (fun w' hw' => hE w' (List.mem_cons_of_mem _ hw')) hwf'.2
                      (by simp at hsize' ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hshape, hα, hτ, ?_⟩,
              listKey vs (fun w hw => Value.hiddenOf_mem_adt hw hvE) hvs hvsSize, hwfa⟩
            obtain ⟨hmlt, hconsη, hrest⟩ := hmatch
            refine ⟨hmlt, hconsη, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat, fun hc =>
              ⟨(htype hc).1, (htype hc).2.1,
                fun k hk hk' => tyT hΓΓ' hcone (Values.WellFormed.get hvs k hk)
                  (Value.hiddenOf_mem_adt (List.getElem_mem hk) hvE)
                  ((htype hc).2.2 k hk hk')⟩⟩
  exact key (sizeOf v + 1) hDeadBack hvE hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Typing.InvisibleBorrows
public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer

/-!
# Caller-frame dead forms: R0 helpers (E2, design v17 R27.23 §5 "w1")

Proof-only. Lemmas stated over existing definitions only (explicit `HasType` conclusions), for the
`FrameDeadForms` carry of R27.22 §3:

1. **Entry escape** (ported from `AFScratch2`): `prot(Γ, Ω) ⊆ frz(Γ.freeze, Ω)`, hence a caller
   mutable borrow at a pinnable position whose `α₀` is live or hidden has `α₀` frozen or in `frz`
   in the callee context `Γ.freeze` (L7.2).
2. **(C2) rename equivariance**: the callee's reveals are simulated by a Reorg-SubstLifetimes with a
   permutation fixing `lifetimes(Γ)` followed by an identity renaming (`reveal_normalize`,
   `Reorg/RenameInv.lean`). So the renaming of (C2) is `Env.substLifetimes σ` for a permutation
   `σ`; `hctx`, `frz`, `prot` and forms are equivariant along it.
3. **PMB-Kill read-back**: a mutable borrow read below the value written into the loan by
   ReorgEnd-PinnedMutableBorrow-Kill was read in the pinned content `v_c` before, at the same loan,
   initial lifetime and initial promise.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### 1. Entry escape (`AFScratch2`) -/

/-- `prot(Γ, Ω) ⊆ frz(Γ.freeze, Ω)`: at callee entry the caller's protection becomes `frz`. -/
theorem Env.prot_subset_frz_freeze (Γ : LftCtx) (Ω : Env) :
    Env.prot Γ Ω ⊆ Env.frz Γ.freeze Ω :=
  Env.reach_mono fun x hx => by simp [BC.LftCtx.freeze, hx]

/-- Entry half of the outer escape from L7.2: a caller mutable borrow (any view) at a position
    pinnable for its `α₀`, with `α₀` live or hidden, has `α₀` frozen or in `frz` in the callee
    context `Γ.freeze`. -/
theorem Env.entry_escape_of_L72 {Γ : LftCtx} {Ω : Env} (hL : Env.HiddenPinned2 Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hp : Ω.PinnablePath α₀ π)
    (hα : α₀ ∈ Γ.live ∨ α₀ ∈ Ω.hidden) :
    α₀ ∈ Γ.freeze.frozen ∪ Env.frz Γ.freeze Ω := by
  rcases hα with h | h
  · exact Finset.mem_union_left _ (by simp [BC.LftCtx.freeze, h])
  · exact Finset.mem_union_right _
      (Env.prot_subset_frz_freeze Γ Ω (hL π ℓ α₀ α τ_p_0 τ_p w hr hp h))

/-! ### 2. (C2) rename equivariance, along a permutation of lifetimes -/

/-- `frz` along a permutation. -/
theorem Env.frz_rename (σ : Equiv.Perm Lifetime) (Γ : LftCtx) (Ω : Env) :
    Env.frz (Γ.substLifetimes σ) (Ω.substLifetimes σ) = (Env.frz Γ Ω).image σ :=
  Env.frz_map_injective σ.injective (Env.hidden_anchors_substLifetimes σ Ω).1
    (Env.hidden_anchors_substLifetimes σ Ω).2

/-- `prot` along a permutation. -/
theorem Env.prot_rename (σ : Equiv.Perm Lifetime) (Γ : LftCtx) (Ω : Env) :
    Env.prot (Γ.substLifetimes σ) (Ω.substLifetimes σ) = (Env.prot Γ Ω).image σ :=
  Env.prot_map_injective σ.injective (Env.hidden_anchors_substLifetimes σ Ω).1
    (Env.hidden_anchors_substLifetimes σ Ω).2

/-- **Forms are equivariant**: a give-back typing in `Γ^Ω` is mapped by a permutation `σ` to one in
    `σ(Γ)^σ(Ω)` (`HasType.renameLifetimes`, then `Env.hctx_substLifetimes_le`). The simulated
    reveals use a permutation fixing `lifetimes(Γ)`, so `σ(Γ) = Γ`
    there (`BC.LftCtx.substLifetimes_eq_self`). -/
theorem HasType.rename {Δ : TyVarCtx} (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    {w : Value} {τ : BC.Ty} (h : HasType D Δ (Env.hctx Γ Ω) ∅ w τ) :
    HasType D Δ (Env.hctx (Γ.substLifetimes σ) (Ω.substLifetimes σ)) ∅ (w.substLifetimes σ)
      (τ.substLifetimes σ) := by
  have hs := HasType.renameLifetimes σ h
  rw [Finset.image_empty] at hs
  refine HasType.mono (Env.hctx_substLifetimes_le σ Γ Ω fun c _ _ hnh hm => ?_) hs
  rw [(Env.hidden_anchors_substLifetimes σ Ω).1] at hm
  obtain ⟨η, hη, hσ⟩ := List.mem_map.mp hm
  exact hnh (σ.injective hσ ▸ hη)

/-- `HasType.rename` for a permutation fixing `lifetimes(Γ)` (the reveal normalization of
    `reveal_normalize`): the context `Γ` is unchanged. -/
theorem HasType.rename_fixing {Δ : TyVarCtx} (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    (hfix : ∀ a ∈ Γ.lifetimes, σ a = a) {w : Value} {τ : BC.Ty}
    (h : HasType D Δ (Env.hctx Γ Ω) ∅ w τ) :
    HasType D Δ (Env.hctx Γ (Ω.substLifetimes σ)) ∅ (w.substLifetimes σ) (τ.substLifetimes σ) := by
  have h' := HasType.rename σ h
  rwa [BC.LftCtx.substLifetimes_eq_self σ hfix] at h'

/-- `frozen ∪ frz` along a permutation. -/
theorem Env.mem_frozen_frz_rename (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    {α : Lifetime} (h : α ∈ Γ.frozen ∪ Env.frz Γ Ω) :
    σ α ∈ (Γ.substLifetimes σ).frozen ∪ Env.frz (Γ.substLifetimes σ) (Ω.substLifetimes σ) := by
  rw [Env.frz_rename]
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem σ h)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ h)

/-- The outer-frame conclusion (form, or frozen escape) of one subject is equivariant along a
    permutation (`DeadFormsOuter.rename`, per subject). -/
theorem Env.outerForm_rename {Δ : TyVarCtx} (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    {α₀ : Lifetime} {w : Value} {τ_p : BC.Ty}
    (h : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω) :
    HasType D Δ (Env.hctx (Γ.substLifetimes σ) (Ω.substLifetimes σ)) ∅ (w.substLifetimes σ)
        (τ_p.substLifetimes σ) ∨
      σ α₀ ∈ (Γ.substLifetimes σ).frozen ∪
        Env.frz (Γ.substLifetimes σ) (Ω.substLifetimes σ) :=
  h.imp (HasType.rename σ) (Env.mem_frozen_frz_rename σ)

/-! ### 3. PMB-Kill read-back -/

/-- A subtyped value sequence only carries mutable borrows of its source (same loan, initial
    lifetime and initial promise). -/
theorem subtypedValSequence.mutBorrowInitOrigin {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} :
    ∀ {Λ : Finset LoanId} {v v_f : Value} {τs : List BC.Ty},
      subtypedValSequence D Δ Γ Α Λ v τs v_f → v.MutBorrowInitOrigin v_f
  | _, _, _, [], h => by
      subst h
      exact MutBorrowInitOrigin.refl _
  | _, _, _, _ :: _, h => by
      obtain ⟨_, hsub, -, -, hrest⟩ := h
      exact MutBorrowInitOrigin.trans hsub.mutBorrowInitOrigin
        (subtypedValSequence.mutBorrowInitOrigin hrest)

/-- **`Env.pmbKill_read`.** In ReorgEnd-PinnedMutableBorrow-Kill, a mutable borrow read below the
    value written into the loan at `π_l` (bare or below its fake loan) was read before in the
    content `v_c` of the killed pinned borrow, at `π_b ++ deref :: P₀`, with the same loan, initial
    lifetime and initial promise. Read-path bookkeeping only (dead or live view). -/
theorem Env.pmbKill_read {Δ : TyVarCtx} {Γ : LftCtx} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {ℓ_b : LoanId} {α_b : Lifetime} {β : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Ty} {v_c v_f : Value} {τs : List BC.Ty} {vis_l : Bool}
    {α'_l : Option Lifetime}
    (hpmb : EnvRead Ω π_b (.pinnedMutBorrow ℓ_b α_b β σ_p_0 σ_p σ_c v_c))
    (hseq : subtypedValSequence D Δ Γ Α_l Λ v_c τs v_f)
    (hw : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω' ⟨π_l.pos, π_l.projs ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ (P₀ : PathElems) (α₁ : Option Lifetime) (τ₁ : BC.Ty) (w₁ : Value),
      Read v_c P₀ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₁) ∧
      EnvRead Ω ⟨π_b.pos, π_b.projs ++ PathElem.deref :: P₀⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₁) := by
  have hw' : EnvWrite Ω₁ ⟨π_l.pos, π_l.projs⟩ (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' :=
    hw
  have hrv := (EnvWrite.read_append hw').mp hr
  have hrf : ∃ Q, Read v_f Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases vis_l with
    | false => exact ⟨P, by simpa using hrv⟩
    | true =>
        simp only [if_true] at hrv
        cases P with
        | nil => cases Read.det hrv (.base rfl rfl)
        | cons e Q =>
            obtain ⟨c, hc, hcQ⟩ := Read.cons_iff.mp hrv
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact ⟨Q, hcQ⟩
            | _ => simp [Value.childAt] at hc
  obtain ⟨Q, hQ⟩ := hrf
  obtain ⟨P₀, α₁, τ₁, w₁, hP₀⟩ :=
    subtypedValSequence.mutBorrowInitOrigin hseq Q ℓ α₀ α τ_p_0 τ_p w hQ
  have hb : EnvRead Ω ⟨π_b.pos, π_b.projs⟩ (.pinnedMutBorrow ℓ_b α_b β σ_p_0 σ_p σ_c v_c) := hpmb
  exact ⟨P₀, α₁, τ₁, w₁, hP₀, EnvRead.append hb (.pinnedMutBorrow rfl rfl hP₀)⟩

end BorrowCheck.LLBCA

end

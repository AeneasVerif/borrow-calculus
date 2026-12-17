module

public import BorrowCheck.BL.Spec.NomVariance
public import BorrowCheck.BL.Spec.FnServeOpen
public import BorrowCheck.BL.Spec.FnLeHead

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The fields of `EndLftLaws` proved as stated, for all types. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A : Type} {W : Type} [Worlds W A] {ι : Interp A} {w : W}

/-- The two sides of an ending have one shape: read at the interpretation without type arguments. -/
theorem EndLftSem.shape_eq {Γ : LftCtx} {τ τ' : Ty} (h : EndLftSem W A Γ τ τ') (hm : Models ι.lft Γ w) :
    τ.shape = τ'.shape := by
  have := layout_eq_of_le (h ⟨ι.lft, (Interp.ofLft ι.lft).args, ι.sym⟩ w (fun a => .inr fun h => h a .var)
    (fun a h => absurd .var (h a)) hm).1
  rw [layout_shareIn, layout_shareIn] at this
  have e := Layout.ofShape_injective this
  simpa [Interp.shapeOf, Interp.ofLft, shapeSubst_var] using e

theorem endLft_fnPtr {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) : ∀ {Γ : LftCtx} {Γ' : LftCtx} {v v' τ τ' τ'' : Ty} {n : Nat} {C C' : List LftVarConstraint} {C_o : List LftOptConstraint} {τs τs' τs'' : List Ty} {βs : List Lifetime}, v = .fnPtr n C τs τ → v' = .fnPtr n C' τs' τ' → Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) → Γ' = Γ.addLives βs → (hlen : τs.length = τs'.length) → (hlen' : τs'.length = τs''.length) → /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(βs, τ''_k)` is split in two premises: Lean does not accept the judgement nested inside a conjunction -/ (∀ k (hk : k < τs.length), EndLftSem W A Γ' (τs[k].open (βs.map some)) τs''[k]) → (∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) → EndLftSem W A Γ' (τ.open (βs.map some)) τ'' → τ' = τ''.close βs → LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar → C' = LftOptConstraint.close βs (endConstraints Γ' C_o) → Ty.EndLifetimes D Γ v v' → (∃ Δ : TyVarCtx, Δ.names.Finite ∧ v.WellFormed D Δ) → EndLftSem W A Γ v v' := by
  rintro Γ Γ' v v' τ τ' τ'' n C C' C_o τs τs' τs'' βs e₀ e₁ - - - - - - - - - - hend ⟨Δ, hfin, hw⟩ ι w hr hco hm
  subst e₀ e₁
  have hb := EndCollapse.subtype_fnPtr hD (Δ := Δ) (endCollapse_id Γ) hw.toL hw.closed hend ∅ .fnptr
  rw [Ty.substLifetimes_id] at hb
  have hwe := hend.wf_fwd hD hw
  exact ⟨fnNode_le hD hb.2 hw ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ hfin hr hm w le_rfl,
    fnNode_le hD hb.1 hwe ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ hfin hr hm w le_rfl⟩

variable {D : DeclCtx}

end BorrowCheck.BL.Sound

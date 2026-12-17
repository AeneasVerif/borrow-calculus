module

public import BorrowCheck.BL.Spec.HerBudgetReduce

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The soundness of BC's type layer at the owner's order `LeHf` (`frozen-mode-on-paper.md` §3.1), as corollaries of
    the budgeted development at `LeHf` (route R2). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Meanings
variable {W A : Type} [Worlds W A]

/-- `Forgets` with `DroppableH`. -/
def ForgetsHf (Δ : TyVarCtx) (T : TyArgs A) (w : W) : Prop :=
  (∀ a, TyVarForget Δ a → (T.ty a).DroppableH w) ∧ Δ.names.Finite ∧ ReadsOn T

variable (W A)

def ForgSemHf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
    (shareIn ι τ).FundedH w ∧ (inside = false → ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → (shareIn ι τ).DroppableH v)

def SubOrdHf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧ (m ≠ .shared →
      LeF LeHf w (shareIn ι τ) (shareIn ι τ') ∧ PayCl LeHf w (shareIn ι τ) (shareIn ι τ') ∧
      ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → v ⊩ shareIn ι τ ≤ₕ shareIn ι τ')

end Meanings

section Sound
variable {W A : Type} [Worlds W A] [Kill W A] {D : DeclCtx} {Δ : TyVarCtx}

theorem subtype_soundHf [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') (hw : τ.WellFormed D Δ) : SubOrdHf W A Δ Γ Α m τ τ' := by
  intro ι w hf _ hm
  have hfin := hf.2.1
  have hc : ∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a) := fun a ha => .actual (hf.1 a ha)
  refine ⟨subtype_subR (W := W) (A := A) hD hfin h hw ι w hf.2.2 hm, fun h0 => ?_⟩
  have S := fun k => subGH_all (W := W) hD k hfin h h0 hw ι w (argsH_of_certH hD hc hfin hf.2.2) hm
  refine ⟨subPairF_leF hD ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, hfin, hf.2.2, hc, hm, le_rfl, rfl, rfl⟩,
    PayCl.of_paysN fun v hv k => ((S k).2.1 k le_rfl v hv).mono_rel fun x y g => (candOfH_le hD).1 v x y g,
    fun v hv hΑ => derivPairH_le hD (.inl ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, hfin, hf.2.2, hc, hm, hv, hΑ, rfl, rfl⟩)⟩

theorem forgettable_soundHf [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ) : ForgSemHf W A Δ Γ Α inside τ := by
  intro ι w hf _ hm
  have hfin := hf.2.1
  have hc : ∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a) := fun a ha => .actual (hf.1 a ha)
  have F := fun n => forgGH_all (W := W) hD n Δ hfin Γ Α inside τ h hw ι w (argsH_of_certH hD hc hfin hf.2.2) hm
  have fund : (shareIn ι τ).FundedH w := fun v hv π k C P hm' => by
    obtain ⟨n, hn⟩ := Share.DueP.exists_duePN hm'
    exact (candOfH_le hD).1 v C P ((F n).1 v hv _ (Share.DuePN.toDueN hn))
  exact ⟨fund, fun hi v hv hΑ => Share.droppableH_iff.2 fun u hu =>
    ⟨(F 0).2 hi u (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ), fund u (hv.trans hu)⟩⟩

end Sound

end BorrowCheck.BL.Sound

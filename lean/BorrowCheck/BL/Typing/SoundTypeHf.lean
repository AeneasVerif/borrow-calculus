module

public import BorrowCheck.BL.Sem.World
public import BorrowCheck.BL.Spec.HerSoundEndLft
public import BorrowCheck.BL.Spec.FnCodesOk
public import BorrowCheck.BL.Spec.ArgsSettleH

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `TypeSound` at the owner's order `LeHf` (`hereditary-order-on-paper.md` §4.1). -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC Sound

/-- `TypeSound` with `LeHf`, `DroppableH`, `FundedH`, `SettlesLiveH`, `ArgsAliveHf`, `Fold`, and the premise `ForgetsHf`. -/
structure TypeSoundHf (D : DeclCtx) [AdtsDecls D] : Prop where
  subtype : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}, Subtype D Δ Γ ∅ τ τ' → τ.WellFormed D Δ →
    ∀ (ι : Interp CAtom) (w : World), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
      w ⊩ shareIn ι τ ≤ₕ shareIn ι τ'
  forget : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}, Forgettable D Δ Γ ∅ false τ → τ.WellFormed D Δ →
    ∀ (ι : Interp CAtom) (w : World), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
      (shareIn ι τ).DroppableH w
  forgetIn : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}, Forgettable D Δ Γ ∅ true τ → τ.WellFormed D Δ →
    ∀ (ι : Interp CAtom) (w : World), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
      (shareIn ι τ).FundedH w
  endable : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}, Ty.Endable D Δ Γ τ → τ.WellFormed D Δ →
    ∀ (ι : Interp CAtom) (w : World), ForgetsHf Δ ι.args w → CodesOk ι w → ArgsAliveHf World CAtom ι.args w →
      Models ι.lft Γ w → (∀ α, Worlds.dead w (ι.lft α) → LftDead Γ α) → (shareIn ι τ).SettlesLiveH w
  endLft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}, Ty.EndLifetimes D Γ τ τ' → Δ.names.Finite → τ.WellFormed D Δ →
    ∀ (ι : Interp CAtom) (w : World), ReadsOn ι.args → CodesOk ι w → Models ι.lft Γ w →
      w ⊩ shareIn ι τ ≤ₕ shareIn ι τ' ∧ w ⊩ shareIn ι τ' ≤ₕ shareIn ι τ
  fold : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {γs : List Lifetime} {τ τ' : Ty},
    Fold D Δ Γ γs τ τ' → τ.WellFormed D Δ → τ'.WellFormed D Δ →
    ∀ (ι : Interp CAtom) (w : World), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
      if γs = [] then w ⊩ shareIn ι τ ≤ₕ shareIn ι τ'
      else w ⊩ .ex (γs.map (ι.lft ∘ some)) (shareIn ι τ) ≤ₕ shareIn ι τ'

variable {D : DeclCtx} [AdtsDecls D]

theorem typeSoundHf (hD : D.WellFormed) : TypeSoundHf D where
  subtype h hw ι w ha hco hm := ((subtype_soundHf hD h hw ι w ha hco hm).2 (by decide)).2.2 w le_rfl (by simp)
  forget h hw ι w ha hco hm := (forgettable_soundHf hD h hw ι w ha hco hm).2 rfl w le_rfl (by simp)
  forgetIn h hw ι w ha hco hm := (forgettable_soundHf hD h hw ι w ha hco hm).1
  endable h hw := endable_soundHf hD h hw
  endLft h hfin hw := endLft_soundHf hD hfin h hw
  fold h hw₀ hw₁ := fold_cons hD h hw₀ hw₁

theorem TypeSoundHf.fold_sound (ts : TypeSoundHf D) {Δ : TyVarCtx} {Γ : LftCtx} {γs : List Lifetime} {τ τ' : Ty}
    (hf : Fold D Δ Γ γs τ τ') (hw₀ : τ.WellFormed D Δ) (hw₁ : τ'.WellFormed D Δ)
    (ι : Interp CAtom) (w : World) (ha : ForgetsHf Δ ι.args w) (hco : CodesOk ι w) (hm : Models ι.lft Γ w) :
    if γs = [] then w ⊩ shareIn ι τ ≤ₕ shareIn ι τ'
    else w ⊩ .ex (γs.map (ι.lft ∘ some)) (shareIn ι τ) ≤ₕ shareIn ι τ' :=
  ts.fold hf hw₀ hw₁ ι w ha hco hm

theorem TypeSoundHf.fold_nil (ts : TypeSoundHf D) {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (hf : Fold D Δ Γ [] τ τ') (hw₀ : τ.WellFormed D Δ) (hw₁ : τ'.WellFormed D Δ)
    (ι : Interp CAtom) (w : World) (ha : ForgetsHf Δ ι.args w) (hco : CodesOk ι w) (hm : Models ι.lft Γ w) :
    w ⊩ shareIn ι τ ≤ₕ shareIn ι τ' := by
  simpa using ts.fold hf hw₀ hw₁ ι w ha hco hm

theorem TypeSoundHf.fold_ne_nil (ts : TypeSoundHf D) {Δ : TyVarCtx} {Γ : LftCtx} {γs : List Lifetime} {τ τ' : Ty}
    (hne : γs ≠ []) (hf : Fold D Δ Γ γs τ τ') (hw₀ : τ.WellFormed D Δ) (hw₁ : τ'.WellFormed D Δ)
    (ι : Interp CAtom) (w : World) (ha : ForgetsHf Δ ι.args w) (hco : CodesOk ι w) (hm : Models ι.lft Γ w) :
    w ⊩ .ex (γs.map (ι.lft ∘ some)) (shareIn ι τ) ≤ₕ shareIn ι τ' := by
  simpa [hne] using ts.fold hf hw₀ hw₁ ι w ha hco hm

/-- Re-export of `Sound.replaceAt_of_noBorrowLoanPath` at `CAtom`. -/
theorem replaceAt_of_noBorrowLoanPath (ι : Interp CAtom) {τ τ' υ υ' : Ty} {Pi : PathElems}
    (hp : NoBorrowLoanPath τ Pi) (hr : Ty.Read τ Pi υ) (hw : Ty.Write τ Pi υ' τ')
    (hsh : υ.shape = υ'.shape) :
    ∃ p : SharePath, Share.ReplaceAt (shareIn ι υ) (shareIn ι υ') p (shareIn ι τ) (shareIn ι τ') :=
  Sound.replaceAt_of_noBorrowLoanPath ι hp hr hw hsh

/-! Toward `TypeSound`: every conclusion weakens, and `endLft` transfers whole; the other four fields ask
    `ForgetsHf` (and `endable` also `ArgsAliveHf`), which `Forgets` (`ArgsAlive`) does not give. -/

end BorrowCheck.BL

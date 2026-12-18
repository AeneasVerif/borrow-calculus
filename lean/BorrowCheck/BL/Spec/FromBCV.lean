module

public import BorrowCheck.BL.Spec.Interp
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.FnCode
public import BorrowCheck.BL.Spec.Pay

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Facts about shares over an interpretation `ι`: atoms, pins, symbolic leaves, and the readings of type arguments. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead)

variable [Adts]

/-! ### Shares of the interpretation -/

section Shares
variable {W A : Type} [Worlds W A] {w : W} {ι : Interp A}

theorem Share.Over.pinOf {K B : Type} {P : A → Prop} {σ : Share A K B} (h : σ.Over P) :
    σ.pinOf = Option.none := by
  cases h <;> rfl

theorem pinOf_symLeaf (c : Literal.Val) (l : Literal.Ty) : (symLeaf c l : Share A BCLeaf Shape).pinOf = Option.none := by
  unfold symLeaf; split <;> rfl

theorem pinOf_shareIn (ι : Interp A) (τ : Ty) : (shareIn ι τ).pinOf = Option.none := by
  cases τ with
  | ifThenElse s τ₀ τ₁ =>
    rw [shareIn_ifThenElse]
    split
    · split
      · exact pinOf_shareIn ι τ₀
      · exact pinOf_shareIn ι τ₁
    · rfl
  | var a => exact (ι.args.ty_over a).pinOf
  | symbolic _ _ => exact pinOf_symLeaf _ _
  | resLoan _ _ τ_c _ τ_f =>
    by_cases h : τ_c.shape = τ_f.shape
    · rw [shareIn_resLoan h]; rfl
    · rw [shareIn_resLoan_ne h]; exact Share.pinOf_absurdOf _
  | lit _ | tuple _ | box _ | mutLoan _ _ | mutBorrow _ _ _ | resBorrow _ _ _ _ | shrLoan _ _
  | shrBorrow _ _ | bot _ | cons _ _ _ _ | variants _ _ _ | fnPtr _ _ _ _ | adt _ _ _ => rfl

theorem absurd_le {K B : Type} [Leaf K B] [LeafLe W K] {b : B} {τ : Share A K B} (h : τ.layout = .base b) :
    w ⊩ .variant b [] ≤ τ :=
  le_iff.2 fun v _ => ⟨by rw [Share.hd_variant_nil, Head.absurd_match, Share.layout_hd, h],
    .inr (by simp only [Share.hdR, Head.MatchS]; rw [Share.layout_hdR, h]), by simp⟩

theorem symLeaf_le_val (c : Literal.Val) (l : Literal.Ty) : w ⊩ (symLeaf c l : Share A BCLeaf Shape) ≤ .val (.lit l) := by
  unfold symLeaf
  split
  · rename_i h
    refine val_le_val_iff.2 ?_
    rcases h with h | h
    · exact .inr ⟨c, rfl, h.symm⟩
    · exact .inl h
  · exact absurd_le (by simp [Leaf.lay, Ty.shape, Layout.ofShape])

theorem symLeaf_mono (c : Literal.Val) {l l' : Literal.Ty} (hl : LeafLe.le w (BCLeaf.lit l) (.lit l')) :
    w ⊩ (symLeaf c l : Share A BCLeaf Shape) ≤ symLeaf c l' := by
  have hs : l.shape = l'.shape := by
    have := LeafLe.lay_eq hl
    simpa [Leaf.lay, FromBC.layoutOf, Ty.shape, Layout.ofShape] using this
  by_cases h : c.ty = l ∨ Literal.Ty.val c = l
  · have h' : c.ty = l' ∨ Literal.Ty.val c = l' := by
      rcases (lit_le_iff.1 hl) with rfl | ⟨c', rfl, rfl⟩
      · exact h
      · rcases h with h | h
        · cases c <;> cases h
        · cases h; exact .inl rfl
    unfold symLeaf; rw [ite_eq_left h, ite_eq_left h']; exact le_refl _ _
  · rw [show (symLeaf c l : Share A BCLeaf Shape) = .variant (.lit l.shape) [] from ite_eq_right h]
    exact absurd_le (by rw [layout_symLeaf, hs])

theorem droppable_symLeaf (c : Literal.Val) (l : Literal.Ty) :
    (symLeaf c l : Share A BCLeaf Shape).Droppable w := by
  unfold symLeaf; split <;> simp

end Shares

/-! ### Soundness -/

section Sound
variable {W A : Type} [Worlds W A] {ι : Interp A} {w : W}

/-- `R`, named by `ρ`, reads the variable `a` of `T`: a closed well-formed type without conditional outside its
    annotations, of the variable's code and shape, whose slots are named onto the code's atoms. -/
def TyArgs.Reads (T : TyArgs A) (a : String) (R : Ty)
    (ρ : Option Lifetime → A) : Prop :=
  R.WellFormed Adts.decls TyVarCtx.empty ∧ R.ReadsCode (T.codeSk a) (T.shp a) ∧ R.slots.map ρ = T.codeAtoms a

/-- §71: every type variable either has a reading or a shape that is not closed. -/
def ReadsOn (T : TyArgs A) : Prop :=
  ∀ a, (∃ (R : Ty) (ρ : Option Lifetime → A), T.Reads a R ρ) ∨ ¬ (T.shp a).Closed

/-- The type variables that may be forgotten are droppable, and the variables of `Δ` are read (§71, §73). -/
def Forgets (Δ : TyVarCtx) (T : TyArgs A) (w : W) : Prop :=
  (∀ a, TyVarForget Δ a → (T.ty a).Droppable w) ∧ Δ.names.Finite ∧ ReadsOn T

/-- The type arguments settle on live existentials (a declared type in them may carry the dead atom of `∅`). -/
def ArgsAlive (T : TyArgs A) (w : W) : Prop := ∀ a, (T.ty a).SettlesLive w

theorem shapeOf_eq {τ τ' : Ty} (h : τ.shape = τ'.shape) : ι.shapeOf τ = ι.shapeOf τ' := by
  simp [Interp.shapeOf, h]

theorem layoutOf_eq {τ τ' : Ty} (h : τ.shape = τ'.shape) : ι.layoutOf τ = ι.layoutOf τ' := by
  simp [Interp.layoutOf, shapeOf_eq h]

theorem shareIn_ite_eq {s : SymbolicId} {τ₀ τ₁ : Ty} (he : τ₀.shape = τ₁.shape) :
    shareIn ι (.ifThenElse s τ₀ τ₁) = if ι.sym s .bool = .bool true then shareIn ι τ₀ else shareIn ι τ₁ := by
  rw [shareIn_ifThenElse, ite_eq_left he]

end Sound

end BorrowCheck.BL

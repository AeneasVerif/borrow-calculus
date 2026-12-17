import BorrowCheck.BL.Spec.SoundForgAdt
import BorrowCheck.BL.Spec.UptoHeads
import BorrowCheck.BL.Spec.ForgBudgetReduce
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed

/-! The knot of `Forgettable-Adt`: `T<'a> { f : &'a mut (⊥(T<'a>) | T<'a>) }` is accepted by BC and is droppable only because the order is a greatest fixed point: the only due of `T<'a>` is the
    pair `(T<'a>, ⊥)` itself, closed by `Le.coind_upto`. -/

crate BorrowCheck.BL.KnotForg.K begin
  struct T<='a> { f: &'a mut (⊥(T<'a>) | T<'a>) }
end

set_option linter.unusedSimpArgs false

namespace BorrowCheck.BL.KnotForg

open BorrowCheck.BC BorrowCheck.BL.FromBC Share

abbrev D : DeclCtx := K.decls

theorem wellFormed : D.WellFormed := by bc_wf

@[instance_reducible]
def adts : Adts := Adts.ofDeclsNom D

attribute [local instance] adts

theorem decl_eq (T : String) : Adts.decl T = D.types.find? (·.name = T) := rfl

variable {W A : Type} [Worlds W A]

def lay : Layout Shape := .base (.adt "T" [])

def t (a₀ a : A) : Share A BCLeaf Shape := .nom (.adt "T" []) (.args []) [a₀, a] []

def cell (a₀ a : A) : Share A BCLeaf Shape :=
  .ptr (.mutBorrow (.adt "T" []) (.adt "T" [])) (.life (.edit (t a₀ a) (.empty lay)) a (.none lay))

theorem unfold_t (a₀ a : A) :
    Leaf.unfold (K := BCLeaf) (Shape.adt "T" []) (.args []) [a₀, a] ([] : List (Share A BCLeaf Shape)) = [(0, [cell a₀ a])] := by
  show nomUnfold _ _ _ _ = _
  simp (config := { decide := true }) [nomUnfold, decl_eq, D, K.decls, K.Ty.T, declAlts, Constructor.types, shareR,
    shareRs_eq, Ty.shape, shapeSubst, declLft, declShp, declTy, TypeDecl.tyIdx, TypeDecl.lftIdx, LftVar.toFree?,
    Layout.ofShape, cell, t, lay]

def inner (a₀ a : A) : Share A BCLeaf Shape := .life (.edit (t a₀ a) (.empty lay)) a (.none lay)

theorem due_t {d : A → Bool} {a₀ a : A} {σ : Share A BCLeaf Shape} {o : Share A BCLeaf Shape × Share A BCLeaf Shape}
    (h : σ.Due d o) (hσ : σ = t a₀ a ∨ σ = cell a₀ a ∨ σ = inner a₀ a ∨ σ = .none lay) :
    o = (t a₀ a, .empty lay) := by
  induction h with
  | tuple _ _ _ => rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
  | variant _ _ _ _ => rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
  | ptr _ ih =>
    rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
    obtain ⟨-, rfl⟩ := h
    exact ih (.inr (.inr (.inl rfl)))
  | pin _ _ => rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
  | cont _ ih =>
    rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ih (.inr (.inr (.inr rfl)))
  | here _ => rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h; obtain ⟨⟨rfl, rfl⟩, -⟩ := h; rfl
  | hereTop _ hn => rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h; obtain ⟨-, -, rfl⟩ := h; simp at hn
  | content _ ih =>
    rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    exact ih (.inl rfl)
  | nom ha hm _ ih =>
    rcases hσ with h | h | h | h <;> simp [t, cell, inner] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [unfold_t] at ha
    simp at ha; subst ha
    simp at hm; subst hm
    exact ih (.inr (.inl rfl))

theorem dues_t {d : A → Bool} {a₀ a : A} {o : Share A BCLeaf Shape × Share A BCLeaf Shape}
    (h : o ∈ (t a₀ a).dues d) : o = (t a₀ a, .empty lay) :=
  due_t h (.inl rfl)

/-- The knot: `T<'a>` is below `⊥(T<'a>)` in every world, although its only due is this very pair. -/
theorem t_le_empty (a₀ a : A) (w : W) : w ⊩ t a₀ a ≤ .empty lay := by
  refine Le.coind_upto (fun _ σ τ => σ = t a₀ a ∧ τ = .empty lay) ?_ ⟨rfl, rfl⟩
  rintro w σ τ ⟨rfl, rfl⟩ v hv
  refine ⟨?_, ?_, fun o ho => ?_⟩
  · simp only [t]; rw [Share.hd_nom, unfold_t]
    simp only [Share.hd, Head.match_empty, Head.layout, lay, and_true]
    rintro ⟨x, hx, σ, hσ, g⟩
    simp at hx; subst hx; simp at hσ; subst hσ
    cases g
  · simp only [t]; rw [Share.hdR_nom, unfold_t]
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨g, o⟩ := o
    obtain rfl := dues_t (Share.mem_dues_of_duesG ho)
    exact .base (Relation.TransGen.single (.inl ⟨v, le_rfl, rfl, rfl⟩))

/-- The same knot in two passes (`Le.coind_upto₂`): heads, then the one due. -/
theorem t_le_empty₂ (a₀ a : A) (w : W) : w ⊩ t a₀ a ≤ .empty lay := by
  refine Le.coind_upto₂ (fun _ σ τ => σ = t a₀ a ∧ τ = .empty lay) ?_ ?_ ⟨rfl, rfl⟩
  · rintro w σ τ ⟨rfl, rfl⟩ v hv
    refine ⟨?_, ?_⟩
    · simp only [t]; rw [Share.hd_nom, unfold_t]
      simp only [Share.hd, Head.match_empty, Head.layout, lay, and_true]
      rintro ⟨x, hx, σ, hσ, g⟩
      simp at hx; subst hx; simp at hσ; subst hσ
      cases g
    · simp only [t]; rw [Share.hdR_nom, unfold_t]
      exact .inl ⟨rfl, rfl⟩
  · rintro - w σ τ ⟨rfl, rfl⟩ v hv ⟨g, o⟩ ho
    obtain rfl := dues_t (Share.mem_dues_of_duesG ho)
    exact .base (Relation.TransGen.single (.inl ⟨v, le_rfl, rfl, rfl⟩))

theorem t_droppable (a₀ a : A) (w : W) : (t a₀ a).Droppable w := t_le_empty a₀ a w

/-- The declared type `T<'a>`, read at any interpretation, is droppable in every world. -/
theorem shareIn_T_droppable (ι : Interp A) (w : W) :
    (shareIn ι (.adt "T" [some (.free ⟨"a"⟩)] [])).Droppable w :=
  t_droppable (ι.lft none) (ι.lft (some ⟨"a"⟩)) w

/-- The knot as an instance of the general theorem (`forg_adt_of_budget`): `T<'a>` read at any interpretation
    modelling any lifetime context is droppable, with nothing asked beyond `D.WellFormed`. -/
theorem shareIn_T_droppable_general [Kill W A] {Δ : TyVarCtx} {Γ : LftCtx} (ι : Interp A) (w : W)
    (ha : Forgets Δ ι.args w) (hco : CodesOk ι w) (hm : Models ι.lft Γ w)
    (hw : (Ty.adt "T" [some (.free ⟨"a"⟩)] []).WellFormed D Δ) :
    (shareIn ι (.adt "T" [some (.free ⟨"a"⟩)] [])).Droppable w := by
  haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
  have hd : D.HasTypeDecl "T" K.Ty.T := by
    simp (config := { decide := true }) [DeclCtx.HasTypeDecl, D, K.decls]
  exact ((Sound.forg_adt_of_budget (W := W) (A := A) wellFormed (Δ := Δ) (Γ := Γ) (Α := ∅) (inside := false)
    (αs := [some ⟨"a"⟩]) (τs := []) rfl hw hd (by simp [K.Ty.T]) (by simp [K.Ty.T])
    ⟨K.Ty.T, hd, by simp [K.Ty.T]⟩ (fun j hj => by simp at hj)) ι w ha hco hm).2 rfl w le_rfl (by simp)

end BorrowCheck.BL.KnotForg

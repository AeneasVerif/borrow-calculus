module

public import BorrowCheck.BC.Proofs.DeadRightAlongF
public import BorrowCheck.BC.Proofs.DeadRightReplace

@[expose] public section

namespace BorrowCheck.BC

/-! # Subtype-Bot and `⊥`-replacement below a Dead-Right crossing (proof lemmas)

`reports/bc3-inv-deadright.md` §3 Phase B WP1 (#17, #18). The WRAP consumers of
`SubtypeTF.at_bot_alpha_or_deadRight` / `SubtypeTF.replaceBot_or_deadRight` meet the
`SubtypeTF.DeadRightAlong` outcome: a mutable borrow crossed by the path is related to the target
only by Subtype-MutableBorrow-Dead-Right.

* `SubtypeTF.at_bot_mutBorrow_wrp`: at a **mutable-borrow** node `u`, Subtype-Bot still holds
  at the tracked index: `u` is forgettable (`Forgettable-MutableBorrow`'s premises ignore
  `inside`, below the forgettable crossing, `SubtypeTF.at_bot_mutBorrow_drr`), and compatible
  with `A` when the target's path below the crossing crosses no constructor value
  (`Ty.NoConsAlong`: then the shapes descend, `Ty.StructAt.shape_eq_wrp`). The other outcome
  (a constructor value of the target below the crossing, whose constructor index may differ from
  the source's: the fields are then unrelated) is returned to the caller.
* `SubtypeTF.replaceBot_wrp`: replacing a node by `⊥ τ_b` at the target's `⊥ A` keeps the
  subtyping, given the crossing fact `Ty.BotPromisesAlong` whenever a Dead-Right crossing occurs
  (upstream's `SubtypeTF.replaceBot_pre`). -/

/-- Proof-only: the structural path `R` of `τ` crosses no constructor value. -/
def Ty.NoConsAlong (τ : Ty) (R : PathElems) : Prop :=
  ∀ (R₁ : PathElems) (k : Nat) (R₂ : PathElems) (T : String) (n : Nat) (τs υs : List Ty),
    R = R₁ ++ .field k :: R₂ → Ty.StructAt τ R₁ (.cons T n τs υs) → False

/-- **Shapes descend along a common structural path** that crosses no constructor value of the
    second type: boxes, tuples and mutable-borrow currents keep their components' shapes
    (`Ty.shape`); a constructor value of the first type cannot face a tuple of the second. -/
theorem Ty.StructAt.shape_eq_wrp :
    ∀ {τ R v}, Ty.StructAt τ R v → Ty.NoConsAlong τ R →
      ∀ {σ u}, Ty.StructAt σ R u → σ.shape = τ.shape → u.shape = v.shape := by
  intro τ R v hτ
  induction hτ with
  | nil =>
      intro _ σ u hσ hs
      cases hσ
      exact hs
  | box _ ih =>
      intro hnc σ u hσ hs
      cases hσ with
      | box hσ' =>
          simp only [Ty.shape, Shape.box.injEq] at hs
          exact ih (fun R₁ k R₂ T n τs υs hR h =>
            hnc (.deref :: R₁) k R₂ T n τs υs (by rw [hR]; rfl) (.box h)) hσ' hs
      | mutBorrow _ => simp [Ty.shape] at hs
  | @tuple τs i τ₀ _ _ hget _ ih =>
      intro hnc σ u hσ hs
      cases hσ with
      | @tuple σs _ σ₀ _ _ hget' hσ' =>
          simp only [Ty.shape, Shape.tuple.injEq] at hs
          have h₁ : (σs.map Ty.shape)[i]? = (τs.map Ty.shape)[i]? := by rw [hs]
          simp only [List.getElem?_map, hget, hget', Option.map_some, Option.some.injEq] at h₁
          exact ih (fun R₁ k R₂ T n τs₁ υs hR h =>
            hnc (.field i :: R₁) k R₂ T n τs₁ υs (by rw [hR]; rfl) (.tuple hget h)) hσ' h₁
      | cons _ _ => simp [Ty.shape] at hs
  | cons _ _ _ =>
      intro hnc
      exact (hnc [] _ _ _ _ _ _ rfl .nil).elim
  | mutBorrow _ ih =>
      intro hnc σ u hσ hs
      cases hσ with
      | box _ => simp [Ty.shape] at hs
      | mutBorrow hσ' =>
          simp only [Ty.shape, Shape.mutBorrow.injEq] at hs
          exact ih (fun R₁ k R₂ T n τs υs hR h =>
            hnc (.deref :: R₁) k R₂ T n τs υs (by rw [hR]; rfl) (.mutBorrow h)) hσ' hs.2

/-- **Subtype-Bot at a mutable-borrow node of the source, at the target's `⊥ A`** (#17 for a
    mutable-borrow node): the congruence outcome of `SubtypeTF.at_bot_alpha_or_deadRight`, or a
    first Dead-Right crossing above the node (`SubtypeTF.DeadRightAlong.toF`), whose
    forgettability descends to the node (`SubtypeTF.at_bot_mutBorrow_drr`) and whose
    compatibility gives `A ~ u` when the target's path below the crossing crosses no constructor
    value (`Ty.StructAt.shape_eq_wrp`). Otherwise the second outcome: a Dead-Right crossing above
    the node, below which the target reads a constructor value. -/
theorem SubtypeTF.at_bot_mutBorrow_wrp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {Α : LftSet} {σ τ p c A : Ty} {b : Option Lifetime} {Q : PathElems}
    (hσ : Ty.StructAt σ Q (.mutBorrow b p c)) (hwf : σ.WellFormed D Δ)
    (hwfτ : τ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ) (hτ : Ty.StructAt τ Q (.bot A)) :
    SubtypeTF D Δ Γ (Ty.alphaS Γ Α σ Q) (.mutBorrow b p c) (.bot A) ∨
      (SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q ∧
        ∃ (Q₁ Q₂ : PathElems) (β : Option Lifetime) (τ'_p τ'_c : Ty),
          Q = Q₁ ++ .deref :: Q₂ ∧ Ty.StructAt τ Q₁ (.mutBorrow β τ'_p τ'_c) ∧
          ¬ Ty.NoConsAlong τ'_c Q₂) := by
  rcases SubtypeTF.at_bot_alpha_or_deadRight hσ hwf h hτ with hb | hdr
  · exact .inl hb
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, -, hf, hc⟩ := hdr.toF hwf h
  by_cases hnc : Ty.NoConsAlong τ'_c Q₂
  · obtain ⟨m, hm, hmu⟩ := Ty.StructAt.split_drr hσ
    cases hm.det hσ₁
    obtain ⟨m', hm', hmA⟩ := Ty.StructAt.split_drr hτ
    cases hm'.det hτ₁
    cases hmu with
    | mutBorrow hcu =>
    cases hmA with
    | mutBorrow hcA =>
    have hsh := hc.toShape
    simp only [Ty.shape, Shape.mutBorrow.injEq] at hsh
    have hu := Ty.StructAt.shape_eq_wrp hcA hnc hcu hsh.2
    have hwfA : A.WellFormed D Δ := Ty.WellFormed.bot_iff.mp (hτ.wellFormed hwfτ)
    have hwfu := hσ.wellFormed hwf
    have hcomp : Compat D A (.mutBorrow b p c) :=
      (Compat_iff_shape hwfA hwfu).mpr (by simpa only [Ty.shape] using hu.symm)
    exact .inl (SubtypeTF.at_bot_mutBorrow_drr hD hwf hσ₁ hf hσ hcomp hwfA)
  · exact .inr ⟨hdr, Q₁, Q₂, β, τ'_p, τ'_c, rfl, hτ₁, hnc⟩

/-- **Replacing a node by `⊥ τ_b` at the target's `⊥ A`** (#18): the congruence outcome of
    `SubtypeTF.replaceBot_or_deadRight`, or, at a Dead-Right crossing, upstream's
    `SubtypeTF.replaceBot_pre` from the crossing fact `Ty.BotPromisesAlong` (every mutable borrow
    crossed by the path has a `⊥` in its promise at a prefix of the rest), which the caller owes
    only when a Dead-Right crossing occurs (`hbp`). -/
theorem SubtypeTF.replaceBot_wrp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {Α : LftSet} {σ σ' τ u A τ_b : Ty} {P : PathElems}
    (hc : Compat D A (.bot τ_b)) (hcu : Compat D u τ_b)
    (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ') (hwfσ : σ.WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α σ τ) (hwf : τ.WellFormed D Δ) (hτ : Ty.StructAt τ P (.bot A))
    (hbp : SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P → Ty.BotPromisesAlong D τ_b σ P) :
    SubtypeTF D Δ Γ Α σ' τ := by
  rcases h.replaceBot_or_deadRight hc hrep rfl hwfσ hwf hτ with h' | hdr
  · exact h'
  · exact SubtypeTF.replaceBot_pre hD hcu hrep hwfσ (hbp hdr) h hwf
      ⟨P, [], A, by simp, hτ, fun _ => hc⟩

end BorrowCheck.BC

end

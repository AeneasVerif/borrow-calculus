module

public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.ForgetDescend

@[expose] public section

namespace BorrowCheck.BC

/-! # The first Dead-Right crossing of a structural path, with its premises (proof lemmas)

`reports/bc3-inv-deadright.md` §1.1 (kit K). The third outcome of `SubtypeTF.structPath_inv`
(`SubtypeTF.DeadRightAlong`) records a mutable borrow crossed by the path and related to the
target's only by Subtype-MutableBorrow-Dead-Right, but not that rule's premises. Since the
congruences above the crossing keep a trans-free derivation between the nodes at the tracked
index, the step at the crossing is Subtype-MutableBorrow-Dead-Right itself, whose premises are the
forgettability of the crossed source borrow and its compatibility with the target
(`SubtypeTF.DeadRightAlong.toF`). Everything structurally below the crossing is then read from
that forgettability, as below a `⊥` of the target: the kill-step form of every mutable borrow
(`SubtypeTF.DeadRightAlongF.form`, the full form for a dead view) and the forgettability of every
node (`SubtypeTF.DeadRightAlongF.forgettable`). No BC rule is changed. -/

/-- Proof-only: `SubtypeTF.DeadRightAlong` with the premises of the Subtype-MutableBorrow-Dead-Right
    step at the crossing (the source borrow is forgettable at the tracked index, and compatible
    with the target borrow). -/
def SubtypeTF.DeadRightAlongF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q : PathElems) : Prop :=
  ∃ (Q₁ Q₂ : PathElems) (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : Ty),
    Q = Q₁ ++ .deref :: Q₂ ∧ Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) ∧
    Ty.StructAt τ Q₁ (.mutBorrow β τ'_p τ'_c) ∧
    SubtypeTF.OnlyDeadRight D Δ Γ (Ty.alphaS Γ Α σ Q₁) α β τ_p τ_c τ'_p τ'_c ∧
    Forgettable D Δ Γ (Ty.alphaS Γ Α σ Q₁) false (.mutBorrow α τ_p τ_c) ∧
    Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)

namespace SubtypeTF.DeadRightAlongF

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}

/-- A structural read along `P₁ ++ P₂` passes through a node at `P₁`. -/
theorem structAt_split {σ u : Ty} :
    ∀ {P₁ P₂ : PathElems}, Ty.StructAt σ (P₁ ++ P₂) u →
      ∃ N, Ty.StructAt σ P₁ N ∧ Ty.StructAt N P₂ u := by
  intro P₁
  induction P₁ generalizing σ with
  | nil => exact fun h => ⟨σ, .nil, h⟩
  | cons e P₁ ih =>
      intro P₂ h
      cases h with
      | box h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .box h₁, h₂⟩
      | tuple hget h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .tuple hget h₁, h₂⟩
      | cons hget h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .cons hget h₁, h₂⟩
      | mutBorrow h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .mutBorrow h₁, h₂⟩

/-- At the crossing node itself: a trans-free subtyping between mutable borrows that is not
    Subtype-MutableBorrow (`SubtypeTF.OnlyDeadRight`) is Subtype-MutableBorrow-Dead-Right, whose
    premises give the forgettability of the source and its compatibility with the target. -/
theorem node {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}
    (hwf : (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c))
    (hodr : SubtypeTF.OnlyDeadRight D Δ Γ Α α β τ_p τ_c τ'_p τ'_c) :
    Forgettable D Δ Γ Α false (.mutBorrow α τ_p τ_c) ∧
      Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases h with
  | refl he =>
      simp only [Ty.mutBorrow.injEq] at he
      obtain ⟨hαβ, rfl, rfl⟩ := he
      have hαβ' := congrArg LftVar.toFree? hαβ
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hαβ'
      subst hαβ'
      obtain ⟨-, hwfp, -, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      exact absurd ⟨LftLe.reflOld rfl, .refl rfl, .refl rfl, hwfp⟩ hodr.2
  | mutBorrow h0 h1 hge hp hc hwfp =>
      simp only [Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨hα, rfl, rfl⟩ := h0
      obtain ⟨hβ, rfl, rfl⟩ := h1
      have hα' := congrArg LftVar.toFree? hα
      have hβ' := congrArg LftVar.toFree? hβ
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hα' hβ'
      subst hα' hβ'
      exact absurd ⟨hge, hp, hc, hwfp⟩ hodr.2
  | mutBorrowDeadRight h1 _ hf _ hcomp =>
      exact ⟨hf, h1 ▸ hcomp⟩
  | _ => simp only [reduceCtorEq] at *

end SubtypeTF.DeadRightAlongF

/-- **(L1) The first Dead-Right crossing carries its premises.** Strong induction on the path:
    `SubtypeTF.structPath_inv` at the crossing's prefix either relates the two borrows at the
    tracked index (then `DeadRightAlongF.node`), or leaves the structural heads above it
    (impossible: the target reads a borrow there), or meets an earlier Dead-Right crossing
    (induction). -/
theorem SubtypeTF.DeadRightAlong.toF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ : Ty} (hwf : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ) :
    ∀ {Q : PathElems}, SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q →
      SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ Q := by
  intro Q hdr
  induction hn : Q.length using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
      obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr⟩ := hdr
      rcases SubtypeTF.structPath_inv hσ₁ hwf h with
        ⟨τu, hst, hsub, -⟩ | ⟨Q₁', e, Q₂', τ₁, hQ, hst, hnh⟩ | hdr'
      · cases hst.det hτ₁
        obtain ⟨hf, hc⟩ :=
          SubtypeTF.DeadRightAlongF.node (hσ₁.wellFormed hwf) hsub hodr
        exact ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr, hf, hc⟩
      · subst hQ
        exact absurd (hτ₁.prefix_structHead hst) hnh
      · have hlt : Q₁.length < n := by
          subst hn
          simp
        obtain ⟨R₁, R₂, α', β', p, c, p', c', rfl, hσR, hτR, hodrR, hfR, hcR⟩ :=
          ih _ hlt hdr' rfl
        exact ⟨R₁, R₂ ++ .deref :: Q₂, α', β', p, c, p', c', by simp, hσR, hτR, hodrR, hfR,
          hcR⟩

namespace SubtypeTF.DeadRightAlongF

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}

theorem toAlong {σ τ : Ty} {Q : PathElems} (h : SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ Q) :
    SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hodr, -, -⟩ := h
  exact ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hodr⟩

/-- The crossing of a Dead-Right outcome is the first crossing of every longer path. -/
theorem append {σ τ : Ty} {Q : PathElems} (R : PathElems)
    (h : SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ Q) :
    SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ (Q ++ R) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr, hf, hc⟩ := h
  exact ⟨Q₁, Q₂ ++ R, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp, hσ₁, hτ₁, hodr, hf, hc⟩

/-- **(L2) The kill-step form below a Dead-Right crossing.** Every mutable borrow of the source
    read at or below the end of the path has its kill-step form, from the forgettability of the
    crossed borrow (`Forgettable.structAt_kill`). -/
theorem form (hD : D.WellFormed) {σ τ : Ty} {Q R : PathElems}
    (hwf : σ.WellFormed D Δ) (hdr : SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ Q)
    {b : Option LftVar} {p c : Ty} (hst : Ty.StructAt σ (Q ++ R) (.mutBorrow b p c)) :
    Subtype D Δ (Γ.killOpt (LftVar.toFree? b)) ∅ c p := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, -, -, hf, -⟩ := hdr
  rw [List.append_assoc] at hst
  obtain ⟨N, hN, hNu⟩ := structAt_split hst
  cases hN.det hσ₁
  exact Forgettable.structAt_kill hD hNu rfl (hσ₁.wellFormed hwf) hf

/-- (L2) for a dead view: the full form. -/
theorem form_none (hD : D.WellFormed) {σ τ : Ty} {Q R : PathElems}
    (hwf : σ.WellFormed D Δ) (hdr : SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ Q)
    {p c : Ty} (hst : Ty.StructAt σ (Q ++ R) (.mutBorrow none p c)) :
    Subtype D Δ Γ ∅ c p := by
  simpa [LftVar.toFree?, LftCtx.killOpt] using form hD hwf hdr hst

/-- (L2′) Every node of the source read at or below the end of the path is forgettable, at some
    index and some `inside` flag (`Forgettable.descend` from the crossed borrow). -/
theorem forgettable (hD : D.WellFormed) {σ τ : Ty} {Q R : PathElems}
    (hwf : σ.WellFormed D Δ) (hdr : SubtypeTF.DeadRightAlongF D Δ Γ Α σ τ Q)
    {m : Ty} (hst : Ty.StructAt σ (Q ++ R) m) :
    ∃ (Α' : LftSet) (inside : Bool), Forgettable D Δ Γ Α' inside m := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, -, -, hf, -⟩ := hdr
  rw [List.append_assoc] at hst
  obtain ⟨N, hN, hNu⟩ := structAt_split hst
  cases hN.det hσ₁
  exact Forgettable.descend hD hNu.forgetAt (hσ₁.wellFormed hwf) hf

end SubtypeTF.DeadRightAlongF

end BorrowCheck.BC

end

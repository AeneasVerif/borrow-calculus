module

public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.BC.Proofs.StructPathInv

@[expose] public section

/-!
# No Dead-Right crossing along a structural path crossing no mutable borrow (proof lemma)

`reports/bc3-inv-deadright.md` #21 (WP3). A mutable-borrow type read in the BC view of a value `v`
at a prefix of the BC image of a structural path `P` of `v` is the image of a mutable borrow of
`v` read at the matching prefix of `P` (boxes, tuples and constructor values have no
mutable-borrow image), followed by a `deref` (`Value.StructAlong.mutBorrow_of_toBC_drr`). Hence a
structural path crossing no mutable borrow of `v` crosses no Dead-Right-only borrow
(`Value.StructAlong.noDeadRightAlong_drr`). Proof-only.
-/

namespace BorrowCheck.LLBCA

/-- **A mutable-borrow type crossed by the BC image of a structural path is the image of a crossed
    mutable borrow.** -/
theorem Value.StructAlong.mutBorrow_of_toBC_drr :
    ∀ {P : PathElems} {v : Value} {Q₁ Q₂ : BC.PathElems} {β : Option BC.LftVar} {p c : BC.Ty},
      v.StructAlong P → PathElems.toBCS P = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC Q₁ (.mutBorrow β p c) →
      ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value),
        P = P₁ ++ .deref :: P₂ ∧ PathElems.toBCS P₁ = Q₁ ∧
          Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  intro P
  induction P with
  | nil =>
      intro v Q₁ Q₂ β p c _ hP _
      simp [PathElems.toBCS] at hP
  | cons r P ih =>
      intro v Q₁ Q₂ β p c hs hP hX
      cases Q₁ with
      | nil =>
          generalize hvt : v.toBC = t at hX
          cases hX
          cases v with
          | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
              cases r with
              | deref => exact ⟨[], P, ℓ, α₀, α, τ_p_0, τ_p, d, rfl, rfl, .base rfl rfl⟩
              | _ => exact (show False from hs).elim
          | adt T n cons αs τs vs ηs ζ φ =>
              cases cons with
              | true => simp [Value.toBC] at hvt
              | false => simp [Value.StructAlong] at hs
          | tuple vs => simp [Value.toBC] at hvt
          | box d => simp [Value.toBC] at hvt
          | _ => simp [Value.StructAlong] at hs
      | cons q Q₁ =>
          cases v with
          | tuple vs =>
              cases r with
              | field i =>
                  obtain ⟨c', hc, hs'⟩ := hs
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | tuple hget hX =>
                      rw [List.getElem?_map, hc] at hget
                      cases hget
                      obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs' hP hX
                      exact ⟨.field i :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                        Read.cons_iff.mpr ⟨c', by simp [Value.childAt, hc], hr⟩⟩
              | _ => exact (show False from hs).elim
          | box d =>
              cases r with
              | deref =>
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | box hX =>
                      obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs hP hX
                      exact ⟨.deref :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                        Read.cons_iff.mpr ⟨d, rfl, hr⟩⟩
              | _ => exact (show False from hs).elim
          | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' d =>
              cases r with
              | deref =>
                  simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC] at hX
                  cases hX with
                  | mutBorrow hX =>
                      obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs hP hX
                      exact ⟨.deref :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                        Read.cons_iff.mpr ⟨d, rfl, hr⟩⟩
              | _ => exact (show False from hs).elim
          | adt T n cons αs τs vs ηs ζ φ =>
              cases cons with
              | true =>
                  cases r with
                  | field i =>
                      obtain ⟨c', hc, hs'⟩ := hs
                      simp only [PathElems.toBCS, List.cons_append, List.cons.injEq] at hP
                      obtain ⟨rfl, hP⟩ := hP
                      simp only [Value.toBC] at hX
                      cases hX with
                      | cons hget hX =>
                          rw [List.getElem?_map, hc] at hget
                          cases hget
                          obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl, hr⟩ := ih hs' hP hX
                          exact ⟨.field i :: P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl,
                            Read.cons_iff.mpr ⟨c', by simp [Value.childAt, hc], hr⟩⟩
                  | _ => exact (show False from hs).elim
              | false => simp [Value.StructAlong] at hs
          | _ => simp [Value.StructAlong] at hs

/-- **No Dead-Right crossing along a structural path crossing no mutable borrow** (#21 of
    `reports/bc3-inv-deadright.md`). -/
theorem Value.StructAlong.noDeadRightAlong_drr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {P : PathElems} {τ : BC.Ty}
    (hP : v.StructAlong P)
    (hncr : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α v.toBC τ (PathElems.toBCS P) := by
  rintro ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, -, -⟩
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, hPe, -, hr⟩ := hP.mutBorrow_of_toBC_drr hQ hσ₁
  exact hncr P₁ P₂ ℓ α₀ α' τ_p_0 τ_p' w hPe hr

end BorrowCheck.LLBCA

end

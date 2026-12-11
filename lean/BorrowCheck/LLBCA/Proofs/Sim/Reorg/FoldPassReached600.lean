module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassJAbove596
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrG2J597
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CongrDesc600

/-!
# Helpers for the (Reached) class (round m600A)

`reports/bc3-wA-m600.md`. Round m600A derived the DR-RUN-G2 datum at the (Reached) clause of
`Env.JAboveLeftR_m596B` for a single activated level `V`; round m602A
(`Reorg/FoldPassReached602.lean`, `Env.reachedClassA_m602A`) generalised it to any number of
activated levels and to the fold-field container, superseding m600A's `Env.ReachedOneLeft_m600A`,
`Env.reachedOneClass_m600A`, `Env.JAboveLeftR_m600A` and `Env.JAboveLeftR_m596B.refine_m600A`
(removed). Kept here: the trans-free inversion between two mutable-borrow types
(`BC.SubtypeTF.mbmb_inv_m600A`) and the component / header reads of an activated node.
Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **Trans-free inversion between two mutable-borrow types** (round m600A): the region of the
    target is below the source's (Subtype-Refl, Subtype-MutableBorrow) or dead
    (Subtype-MutableBorrow-Dead-Right). -/
theorem SubtypeTF.mbmb_inv_m600A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a b : Option Lifetime} {p c p' c' : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt a) p c) (.mutBorrow (LftVar.ofOpt b) p' c')) :
    LftGe Γ a b ∨ LftDead Γ b := by
  cases h with
  | refl he =>
      simp only [Ty.mutBorrow.injEq] at he
      obtain ⟨e, -, -⟩ := he
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inl .refl
  | mutBorrow h0 h1 hge _ _ _ =>
      simp only [LftVar.monadLift_eq_ofOpt, Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨e0, -, -⟩ := h0
      obtain ⟨e1, -, -⟩ := h1
      have e0' := congrArg LftVar.toFree? e0
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.toFree?_ofOpt] at e0' e1'
      subst e0' e1'
      exact .inl hge
  | mutBorrowDeadRight h1 hd _ _ _ =>
      simp only [LftVar.monadLift_eq_ofOpt, Ty.mutBorrow.injEq] at h1
      obtain ⟨e1, -, -⟩ := h1
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.toFree?_ofOpt] at e1'
      subst e1'
      exact .inr hd
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The stored type reads the component at `compStep` (the converse of `Value.atX_stored_m571A`). -/
theorem Value.atX_comp_of_stored_m600A {X : Value} {σ u : BC.Ty} {P : BC.PathElems}
    (hs : X.actStored = some σ) (h : BC.Ty.AtX_m571A σ (X.compStep_m571A :: P) u) :
    BC.Ty.AtX_m571A X.comp_m571A P u := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      simp only [Value.compStep_m571A, Value.comp_m571A] at h ⊢
      cases h with
      | mutBorrow h => exact h
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      simp only [Value.compStep_m571A, Value.comp_m571A] at h ⊢
      cases h with
      | mutLoan h => exact h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The header reads the component by `loan`. -/
theorem Value.atX_toBC_of_comp_m600A {X : Value} {σ u : BC.Ty} {P : BC.PathElems}
    (hs : X.actStored = some σ) (h : BC.Ty.AtX_m571A X.comp_m571A P u) :
    BC.Ty.AtX_m571A X.toBC (.loan :: P) u := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.comp_m571A] at h
      simp only [Value.toBC]
      exact .resCur h
  | activatedResLoan =>
      simp only [Value.comp_m571A] at h
      simp only [Value.toBC]
      exact .resFut h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The stored type of a valid activated node is valid. -/
theorem Value.stored_valid_m600A {Γ : BC.LftCtx} {X : Value} {σ : BC.Ty}
    (hs : X.actStored = some σ) (h : X.AllValidLifetimes Γ) : σ.ValidLifetimes Γ := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      obtain ⟨-, hβ, -, hp, hf⟩ := h
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] using hβ, hf, hp⟩
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      obtain ⟨-, hβ, -, -, -, hf⟩ := h
      exact BC.Ty.ValidLifetimes_mutLoan.mpr
        ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] using hβ, hf⟩
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

end BorrowCheck.LLBCA

end

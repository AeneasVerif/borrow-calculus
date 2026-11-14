module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Evidence

/-!
# Stage 8: the live-view kill-step from the endable evidence

`hhidf`'s route (Round 27): the endable evidence of a root, carried down to a mutable borrow,
gives its kill-step at its view, or a live lifetime of the bound's component above it
(`BC.SubtypeTF.killStep_or_live`, with the bound clause `KSDead` from `BCValueDeadBorrow`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The dead-borrow fact of a type is its (KS) bound clause. -/
theorem BCValueDeadBorrow.toKSDead {Δ : TyVarCtx} {Ξ : BC.LftCtx} :
    ∀ {τ : BC.Value}, BCValueDeadBorrow D Δ Ξ τ → BC.Value.KSDead D Δ.toBC Ξ τ
  | .mutBorrow _ _ _, h => h
  | .mutLoan _ τ, h => BCValueDeadBorrow.toKSDead (τ := τ) h
  | .shrLoan _ τ, h => BCValueDeadBorrow.toKSDead (τ := τ) h
  | .resLoan _ _ _ _ f, h => fun hd => BCValueDeadBorrow.toKSDead (τ := f) (h.2 hd)
  | .resBorrow _ _ _ _, h => h
  | .lit _, _ | .symbolic _ _, _ | .var _, _ | .tuple _, _ | .shrBorrow _ _, _ | .box _, _
  | .adt _ _ _, _ | .cons _ _ _ _, _ | .bot _, _ | .fnPtr _ _ _ _, _ | .ifThenElse _ _ _, _ =>
      by simp only [BC.Value.KSDead]

/-- **The kill-step of a mutable borrow from an endable source of its BC view**, or a live
    lifetime `b ≤ α` of the source's bound. -/
theorem BCValueEndableSource.killStep_or_live {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Option Lifetime} {P C : BC.Value} (hD : D.WellFormed)
    (hw : (BC.Value.mutBorrow α P C).WellFormed D Δ.toBC)
    (hτl : (BC.Value.mutBorrow α P C).Closed)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha (.mutBorrow α P C)) :
    BC.Subtype D Δ.toBC ((Γ.killSet Alpha).kill α) ∅ C P ∨
      ∃ b : Option Lifetime, ¬ BC.LftDead (Γ.killSet Alpha) b ∧ BC.LftGe (Γ.killSet Alpha) α b := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩ | ⟨Α, target, hs, hinst⟩
  · have htc := (hs.closed_iff hD).mp hτl
    exact BC.SubtypeTF.killStep_or_live hD hw target (hs.toTransFreeRec hD hw hτl htc)
      (BCValueDeadBorrow.toKSDead
        (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he hl))
  · exact .inl (BC.Forgettable.mutBorrow_inv hD hw hf).1
  · obtain ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, f, hargs, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have htc := (hs.closed_iff hD).mp hτl
    exact BC.SubtypeTF.killStep_or_live hD hw _ (hs.toTransFreeRec hD hw hτl htc)
      (BCValueDeadBorrow.toKSDead
        (instForgettable_deadBorrow hD hsh.nodup hsh.liveSub hargs hforget hwff hvalf hnef))

/-- **The live-view kill-step below an anonymous root or an endable named current-frame root**:
    a mutable borrow there has its kill-step at its view in `Ξh`, or a live lifetime `b ≤ α`. -/
theorem Env.ReorgInvariant.liveView_killStep {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {pos : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[pos]? = some (b, root))
    (hroot : b = .anon ∨ (pos < Ω.curFrame.bindings.length ∧
      root.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω)))
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx (Γ.killSet Alpha) Ω).kill α) ∅ w τ_p ∨
      ∃ b' : Option Lifetime, ¬ BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) b' ∧
        BC.LftGe (Env.hctx (Γ.killSet Alpha) Ω) α b' := by
  have hDw := hinv.wellFormed.declsWf
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hlook : Ω.lookup pos = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨pos, []⟩ root := .base hlook (.base rfl rfl)
  have hev : root.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) := by
    rcases hroot with rfl | ⟨-, hend⟩
    · exact .forgettable rfl
        (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
        (hinv.anonDroppable (b := .anon) (v := root) hmem rfl)
    · exact .endable rfl (hinv.endable_namedH hend)
  have henvT : EnvRead Ω ⟨pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hr
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf henvT hDw
  rcases (hinv.read_evidenceH hrootRead hev hr).forgettable_or_source hDw hw
      (hinv.allValid.read_hctx henvT) with ⟨Αf, inside, Γf, hle', hf⟩ | hs
  · rw [hinv.killSet_hidden] at hle'
    cases hf with
    | mutBorrow htarget hsub _ =>
        injection htarget
        subst_vars
        exact .inl (hsub.mono (hle'.kill _))
    | _ => simp only [reduceCtorEq] at *
  · have h := BCValueEndableSource.killStep_or_live hDw
      (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
      (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed)
      (by simpa only [Value.toBC] using hs)
    rw [hinv.killSet_hidden] at h
    rcases h with h | h
    · exact .inl h
    · exact .inr h

end BorrowCheck.LLBCA

end

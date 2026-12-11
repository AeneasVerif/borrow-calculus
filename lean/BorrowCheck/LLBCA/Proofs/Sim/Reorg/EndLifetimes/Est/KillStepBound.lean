module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.LLBCA.Subtyping

/-!
# Stage 8 (S8a): the kill-step of a mutable borrow from its BC bound

Design v16 §6.6, lemma (KS), sub-lemma GIL (P18), at one mutable borrow: a mutable-borrow type
`&α mut (P | C)` below a BC bound `σ` (trans-free subtyping) whose chain of loan wrappers ends in
a dead mutable-borrow component carrying its (H1) give-back `C' ≤ P'`, or in a `⊥`, or crosses a
`RightForget` wrapper, has its kill-step `kill(Γ, α) ⊢ C ≤ P`.

* `BC.Ty.KSBound`: the bound clause — (H1) at a dead mutable-borrow component, a `⊥`, through
  mutable and shared loan wrappers.
* `BC.SubtypeTF.killStep_mutBorrow`: GIL + (KS) at one node, by inversion of the trans-free
  derivation: Subtype-MutableBorrow composes `C ≤ C' ≤ P' ≤ P` in `kill(Γ, α)`, where every
  enclosing shared loan of the current's index is `≤ α`, hence dead (`Subtype.to_empty_alpha`);
  Subtype-Bot and Subtype-MutableLoan-RightForget carry a `Forgettable` premise of the source,
  whose Forgettable-MutableBorrow premise is the kill-step (`Forgettable.mutBorrow_inv`, FH);
  the loan-Right wrappers recurse.
* `BC.Subtype.killStep_mutBorrow`: the same through the trans-free normal form.
* `LLBCA.HasType.killStep_mutBorrow`: (KS) relative at one LLBCα mutable borrow typed against a
  bound: the killed form `kill(Γ, α₀) ⊢ w : τ_p` of the clause of `frozen_kill_steps`.

BC-only and body-independent.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The (KS) bound clause of a BC type: a dead mutable-borrow component with its give-back
    `C' ≤ P'` (H1), or a `⊥`, possibly below mutable and shared loan wrappers. -/
def Ty.KSBound (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Ty → Prop
  | .mutBorrow b P C => LftDead Γ (LftVar.toFree? b) ∧ Subtype D Δ Γ ∅ C P
  | .bot _ => True
  | .mutLoan _ τ => Ty.KSBound D Δ Γ τ
  | .shrLoan _ τ => Ty.KSBound D Δ Γ τ
  | _ => False

/-- **GIL + (KS) at one mutable borrow, trans-free form.** By recursion on the bound. -/
theorem SubtypeTF.killStep_mutBorrow {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {α : Option Lifetime} {P C : Ty}
    (hw : (Ty.mutBorrow α P C).WellFormed D Δ) :
    ∀ (σ : Ty) {Γ : LftCtx} {Α : LftSet},
      SubtypeTF D Δ Γ Α (.mutBorrow α P C) σ → Ty.KSBound D Δ Γ σ →
      Subtype D Δ (Γ.killOpt α) ∅ C P
  | σ, Γ, Α, h, hb => by
      cases h with
      | refl he =>
          subst he
          obtain ⟨hd, hs⟩ := hb
          rw [LftVar.toFree?_bind_free] at hd
          rw [LftCtx.kill_eq_of_dead hd]
          exact hs
      | @mutBorrow _ _ v₀ v₁ α' β τ_p τ'_p τ_c τ'_c h0 h1 hge hp hc hwp =>
          subst h1
          injection h0 with ha hP hC
          have ha' : α' = α := by
            have := congrArg LftVar.toFree? ha
            simpa only [LftVar.toFree?_bind_free] using this.symm
          subst ha' hP hC
          obtain ⟨hd, hs⟩ := hb
          have hcc : Subtype D Δ (Γ.killOpt α') ∅ C τ'_c := by
            refine (hc.toSubtype.mono (Ctx.Le.kill_self Γ α')).to_empty_alpha fun γ hγ => ?_
            cases α' with
            | none => simp [LftSet.filterLe] at hγ
            | some a =>
                have hle := (Ctx.Le.kill_self Γ (some a)).lftLe (LftSet.le_of_mem_filterLe hγ)
                exact (LftDead.killed Γ (some a)).leDead hle
          have hcp : Subtype D Δ (Γ.killOpt α') ∅ τ'_c τ'_p := hs.mono (Ctx.Le.kill_self Γ α')
          have hpp : Subtype D Δ (Γ.killOpt α') ∅ τ'_p P :=
            hp.toSubtype.mono (Ctx.Le.kill_self Γ α')
          exact Subtype.trans hcc (Subtype.trans hcp hpp)
      | bot h0 _ hf _ _ =>
          subst h0
          simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1
      | @mutLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact SubtypeTF.killStep_mutBorrow hD hw τ' hs hb
      | @shrLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact SubtypeTF.killStep_mutBorrow hD hw τ' hs hb
      | mutBorrowDeadRight _ _ hf _ _ =>
          simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1
      | shrBorrowDeadRight _ _ hf _ =>
          simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1
      | adt | adtStruct | adtStructAdt | box | cons | consAdt | fnPtr | ifThenElse
        | literalValue | mutLoan | mutLoanDeadLeft | resBorrow | resBorrowLeft | resLoan
        | resLoanLeft | shrBorrow | shrLoan | shrLoanDeadLeft | shrLoanSubsumed | symbolicElim
        | symbolicLeft | symbolicSubtype | tuple | variants | consVariants | variantsAdt
        | adtVariants | variantsStruct | variantsCons =>
          simp_all
      | resBorrowRight | resLoanRight =>
          subst_vars
          simp only [Ty.KSBound] at hb
termination_by σ => sizeOf σ
decreasing_by all_goals (subst_vars; simp_wf; omega)

/-- The (KS) clause of an endable bound, without the death of its components: a mutable-borrow
    component, once dead, has its give-back (`C' ≤ P'`); through mutable and shared loan wrappers.
    It is what BC's `endable` gives at every component (`endable ⇒ Hyp`, H1). -/
def Ty.KSDead (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Ty → Prop
  | .mutBorrow b P C => LftDead Γ (LftVar.toFree? b) → Subtype D Δ Γ ∅ C P
  | .mutLoan _ τ => Ty.KSDead D Δ Γ τ
  | .shrLoan _ τ => Ty.KSDead D Δ Γ τ
  | .resLoan a _ _ _ f => LftDead Γ (LftVar.toFree? a) → Ty.KSDead D Δ Γ f
  | .resBorrow _ p b f => LftDead Γ (LftVar.toFree? b) → Subtype D Δ Γ ∅ p f
  | _ => True

private theorem value_sizeOf_pos (v : Ty) : 0 < sizeOf v := by
  cases v with
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple
    | adt | cons | bot | fnPtr | symbolic | ifThenElse | variants =>
        simp
        omega

/-- **GIL + (KS) at one mutable borrow, against an endable-shaped bound**: the kill-step of the
    borrow, or a live lifetime `b ≤ α` of the bound's mutable-borrow component above it. -/
theorem SubtypeTF.killStep_or_live {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {α : Option Lifetime} {P C : Ty}
    (hw : (Ty.mutBorrow α P C).WellFormed D Δ) :
    ∀ (σ : Ty) {Γ : LftCtx} {Α : LftSet},
      SubtypeTF D Δ Γ Α (.mutBorrow α P C) σ → Ty.KSDead D Δ Γ σ →
      Subtype D Δ (Γ.killOpt α) ∅ C P ∨ ∃ b : Option Lifetime, ¬ LftDead Γ b ∧ LftGe Γ α b
  | σ, Γ, Α, h, hb => by
      cases h with
      | refl he =>
          subst he
          by_cases hd : LftDead Γ α
          · have hs := hb (by rwa [LftVar.toFree?_bind_free])
            rw [LftCtx.kill_eq_of_dead hd]
            exact .inl hs
          · exact .inr ⟨α, hd, .reflOld rfl⟩
      | @mutBorrow _ _ v₀ v₁ α' β τ_p τ'_p τ_c τ'_c h0 h1 hge hp hc hwp =>
          subst h1
          injection h0 with ha hP hC
          have ha' : α' = α := by
            have := congrArg LftVar.toFree? ha
            simpa only [LftVar.toFree?_bind_free] using this.symm
          subst ha' hP hC
          by_cases hd : LftDead Γ β
          · have hs := hb (by rwa [LftVar.toFree?_bind_free])
            have hcc : Subtype D Δ (Γ.killOpt α') ∅ C τ'_c := by
              refine (hc.toSubtype.mono (Ctx.Le.kill_self Γ α')).to_empty_alpha fun γ hγ => ?_
              cases α' with
              | none => simp [LftSet.filterLe] at hγ
              | some a =>
                  have hle := (Ctx.Le.kill_self Γ (some a)).lftLe (LftSet.le_of_mem_filterLe hγ)
                  exact (LftDead.killed Γ (some a)).leDead hle
            have hcp : Subtype D Δ (Γ.killOpt α') ∅ τ'_c τ'_p := hs.mono (Ctx.Le.kill_self Γ α')
            have hpp : Subtype D Δ (Γ.killOpt α') ∅ τ'_p P :=
              hp.toSubtype.mono (Ctx.Le.kill_self Γ α')
            exact .inl (Subtype.trans hcc (Subtype.trans hcp hpp))
          · exact .inr ⟨β, hd, hge⟩
      | bot h0 _ hf _ _ =>
          subst h0
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | @mutLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact SubtypeTF.killStep_or_live hD hw τ' hs hb
      | @shrLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact SubtypeTF.killStep_or_live hD hw τ' hs hb
      | mutBorrowDeadRight _ _ hf _ _ =>
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | shrBorrowDeadRight _ _ hf _ =>
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | @resLoanRight _ _ _ _ a b τ_p' τ_c' τ_f' h1 hd _ _ hs _ _ =>
          subst h1
          exact SubtypeTF.killStep_or_live hD hw _ hs (by
            simp only [Ty.KSDead] at hb ⊢
            exact hb (by rwa [LftVar.toFree?_bind_free]))
      | @resBorrowRight _ _ _ _ a b τ_p' τ_f' h1 hs _ =>
          subst h1
          have hlt : sizeOf (Ty.mutBorrow (b : Option LftVar) τ_f' τ_p') <
              sizeOf (Ty.resBorrow (a : Option LftVar) τ_p' (b : Option LftVar) τ_f') := by
            cases a with | none | some => simp; omega
          exact SubtypeTF.killStep_or_live hD hw _ hs (by
            simp only [Ty.KSDead] at hb ⊢
            exact hb)
      | _ => simp_all
termination_by σ => sizeOf σ
decreasing_by all_goals (subst_vars; simp_wf; first | omega | (have := value_sizeOf_pos τ_c'; omega) | (simp only [sizeOf] at hlt ⊢; omega) | (simp at hlt ⊢; omega))

/-- `SubtypeTF.killStep_mutBorrow` through the trans-free normal form. -/
theorem Subtype.killStep_mutBorrow {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {α : Option Lifetime} {P C σ : Ty} {Γ : LftCtx} {Α : LftSet}
    (hw : (Ty.mutBorrow α P C).WellFormed D Δ) (h : Subtype D Δ Γ Α (.mutBorrow α P C) σ)
    (hb : Ty.KSBound D Δ Γ σ) : Subtype D Δ (Γ.killOpt α) ∅ C P :=
  SubtypeTF.killStep_mutBorrow hD hw σ (h.toTransFree hD hw) hb

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **(KS) relative at one mutable borrow** (design v16 §6.6): an LLBCα mutable borrow typed
    against a BC bound with the (KS) bound clause has the killed form of its `frozen_kill_steps`
    clause, `kill(Γ, α₀) ⊢ w : τ_p`, along `α ≤ α₀`. -/
theorem HasType.killStep_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p σ : BC.Ty} {w : Value}
    (hw : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC)
    (h : HasType D Δ Γ Α (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) σ)
    (hb : BC.Ty.KSBound D Δ.toBC Γ σ) (hle : BC.LftLe Γ α (some α₀)) :
    HasType D Δ (Γ.killOpt (some α₀)) ∅ w τ_p := by
  unfold HasType at h ⊢
  simp only [Value.toBC] at h hw
  exact (BC.Subtype.killStep_mutBorrow hD hw h hb).mono (BC.Ctx.Le.kill_le hle)

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc

/-! # Index-free sources (round m509B, R10.3 round I: the fold pass)

Proof-only (`reports/bc3-wB-m509.md`). Two sources relate to a type the same way at every index
`Α` (the enclosing target-side shared loans of a trans-free subtyping):

* a `⊥` type (`BC.SubtypeTF.botIdx_m509B`): its rules (Subtype-Refl, -Bot, the Dead-Right rules,
  the loan / reserved -Right peels) read the index only through the forgettability of the source,
  and `⊥` is forgettable at every index (Forgettable-Bot);
* a mutable borrow type whose region is dead (`BC.SubtypeTF.deadMutIdx_m509B`): its congruence
  compares the content at the filter of the index below the dead region, whose members are all
  dead (`BC.AlphaRetarget.filterLe_dead`), and its forgettability is that of its content inside a
  borrow, which is index-free (`BC.Forgettable.change_alpha_inside`). This covers the dead borrow
  of DEAD-RIGHT-F (its view) and the borrow normed to the empty view (`&∅ mut`, NORM).

So a fold-pass move writing such a node re-checks at `∅` whenever it re-checks at the fold's value
index against the same target node.
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **A `⊥` source relates to a type the same way at every index** (round m509B). By induction on
    the target's size (the -Right peels descend into a smaller target). -/
theorem SubtypeTF.botIdx_m509B :
    ∀ (m : Nat) {Γ : LftCtx} {Α Α' : LftSet} {σ τb t : Ty}, t.size < m → σ = .bot τb →
      SubtypeTF D Δ Γ Α σ t → SubtypeTF D Δ Γ Α' σ t := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
  intro Γ Α Α' σ τb t hm hσ h
  cases h with
  | refl he => exact .refl he
  | bot h0 h1 _ hc hw =>
      subst h0
      exact .bot rfl h1 (.bot hσ) hc hw
  | mutBorrowDeadRight h1 hd _ hpc hc =>
      exact .mutBorrowDeadRight h1 hd (.bot hσ) hpc hc
  | shrBorrowDeadRight h1 hd _ hc =>
      exact .shrBorrowDeadRight h1 hd (.bot hσ) hc
  | mutLoanRightForget h0 h1 hsub _ =>
      subst h0 h1
      exact .mutLoanRightForget rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hsub) (.bot hσ)
  | mutLoanRight h0 h1 hsub =>
      subst h0 h1
      exact .mutLoanRight rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hsub)
  | shrLoanRight h0 h1 hsub =>
      subst h0 h1
      exact .shrLoanRight rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hsub)
  | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      exact .resLoanRight rfl hd hc₁ hc₂ (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hsub) hw₁ hw₂
  | resBorrowRight h1 hsub hw =>
      subst h1
      exact .resBorrowRight rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hsub) hw
  | _ =>
      subst hσ
      contradiction

/-- The forgettability of a mutable borrow type is index-free (its content is checked inside a
    borrow, `BC.Forgettable.change_alpha_inside`). -/
theorem Forgettable.mutBorrowIdx_m509B {Γ : LftCtx} {Α Α' : LftSet} {inside : Bool}
    {β : Option Lifetime} {p c : Ty} (hD : D.WellFormed) (hw : (Ty.mutBorrow β p c).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.mutBorrow β p c)) :
    Forgettable D Δ Γ Α' inside (.mutBorrow β p c) := by
  obtain ⟨hs, hc⟩ := Forgettable.mutBorrow_inv hD hw h
  exact .mutBorrow rfl hs hc.change_alpha_inside

/-- **A mutable borrow type with a dead region relates to a type the same way at every index**
    (round m509B): its congruence compares the content below the dead region (every member of the
    filtered index is dead), its forgettability is index-free. By induction on the target's
    size. -/
theorem SubtypeTF.deadMutIdx_m509B (hD : D.WellFormed) :
    ∀ (m : Nat) {Γ : LftCtx} {Α Α' : LftSet} {σ t : Ty} {β : Option Lifetime} {p c : Ty},
      t.size < m → σ = .mutBorrow β p c → LftDead Γ β → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ t → SubtypeTF D Δ Γ Α' σ t := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
  intro Γ Α Α' σ t β p c hm hσ hd hw h
  have hfg : ∀ {Γ' : LftCtx} {Α₁ Α₂ : LftSet} {inside : Bool},
      Forgettable D Δ Γ' Α₁ inside σ → Forgettable D Δ Γ' Α₂ inside σ := by
    intro Γ' Α₁ Α₂ inside hf
    subst hσ
    exact Forgettable.mutBorrowIdx_m509B hD hw hf
  cases h with
  | refl he => exact .refl he
  | mutBorrow h0 h1 hge hp hc hwf =>
      subst h0
      have e := (Ty.mutBorrow.inj hσ).1
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .mutBorrow rfl h1 hge hp (hc.retarget_alpha (AlphaRetarget.filterLe_dead hd)) hwf
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact .bot rfl h1 (hfg hf) hc hwb
  | mutBorrowDeadRight h1 hd' hf hpc hc =>
      exact .mutBorrowDeadRight h1 hd' (hfg hf) hpc hc
  | shrBorrowDeadRight h1 hd' hf hc =>
      exact .shrBorrowDeadRight h1 hd' (hfg hf) hc
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0 h1
      exact .mutLoanRightForget rfl rfl
        (ih (by simp only [Ty.size] at hm ⊢; omega) hσ ((Ctx.Le.kill_self Γ _).lftDead hd) hw hsub)
        hf.change_alpha_inside
  | mutLoanRight h0 h1 hsub =>
      subst h0 h1
      exact .mutLoanRight rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hd hw hsub)
  | shrLoanRight h0 h1 hsub =>
      subst h0 h1
      exact .shrLoanRight rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hd hw hsub)
  | resLoanRight h1 hd' hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      exact .resLoanRight rfl hd' hc₁ hc₂ (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hd hw hsub)
        hw₁ hw₂
  | resBorrowRight h1 hsub hwb =>
      subst h1
      exact .resBorrowRight rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hd hw hsub) hwb
  | _ =>
      subst hσ
      contradiction

end BorrowCheck.BC

end

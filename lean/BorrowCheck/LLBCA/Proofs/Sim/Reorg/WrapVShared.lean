module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.BotRegion
public import BorrowCheck.BC.Proofs.ReplaceBot
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Subtyping

/-!
# Low-level lemmas of the virtual-mutable-loan wraps (shared)

Round 31 (`reports/bc3-review-r24-29.md` #8): the lemmas that WRAP-V-F (`Reorg/FoldWrapV.lean`)
cloned from w3's WRAP-V (`Reorg/EndLifetimes/WrapV.lean`, `ExitActWrapOpen.lean`) and from
`Environment/WrapWalkEnv.lean`, in one low-level module importable by all of them:

* `Values.AllValidLifetimes.getElem_wvs`, `Values.AllValidLifetimes.set_wvs`: validity of the
  lifetimes of a list of values, by index;
* `Read.of_virtualMutLoan_wvs`: a read below a virtual mutable loan that does not stop at it goes
  into its content;
* `BC.Ty.StructAt.allValid_wvs`: validity descends along a structural path of a BC type;
* `BC.SubtypeTF.structHead_mutLoan_inv_wvs`: a structural head below a mutable loan type
  (Subtype-MutableLoan-Right or -RightForget). -/

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Values.AllValidLifetimes.getElem_wvs {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => Values.AllValidLifetimes.getElem_wvs h.2 k (by simpa using hk)

theorem Values.AllValidLifetimes.set_wvs {Γ : BC.LftCtx} {w : Value}
    (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, Values.AllValidLifetimes.set_wvs hw h.2 k⟩

/-- A read off a virtual mutable loan that does not stop at it goes into its content. -/
theorem Read.of_virtualMutLoan_wvs {a b : Lifetime} {n x : Value} {τ : BC.Ty}
    {l : List BC.Ty} {Q : PathElems} (hr : Read (.virtualMutLoan a b n τ l) Q x)
    (hx : ∀ a' b' n' τ' l', x ≠ .virtualMutLoan a' b' n' τ' l') : ∃ Q', Read n Q' x := by
  cases Q with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact absurd rfl (hx a b n τ l)
  | cons e Q =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨Q, hcr⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- Validity descends along a structural path of a BC type. -/
theorem _root_.BorrowCheck.BC.Ty.StructAt.allValid_wvs {Γ : BC.LftCtx} {τ u : BC.Ty}
    {R : BC.PathElems} (h : BC.Ty.StructAt τ R u) (hv : BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes Γ u := by
  induction h with
  | nil => exact hv
  | box _ ih => exact ih (BC.Ty.ValidLifetimes_box.mp hv)
  | tuple hget _ ih =>
      exact ih (BC.Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact ih (BC.Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (BC.Ty.ValidLifetimes_mutBorrow.mp hv).2.2

/-- A structural head below a mutable loan type: Subtype-MutableLoan-Right (`σ ≤ τ`) or
    -RightForget (`σ ≤ τ` in `kill(Γ, β)`, `σ` forgettable inside an indirection). -/
theorem BC.SubtypeTF.structHead_mutLoan_inv_wvs {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} {β : Option Lifetime}
    (h : BC.SubtypeTF D Δ Γ Α σ (.mutLoan β τ)) (hσ : σ.StructHead) :
    BC.SubtypeTF D Δ Γ Α σ τ ∨
      (BC.SubtypeTF D Δ (Γ.killOpt β) Α σ τ ∧ BC.Forgettable D Δ Γ Α true σ) := by
  cases h with
  | refl he => subst he; exact hσ.elim
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inr ⟨hsub, hf⟩
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      exact .inl hsub
  | mutLoanDeadLeft h0 => subst h0; exact hσ.elim
  | shrLoanDeadLeft h0 => subst h0; exact hσ.elim
  | shrLoanSubsumed h0 => subst h0; exact hσ.elim
  | symbolicLeft h0 => subst h0; exact hσ.elim
  | resLoanLeft h0 => subst h0; exact hσ.elim
  | resBorrowLeft h0 => subst h0; exact hσ.elim
  | mutLoan h0 => subst h0; exact hσ.elim
  | literalValue h0 => subst h0; exact hσ.elim
  | _ => simp_all [BC.Ty.StructHead]

/-- **A reserved-loan head below a mutable loan type**: Subtype-MutableLoan-Right,
    Subtype-MutableLoan-RightForget, or Subtype-ReservedLoan-Activate (the focused `resLoanLeft`:
    the current relaxed to `e` with the activation guard, then the activated mutable loan below the
    target). -/
theorem BC.SubtypeTF.resLoan_mutLoan_inv_ws {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} {ρ : Option Lifetime}
    (h : BC.SubtypeTF D Δ Γ Α σ (.mutLoan ρ τ))
    (hσ : ∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty), σ = .resLoan α τ_p τ_c β τ_f) :
    BC.SubtypeTF D Δ Γ Α σ τ ∨
      (BC.SubtypeTF D Δ (Γ.killOpt ρ) Α σ τ ∧ BC.Forgettable D Δ Γ Α true σ) ∨
      ∃ (α β : Option Lifetime) (τ_p τ_c τ_f e : BC.Ty),
        σ = .resLoan α τ_p τ_c β τ_f ∧ BC.Compat D τ_p τ_c ∧ BC.Compat D τ_c τ_f ∧
        BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c e ∧ BC.Compat D τ_c e ∧
        BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) ∧
        BC.SubtypeTF D Δ Γ Α (.mutLoan β τ_f) (.mutLoan ρ τ) ∧ BC.Ty.WellFormed D Δ τ_p := by
  obtain ⟨α₀, β₀, τ_p₀, τ_c₀, τ_f₀, rfl⟩ := hσ
  cases h with
  | refl he => cases he
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inr (.inl ⟨hsub, hf⟩)
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      exact .inl hsub
  | resLoanLeft h0 hc₁ hc₂ hs hc₃ hf hrest hwf =>
      exact .inr (.inr ⟨_, _, _, _, _, _, h0, hc₁, hc₂, hs, hc₃, hf, hrest, hwf⟩)
  | _ => simp_all

/-- **Residue (merge with `main`, TODO(merge-v?))**: the structural re-check of a replacement
    along a structural path (`Env.foldField_rebuild_struct`, WRAP-V-IN's `hre`) when a mutable borrow crossed by the structural path `Q` is
    related to the target only by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`).
    Owed: replacing the node at `Q` by `u` (with `u ≤ τ_Q` at the node's index) keeps the
    Dead-Right step, i.e. the replaced source borrow stays forgettable (`Forgettable … false`) and
    compatible with the target. Compatibility follows from `u ≤ τ_Q`; forgettability of the
    replaced borrow is not implied by the premises (`u` need not be forgettable). Verdict: UNKNOWN
    (needs a forgettability premise on `u`, e.g. from the rewrite's kill-step, not checked). -/
theorem BC.SubtypeTF.replaceStruct_deadRight_residue {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ σ' τ old u τQ : BC.Ty} {Q : BC.PathElems}
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q)
    (hrep : BC.Ty.ReplaceAt σ Q old u σ') (hτ : BC.Ty.StructAt τ Q τQ)
    (hu : BC.SubtypeTF D Δ Γ (BC.Ty.alphaS Γ Α σ Q) u τQ) :
    BC.SubtypeTF D Δ Γ Α σ' τ := by
  sorry

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Evidence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.LiveView
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsInvariant

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! # The carried endable source of the named roots (proof layer, EndLifetimes only)

`Env.SourceAt`: the BC view of every named binding of the current frame is an endable source
(`BCValueEndableSource`). It is the `.source` form of `Env.EvidenceAt` (Round 52 design,
`reports/bc3-hcs-design-v17.md` Revision 4), and it is not a simulation or reorganization
invariant.

**Why no `endable_dying` is needed along the phase.** Every `DirectReorgEnd` step only *lowers*
the BC view of the nodes it writes (`new.toBC ≤ old.toBC`, at every index): the lowerings set a
dead lifetime to `∅`; a give-back writes, at the loan, a value whose BC view is exactly the loan's
`latest(τ_f, τs)` (`subtypedValSequence.toBC_latest`), below the loan's view `mut_loan α latest`
(or equal to it, for a hidden loan); the cyclic conversions and the reserved activations keep the
BC view. Lowering a node lowers the view of its root (`Write.subtype_back_le`), and endable sources
are closed downward (`BCValueEndableSource_mono`). The snapshot growth of a nested loan
(Revision 4, §R4.0) is invisible here: the root's view is compared as a whole. -/

/-- The endable source of the named roots of the current frame at the positions `S`. The steps of
    the phase neither add nor remove bindings, so a position names the same root along the phase;
    `S` is the set of roots that had evidence at the entry (all of them at the regular entry). -/
def Env.SourceAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (S : Set Nat) (Ω : Env) : Prop :=
  ∀ {pos : Nat} {x : String} {v : Value}, pos ∈ S →
    Ω.curFrame.bindings[pos]? = some (.named x, v) →
    BCValueEndableSource D Δ Γ Γv Alpha v.toBC

section
variable {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {S : Set Nat}

/-- The empty set of positions carries no obligation. -/
theorem Env.SourceAt.empty {Ω : Env} : Env.SourceAt D Δ Γ Γv Alpha ∅ Ω :=
  fun h _ => (Set.notMem_empty _ h).elim

/-- **A write that lowers the BC view of the written node keeps `Env.SourceAt`.** -/
theorem Env.SourceAt.write {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.SourceAt D Δ Γ Γv Alpha S Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hvw : Env.VariantsWf D Δ Ω)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.kill Alpha) Α new.toBC old.toBC) :
    Env.SourceAt D Δ Γ Γv Alpha S Ω' := by
  intro pos x v hS hm
  cases hw with
  | @base v₀ v' hl hwr hΩ =>
      subst hΩ
      by_cases hlt : π.pos < Ω.curFrame.bindings.length
      · obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
        change root = v₀ at hroot
        subst hroot
        have hgetC : Ω.curFrame.bindings[π.pos]? = some (b, root) := by
          rw [Env.curFrame_bindings_getElem? hlt]
          exact hget
        rw [Env.curFrame_bindings_update Ω π.pos v' hgetC] at hm
        by_cases hpos : pos = π.pos
        · subst hpos
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgetC).1] at hm
          injection hm with hm
          injection hm with hb hv
          subst hb hv
          have hrd : Read root π.projs old := by
            cases hr with
            | base hl' hrd =>
                rw [hl] at hl'
                cases hl'
                exact hrd
          exact BCValueEndableSource_mono (hwr.subtype_back_le hrd hsub (hvw.root hl) ∅) (h hS hgetC)
        · rw [List.getElem?_set_ne (Ne.symm hpos)] at hm
          exact h hS hm
      · rw [Env.curFrame_bindings_update_of_none Ω π.pos v'
          (List.getElem?_eq_none (by omega))] at hm
        exact h hS hm

/-- Writes that keep the BC view of the written node keep `Env.SourceAt`. -/
theorem Env.SourceAt.write_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.SourceAt D Δ Γ Γv Alpha S Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (heq : new.toBC = old.toBC) (hvw : Env.VariantsWf D Δ Ω) : Env.SourceAt D Δ Γ Γv Alpha S Ω' :=
  h.write hr hw hvw fun _ => .reflOld heq

/-- Two successive lowering writes. -/
theorem Env.SourceAt.write₂ {Ω Ω₁ Ω' : Env} {π₁ π₂ : Path} {o₁ n₁ o₂ n₂ : Value}
    (h : Env.SourceAt D Δ Γ Γv Alpha S Ω) (hr₁ : EnvRead Ω π₁ o₁) (hw₁ : EnvWrite Ω π₁ n₁ Ω₁)
    (hs₁ : ∀ Α, BC.Subtype D Δ.toBC (Γ.kill Alpha) Α n₁.toBC o₁.toBC)
    (hr₂ : EnvRead Ω₁ π₂ o₂) (hw₂ : EnvWrite Ω₁ π₂ n₂ Ω')
    (hs₂ : ∀ Α, BC.Subtype D Δ.toBC (Γ.kill Alpha) Α n₂.toBC o₂.toBC)
    (hvw : Env.VariantsWf D Δ Ω) (hn₁ : n₁.VariantsWf D Δ.toBC) :
    Env.SourceAt D Δ Γ Γv Alpha S Ω' :=
  Env.SourceAt.write (Env.SourceAt.write h hr₁ hw₁ hvw hs₁) hr₂ hw₂ (hw₁.variantsWf hvw hn₁) hs₂

/-- Enlarging the sets stored in cyclic values keeps every BC view. -/
theorem Env.SourceAt.of_cyclicSetsEq {Ω Ω' : Env} (h : Env.SourceAt D Δ Γ Γv Alpha S Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.SourceAt D Δ Γ Γv Alpha S Ω' := by
  intro pos x v hS hm
  have hcur := congrArg (fun Ω => Env.bindings (Env.curFrame Ω)) heq
  simp only [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings] at hcur
  have hm' := congrArg (fun l => l[pos]?) hcur
  simp only [List.getElem?_map, hm, Option.map_some] at hm'
  obtain ⟨⟨b, w⟩, hw, hbw⟩ := Option.map_eq_some_iff.mp hm'
  simp only [Prod.mk.injEq] at hbw
  obtain ⟨rfl, hwv⟩ := hbw
  have h₀ := h hS hw
  rwa [← Value.toBC_eraseCyclicSets w, hwv, Value.toBC_eraseCyclicSets] at h₀

/-! ### The BC views the steps write -/

section Views
variable {Ξ : BC.LftCtx}

private theorem shrLoan_le {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.shrLoan vis ℓ none v).toBC
      (Value.shrLoan vis ℓ α v).toBC := by
  intro Α
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

private theorem cyclicMutLoan_le {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC := by
  intro Α
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

private theorem resBorrowKeep_le {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hd : BC.LftDead Ξ β) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f).toBC
      (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC := by
  intro Α
  cases res with
  | false =>
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | true =>
      simp only [Value.toBC]
      exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd) (.reflOld rfl)
        (.reflOld rfl)

private theorem resLoanKeep_le {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hd : BC.LftDead Ξ α) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs).toBC
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC := by
  intro Α
  cases res with
  | false =>
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

/-- The loan side of a give-back: the given-back content's view is the loan's latest type. -/
private theorem giveBack_le {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α'_l = some α_l ∨ α'_l = none) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (if vis then Value.fakeMutLoan α'_l v_f else v_f).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  intro Α
  cases vis with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

private theorem cyclicGiveBack_eq {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan α_l v_f else v_f).toBC =
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  cases vis with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
  | true => simp only [↓reduceIte, Value.toBC, hto]

private theorem mutLoanCyclic_le {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hsplit : α'_l = some α_l ∨ α'_l = none) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  intro Α
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

private theorem resActLoan_eq {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).toBC =
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
  cases res_l with
  | true => simp [Value.toBC]
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => simp [Value.toBC]
          | some b => simp [Value.toBC]

private theorem resActBorrow_eq {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty}
    {v_p : Value} (hto : v_p.toBC = latestFuture τ_p_b τ_s_b) :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC, hto]

private theorem resCycBorrow_eq {res_b : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_b : List BC.Ty} :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC]

private theorem resCycLoan_le {res_l vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c v'_c : Value}
    (hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α v'_c.toBC v_c.toBC) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (if res_l then
        Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)).toBC
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
  intro Α
  cases res_l with
  | true =>
      simp only [↓reduceIte, Value.toBC]
      exact .resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (hle _) (.reflOld rfl)
  | false =>
      refine .reflOld ?_
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => simp [Value.toBC]
          | some b => simp [Value.toBC]

private theorem cycResLoan_eq {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.mutLoan vis ℓ β₀ β τ_f τs).toBC = (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC := by
  cases vis with
  | false => simp [Value.toBC]
  | true => simp [Value.toBC]

private theorem mutReturn_le {vis : Bool} {β_l : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_f : Value} (hto : v_f.toBC = latestFuture τ_f τs)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {v_c : Value} :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (if vis then Value.fakeMutLoan (Ξ.endLft (some β_l)) v_f
      else v_f).toBC (Value.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c).toBC := by
  intro Α
  cases vis with
  | false => exact .reflOld (by simp [Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      exact .mutLoan rfl rfl (BC.LftEq.endLifetime _ (some β_l)).2 (.reflOld rfl)


/-! Public names of the view lowerings above (round m391A, for the landing invariant of
`Call/Frame/G19Land391.lean`). -/

theorem Value.shrLoanLow_m391A {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.shrLoan vis ℓ none v).toBC
      (Value.shrLoan vis ℓ α v).toBC := shrLoan_le

theorem Value.cyclicMutLoanLow_m391A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC := cyclicMutLoan_le

theorem Value.resBorrowKeepLow_m391A {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hd : BC.LftDead Ξ β) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f).toBC
      (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC := resBorrowKeep_le hd

theorem Value.resLoanKeepLow_m391A {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hd : BC.LftDead Ξ α) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs).toBC
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC := resLoanKeep_le hd

theorem Value.cyclicGiveBackEq_m391A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan α_l v_f else v_f).toBC =
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := cyclicGiveBack_eq hto

theorem Value.mutLoanCyclicLow_m391A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hsplit : α'_l = some α_l ∨ α'_l = none) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := mutLoanCyclic_le hsplit

theorem Value.resActLoanEq_m391A {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).toBC =
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := resActLoan_eq

theorem Value.resActBorrowEq_m391A {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty}
    {v_p : Value} (hto : v_p.toBC = latestFuture τ_p_b τ_s_b) :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC :=
  resActBorrow_eq hto

theorem Value.resCycBorrowEq_m391A {res_b : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_b : List BC.Ty} :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := resCycBorrow_eq

theorem Value.resCycLoanLow_m391A {res_l vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c v'_c : Value}
    (hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α v'_c.toBC v_c.toBC) :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (if res_l then
        Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)).toBC
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := resCycLoan_le hle

theorem Value.cycResLoanEq_m391A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.mutLoan vis ℓ β₀ β τ_f τs).toBC = (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC :=
  cycResLoan_eq

theorem Value.mutReturnLow_m391A {vis : Bool} {β_l : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_f : Value} (hto : v_f.toBC = latestFuture τ_f τs)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {v_c : Value} :
    ∀ Α, BC.Subtype D Δ.toBC Ξ Α (if vis then Value.fakeMutLoan (Ξ.endLft (some β_l)) v_f
      else v_f).toBC (Value.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c).toBC := mutReturn_le hto

end Views

/-- **`Env.SourceAt` across one `DirectReorgEnd` step** of the phase context `Ξ = kill(Γ, Α)`:
    every step lowers the BC views it writes. -/
theorem Env.SourceAt.step {Ξ : BC.LftCtx} {s t : Env} (hK : Γ.kill Alpha = Ξ)
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (h : Env.SourceAt D Δ Γ Γv Alpha S s) (hstep : DirectReorgEnd D Δ Ξ s t) :
    Env.SourceAt D Δ Γ Γv Alpha S t := by
  subst hK
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      cases v? with
      | none =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.2.1
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.2.1
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | deadShrBorrow hr hw =>
      rename_i α τ₀ τ v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      cases v? with
      | none =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.1
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.1
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
  | shrLoan hr _ hw => exact h.write hr hw hwf.variantsWf shrLoan_le
  | mutBorrowKeep hr hd _ hw =>
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | fakeMutLoan hr _ hw =>
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | cyclicMutLoan hr _ hw => exact h.write hr hw hwf.variantsWf cyclicMutLoan_le
  | resBorrowKeep hr hd _ hw => exact h.write hr hw hwf.variantsWf (resBorrowKeep_le hd)
  | cyclicResBorrowKeep hr hd _ hw =>
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ α).2 (BC.LftEq.endLifetime _ β).1
        (.reflOld rfl) (.reflOld rfl)
  | resLoanKeep hr hd _ hw => exact h.write hr hw hwf.variantsWf (resLoanKeep_le hd)
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine h.write hr hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftEq.endLifetime _ α).1 (BC.LftEq.endLifetime _ β).2
        (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he => exact h.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
  | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine h.write₂ hb hw₀ (fun _ => ?_) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
        (giveBack_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))) hwf.variantsWf
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowKill hb hl hdisj _ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine h.write₂ hb hw₀ (fun _ => ?_) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
        (giveBack_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))) hwf.variantsWf
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | cyclicMutBorrow hb hl hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine h.write₂ hb hw₀ (fun _ => ?_) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
        (fun _ => .reflOld (cyclicGiveBack_eq hseq.toBC_latest)) hwf.variantsWf
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | virtualMutLoan hl _ hsplit _ _ hseq hw =>
      refine h.write hl hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC, hseq.toBC_latest]
      rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .mutLoan (α := some _) (β := some _) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some _) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Γ.kill Alpha) (hb.child_read rfl hl)
        (mutLoanCyclic_le (hsplit.imp (·.2) (·.2))) ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
      intro pos x v hS hm
      refine h.write hb hw hwf.variantsWf (fun _ => ?_) hS hm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)
  | pinnedMutBorrowCyclic hb _ _ _ _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine h.write hb hw hwf.variantsWf fun _ => ?_
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | resBorrowActivate hl hb _ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      exact h.write₂ hl hw₀ (fun _ => .reflOld resActLoan_eq) ((hw₀.read_disjoint hdisj).mpr hb)
        hw₁ (fun _ => .reflOld (resActBorrow_eq hseq.toBC_latest)) hwf.variantsWf
        Value.resBorrowActivate_loan_variantsWf
  | resBorrowCyclic hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Γ.kill Alpha) hrb
        (fun _ => .reflOld resCycBorrow_eq) ((hwf.variantsWf _ _ hl).child (e := .loan) rfl)
      intro pos x v hS hm
      exact h.write hl hw hwf.variantsWf (resCycLoan_le hle) hS hm
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
      exact h.write₂ hl hw₀ (fun _ => .reflOld cycResLoan_eq) ((hw₀.read_disjoint hdisj).mpr hb)
        hw₁ (fun _ => .reflOld (by simp [Value.toBC, hseq.toBC_latest])) hwf.variantsWf Value.VariantsWf.mutLoan
  | cyclicResBorrowMutReturn hl _ _ _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      exact h.write hl hw hwf.variantsWf (mutReturn_le hseq.toBC_latest)

/-! ### The writes of a step (round m380A, CE of `reports/bc3-wI-m377.md`)

Every `DirectReorgEnd` step is a cyclic-set enlargement, or one or two writes each of which lowers
the BC view of the written node (as for `Env.SourceAt.step`) and, when the old node is a cover node
(`Value.CoverNode_m380A`: a structural node, a fake mutable or shared loan, or a mutable borrow or
reserved loan whose initial lifetime is live), writes a cover node with the same children (a view
reset). This is what carries a cover below a root (`Env.CoverAt_m380A`, `Core/G19Cover380.lean`). -/

/-- **A node a carried cover may lie below** (round m380A): a structural node, a fake mutable or
    shared loan, or a mutable borrow or reserved loan whose initial lifetime is live in `Ξ`. The
    steps of the End phase rewrite such a node only by a view reset, keeping its children
    (`DirectReorgEnd.writes_m380A`). -/
def Value.CoverNode_m380A (Ξ : BC.LftCtx) : Value → Prop
  | .tuple _ => True
  | .box _ => True
  | .adt _ _ _ _ _ _ _ _ _ => True
  | .variants _ _ _ _ _ => True
  | .ifThenElse _ _ _ _ _ => True
  | .fakeMutLoan _ _ => True
  | .shrLoan _ _ _ _ => True
  | .mutBorrow _ α₀ _ _ _ _ => BC.LftLive Ξ α₀
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => BC.LftLive Ξ α₀
  | _ => False

/-- A write of `new` over `old` that lowers the BC view (in `Γk`) and keeps a cover node's
    children (round m380A). Round m463B (`reports/bc3-wB-m463.md`, item 3): and its VISIBLE
    children (every cover-node write is a view reset of the same constructor), so a visible cover
    path stays visible along the End run. -/
def Value.LowKeep_m380A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γk Ξ : BC.LftCtx) (old new : Value) :
    Prop :=
  (∀ Α, BC.Subtype D Δ.toBC Γk Α new.toBC old.toBC) ∧
    (old.CoverNode_m380A Ξ → new.CoverNode_m380A Ξ ∧ (∀ e, new.childAt e = old.childAt e) ∧
      ∀ e, new.visibleChildAt e = old.visibleChildAt e)

/-- A view reset keeps the children (round m380A). -/
private theorem childAt_shrLoan_m380A {vis : Bool} {ℓ : LoanId} {α α' : Option Lifetime}
    {v : Value} : ∀ e, (Value.shrLoan vis ℓ α' v).childAt e = (Value.shrLoan vis ℓ α v).childAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem childAt_mutBorrow_m380A {ℓ : LoanId} {α₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v : Value} : ∀ e, (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p v).childAt e =
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).childAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem childAt_fakeMutLoan_m380A {α α' : Option Lifetime} {v : Value} :
    ∀ e, (Value.fakeMutLoan α' v).childAt e = (Value.fakeMutLoan α v).childAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem childAt_resLoan_m380A {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    ∀ e, (Value.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs).childAt e =
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).childAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- A view reset keeps the visible children (round m463B). -/
private theorem visChild_shrLoan_m463B {vis : Bool} {ℓ : LoanId} {α α' : Option Lifetime}
    {v : Value} : ∀ e, (Value.shrLoan vis ℓ α' v).visibleChildAt e =
      (Value.shrLoan vis ℓ α v).visibleChildAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem visChild_mutBorrow_m463B {ℓ : LoanId} {α₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v : Value} : ∀ e, (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p v).visibleChildAt e =
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).visibleChildAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem visChild_fakeMutLoan_m463B {α α' : Option Lifetime} {v : Value} :
    ∀ e, (Value.fakeMutLoan α' v).visibleChildAt e = (Value.fakeMutLoan α v).visibleChildAt e := by
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem visChild_resLoan_m463B {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    ∀ e, (Value.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs).visibleChildAt e =
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).visibleChildAt e := by
  intro e
  cases res with
  | false | true =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- **The writes of one `DirectReorgEnd` step** of the phase context `Ξ = kill(Γ, Α)` (round
    m380A): a cyclic-set enlargement, or one or two lowering writes keeping the children of cover
    nodes (`Value.LowKeep_m380A`). The lowerings are those of `Env.SourceAt.step`; a write at a
    mutable borrow or a reserved loan that does not keep its children has a dead initial lifetime,
    so its old node is no cover node. -/
theorem DirectReorgEnd.writes_m380A {Ξ : BC.LftCtx} {s t : Env} (hK : Γ.kill Alpha = Ξ)
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (hstep : DirectReorgEnd D Δ Ξ s t) :
    Env.CyclicSetsEq s t ∨
      (∃ π old new, EnvRead s π old ∧ EnvWrite s π new t ∧
        Value.LowKeep_m380A D Δ (Γ.kill Alpha) Ξ old new) ∨
      (∃ π₁ o₁ n₁ s₁ π₂ o₂ n₂, EnvRead s π₁ o₁ ∧ EnvWrite s π₁ n₁ s₁ ∧ n₁.VariantsWf D Δ.toBC ∧
        Value.LowKeep_m380A D Δ (Γ.kill Alpha) Ξ o₁ n₁ ∧
        EnvRead s₁ π₂ o₂ ∧ EnvWrite s₁ π₂ n₂ t ∧
        Value.LowKeep_m380A D Δ (Γ.kill Alpha) Ξ o₂ n₂) := by
  have hvw := hwf.variantsWf
  subst hK
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      cases v? with
      | none =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.2.1
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.2.1
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | deadShrBorrow hr hw =>
      rename_i α τ₀ τ v?
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      cases v? with
      | none =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.1
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
      | some _ =>
          have hd : BC.LftDead (Γ.kill Alpha) α := hv.1
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
  | shrLoan hr _ hw =>
      exact .inr (.inl ⟨_, _, _, hr, hw, shrLoan_le, fun h => ⟨h, childAt_shrLoan_m380A, visChild_shrLoan_m463B⟩⟩)
  | mutBorrowKeep hr hd _ hw =>
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => ⟨h, childAt_mutBorrow_m380A, visChild_mutBorrow_m463B⟩⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | fakeMutLoan hr _ hw =>
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => ⟨h, childAt_fakeMutLoan_m380A, visChild_fakeMutLoan_m463B⟩⟩)
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hr
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | cyclicMutLoan hr _ hw =>
      exact .inr (.inl ⟨_, _, _, hr, hw, cyclicMutLoan_le, fun h => h.elim⟩)
  | resBorrowKeep hr hd _ hw =>
      exact .inr (.inl ⟨_, _, _, hr, hw, resBorrowKeep_le hd, fun h => h.elim⟩)
  | cyclicResBorrowKeep hr hd _ hw =>
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ α).2 (BC.LftEq.endLifetime _ β).1
        (.reflOld rfl) (.reflOld rfl)
  | resLoanKeep hr hd _ hw =>
      exact .inr (.inl ⟨_, _, _, hr, hw, resLoanKeep_le hd, fun h => ⟨h, childAt_resLoan_m380A, visChild_resLoan_m463B⟩⟩)
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine .inr (.inl ⟨_, _, _, hr, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftEq.endLifetime _ α).1 (BC.LftEq.endLifetime _ β).2
        (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he => exact .inl (EnlargeCyclicSets.cyclicSetsEq he)
  | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine .inr (.inr ⟨_, _, _, _, _, _, _, hb, hw₀,
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)), ⟨fun _ => ?_, fun h => (hα₀.not_live h).elim⟩,
        (hw₀.read_disjoint hdisj).mpr hl, hw₁,
        giveBack_le hseq.toBC_latest (hsplit.imp (·.2) (·.2)), fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowKill hb hl hdisj _ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine .inr (.inr ⟨_, _, _, _, _, _, _, hb, hw₀,
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)), ⟨fun _ => ?_, fun h => h.elim⟩,
        (hw₀.read_disjoint hdisj).mpr hl, hw₁,
        giveBack_le hseq.toBC_latest (hsplit.imp (·.2) (·.2)), fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | cyclicMutBorrow hb hl hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine .inr (.inr ⟨_, _, _, _, _, _, _, hb, hw₀,
        (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)), ⟨fun _ => ?_, fun h => h.elim⟩,
        (hw₀.read_disjoint hdisj).mpr hl, hw₁,
        fun _ => .reflOld (cyclicGiveBack_eq hseq.toBC_latest), fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | virtualMutLoan hl _ hsplit _ _ hseq hw =>
      refine .inr (.inl ⟨_, _, _, hl, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC, hseq.toBC_latest]
      rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .mutLoan (α := some _) (β := some _) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some _) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Γ.kill Alpha) (hb.child_read rfl hl)
        (mutLoanCyclic_le (hsplit.imp (·.2) (·.2))) ((hvw _ _ hb).child (e := .deref) rfl)
      refine .inr (.inl ⟨_, _, _, hb, hw, fun _ => ?_, fun h => (hα₀.not_live h).elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)
  | pinnedMutBorrowCyclic hb _ _ _ _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞs hb
      refine .inr (.inl ⟨_, _, _, hb, hw, fun _ => ?_, fun h => h.elim⟩)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | resBorrowActivate hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      exact .inr (.inr ⟨_, _, _, _, _, _, _, hl, hw₀, Value.resBorrowActivate_loan_variantsWf,
        ⟨fun _ => .reflOld resActLoan_eq, fun h => (hα₀.not_live h).elim⟩,
        (hw₀.read_disjoint hdisj).mpr hb, hw₁,
        fun _ => .reflOld (resActBorrow_eq hseq.toBC_latest), fun h => h.elim⟩)
  | resBorrowCyclic hl hrb hα₀ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Γ.kill Alpha) hrb
        (fun _ => .reflOld resCycBorrow_eq) ((hvw _ _ hl).child (e := .loan) rfl)
      exact .inr (.inl ⟨_, _, _, hl, hw, resCycLoan_le hle, fun h => (hα₀.not_live h).elim⟩)
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
      exact .inr (.inr ⟨_, _, _, _, _, _, _, hl, hw₀, Value.VariantsWf.mutLoan, ⟨fun _ => .reflOld cycResLoan_eq,
        fun h => h.elim⟩, (hw₀.read_disjoint hdisj).mpr hb, hw₁,
        fun _ => .reflOld (by simp [Value.toBC, hseq.toBC_latest]), fun h => h.elim⟩)
  | cyclicResBorrowMutReturn hl _ _ _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      exact .inr (.inl ⟨_, _, _, hl, hw, mutReturn_le hseq.toBC_latest, fun h => h.elim⟩)


/-- **`Env.SourceAt` along a checked trace** of the phase context `Ξ = kill(Γ, Α)`. -/
theorem Env.SourceAt.checked {Ξ : BC.LftCtx} {Ω Ω' : Env} (hK : Γ.kill Alpha = Ξ)
    (hs : ReorgEnd.Checked D Δ Ξ Ω Ω') (h : Env.SourceAt D Δ Γ Γv Alpha S Ω) :
    Env.SourceAt D Δ Γ Γv Alpha S Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c _ hlast ih =>
      obtain ⟨hwf, -, hstep, Γ₀, A₀, Ω_r, heq, -⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        rw [heq]
        exact Env.hctx_idem _ _
      intro pos x v hS hm
      exact Env.SourceAt.step hK hwf hΞs ih hstep hS hm

/-- **`Env.SourceAt` from endable named roots**, at a state of the phase: an endable root's BC
    view is endable, with valid lifetimes. -/
theorem Env.ReorgInvariant.sourceAt_of_endable {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, pos ∈ S →
      Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) :
    Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S Ω := by
  intro pos x v hpos hm
  have hlt := (List.getElem?_eq_some_iff.mp hm).1
  have hget : Ω.bindings[pos]? = some (.named x, v) := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hm
  have hD := hinv.wellFormed.declsWf
  have hw := hinv.wellFormed.bindingsWf _ (List.mem_of_getElem? hget)
  have hr : EnvRead Ω ⟨pos, []⟩ v := .base (by simp [Env.lookup, hget]) (.base rfl rfl)
  exact BCValueEndableSource_of_endable ((hinv.endable_namedH (hS hpos hm)).toBC hw)
    (toBC_allLive (hw.weak hD) (hinv.allValid.read_hctx hr) rfl)


/-- **`Env.SourceAt` across the batch of hard shared borrows** (`Env.endHardShrBorrows`), whose BC
    image steps back (`Value.endHardShrBorrows_subtypeBack`). -/
theorem Env.SourceAt.endHardShrBorrows {Ξ : BC.LftCtx} {Ω : Env} (hK : Γ.kill Alpha = Ξ)
    (hwf : ∀ p ∈ Ω.curFrame.bindings, ∃ Α, p.2.WellFormed D Δ Ξ Α true)
    (hdead : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Ξ (some α))
    (h : Env.SourceAt D Δ Γ Γv Alpha S Ω) :
    Env.SourceAt D Δ Γ Γv Alpha S (Ω.endHardShrBorrows Ξ) := by
  subst hK
  intro pos x v hS hm
  rw [Env.curFrame_bindings_endHardShrBorrows, List.getElem?_map] at hm
  obtain ⟨⟨b, w⟩, hw, hbw⟩ := Option.map_eq_some_iff.mp hm
  simp only [Prod.mk.injEq] at hbw
  obtain ⟨rfl, rfl⟩ := hbw
  obtain ⟨Α, hwfw⟩ := hwf _ (List.mem_of_getElem? hw)
  exact BCValueEndableSource_mono (Value.endHardShrBorrows_subtypeBack hdead hwfw) (h hS hw)

/-- **The live-view kill-step below a root of `S`**, at a state of the phase: a mutable borrow there
    has its kill-step at its view in `Ξh`, or a live lifetime `b ≤ α`. -/
theorem Env.SourceAt.killStep_or_live {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S Ω)
    {pos : Nat} {x : String} {root : Value} (hS : pos ∈ S)
    (hget : Ω.curFrame.bindings[pos]? = some (.named x, root))
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p ∨
      ∃ b' : Option Lifetime, ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) b' ∧
        BC.LftGe (Env.hctx (Γ.kill Alpha) Ω) α b' := by
  have hDw := hinv.wellFormed.declsWf
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hgetB : Ω.bindings[pos]? = some (.named x, root) := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hlook : Ω.lookup pos = some root := by simp [Env.lookup, hgetB]
  have hrootRead : EnvRead Ω ⟨pos, []⟩ root := .base hlook (.base rfl rfl)
  have hev : root.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) := .source rfl (hsrc hS hget)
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
    exact h


/-- A context whose live lifetimes are those of two contexts: a common validity context. -/
def BC.LftCtx.liveUnion (Γ₁ Γ₂ : BC.LftCtx) : BC.LftCtx where
  live := Γ₁.live ∪ Γ₂.live
  frozen := ∅
  constraints := ∅
  frozenLive := Finset.empty_subset _
  liveValid := fun _ h => absurd h (Finset.notMem_empty _)

theorem BC.LftCtx.liveUnion_left {Γ₁ Γ₂ : BC.LftCtx} :
    ∀ α, BC.LftLive Γ₁ α → BC.LftLive (BC.LftCtx.liveUnion Γ₁ Γ₂) α :=
  fun _ h => Finset.mem_union_left _ h

theorem BC.LftCtx.liveUnion_right {Γ₁ Γ₂ : BC.LftCtx} :
    ∀ α, BC.LftLive Γ₂ α → BC.LftLive (BC.LftCtx.liveUnion Γ₁ Γ₂) α :=
  fun _ h => Finset.mem_union_right _ h

/-- `BCValueEndableSource` is monotone in the validity context. -/
theorem BCValueEndableSource.mono_valid {Δ : TyVarCtx} {Γ Γv Γv' : BC.LftCtx}
    {Alpha : Finset Lifetime} {τ : BC.Ty} (hmap : ∀ α, BC.LftLive Γv α → BC.LftLive Γv' α)
    (h : BCValueEndableSource D Δ Γ Γv Alpha τ) : BCValueEndableSource D Δ Γ Γv' Alpha τ := by
  rcases h with ⟨Α, τ', hs, he, hl⟩ | hf | ⟨Α, τ', hs, hi⟩
  · exact .inl ⟨Α, τ', hs, he, hl.mono hmap⟩
  · exact .inr (.inl hf)
  · obtain ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, f, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hforget, hwff,
      hvalf, hnef, hτeq⟩ := hi
    refine .inr (.inr ⟨Α, τ', hs, T_b, Γd, hsh, αs, τs, Α_d, inside, f,
      ⟨h1, h2, h3, h4, fun α hα => ?_, fun v hv => (h6 v hv).mono hmap, h7⟩, hforget, hwff, hvalf,
      hnef, hτeq⟩)
    have := h5 α hα
    cases α with
    | none => trivial
    | some a => exact BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp this))

/-- **The kill-step of a mutable borrow below a root with endable evidence**, at a state `u` of the
    phase context `Ξ = kill(Γ, Α)`: the kill-step at the view, or a live lifetime `b ≤ α` of the
    evidence's bound. -/
theorem Env.killStep_of_rootEvidence {Γ Γv Ξ : BC.LftCtx} {Alpha : Finset Lifetime} {u : Env}
    (hK : Γ.kill Alpha = Ξ) (hwfK : Env.WellFormed D Δ Ξ u true)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hcl : Env.hctx Ξ u = Ξ)
    (hval : ∀ p ∈ u.bindings, p.2.AllValidLifetimes Γv)
    (hAD : ∀ p ∈ u.bindings, p.2.AnchorsDead Ξ) (hhv : ∀ η ∈ u.hidden, BC.LftLive Γv η)
    {pos : Nat} {b : BC.Binder} {root : Value} (hget : u.bindings[pos]? = some (b, root))
    (hev : root.EndableEvidence D Δ Γ Γv Alpha)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p ∨ ∃ b' : Option Lifetime, ¬ BC.LftDead Ξ b' ∧ BC.LftGe Ξ α b' := by
  subst hK
  have hD := hwfK.declsWf
  have hmem : (b, root) ∈ u.bindings := List.mem_of_getElem? hget
  have hwfb : ∀ p ∈ u.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ true := by
    have h := hwfK.bindingsWf
    rwa [hcl] at h
  have hlook : u.lookup pos = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead u ⟨pos, []⟩ root := .base hlook (.base rfl rfl)
  have henvT : EnvRead u ⟨pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hr
  have hw := Env.wellFormed_read_at hwfb henvT hD
  have hclK : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) u) (Γ.kill Alpha) := by
    rw [hcl]; exact BC.Ctx.Le.refl _
  have hmode := Env.readMode hwfK hclK (by rw [hcl]) (fun b v hm => hAD (b, v) hm)
  have hev' := Value.EndableEvidence.readOf hwfK hgroup (BC.Ctx.Le.refl _) (subset_refl _)
    hclK hmode (fun η hη => hcl ▸ Env.hidden_not_dead_hctx η hη) hhv hrootRead (hwfb _ hmem)
    (hval _ hmem) hev hr
  rcases hev'.forgettable_or_source hD hw ((hval _ hmem).read hr) with
    ⟨Αf, inside, Γf, hle', hf⟩ | hs
  · cases hf with
    | mutBorrow htarget hsub _ =>
        injection htarget
        subst_vars
        exact .inl (hsub.mono (hle'.kill _))
    | _ => simp only [reduceCtorEq] at *
  · exact BCValueEndableSource.killStep_or_live hD
      (by simpa only [Value.toBC] using (hw.weak hD).toBCWF)
      (by simpa only [Value.toBC] using (hw.weak hD).toBC_closed)
      (by simpa only [Value.toBC] using hs)


/-- The positions of the named roots of the current frame of `Ω` endable in `Ξ` (LLBCα
    `Value.Endable`): at a regular End every named root, at the relaxed End of
    Eval-CallPtr-Body-Return the endable entry roots. -/
def Env.endableRootPos (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Ω : Env) : Set Nat :=
  {pos | ∃ x v, Ω.curFrame.bindings[pos]? = some (.named x, v) ∧ v.Endable D Δ Ξ}

/-- The endable named roots are in `Env.endableRootPos`. -/
theorem Env.mem_endableRootPos {Ξ : BC.LftCtx} {Ω : Env} {pos : Nat} {x : String} {v : Value}
    (hm : Ω.curFrame.bindings[pos]? = some (.named x, v)) (he : v.Endable D Δ Ξ) :
    pos ∈ Env.endableRootPos D Δ Ξ Ω :=
  ⟨x, v, hm, he⟩

/-- **The endable source of the endable named roots after the batch of hard shared borrows**
    (`Env.ReorgInvariant.sourceAt_of_endable` at the entry, `Env.SourceAt.endHardShrBorrows`):
    the evidence `ReorgEnd.frozenKillSteps` reads for the named roots of `S`, at
    `S = Env.endableRootPos`. -/
theorem Env.ReorgInvariant.sourceAt_endableRoots_batch {Ω : Env} {Ω'_r : BC.Env}
    (hri : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden))
      (Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) := by
  have h₀ : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden))
      (Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) Ω := by
    refine hri.sourceAt_of_endable ?_
    intro pos x v hS hm
    obtain ⟨x', v', hm', hend⟩ := hS
    rw [hm] at hm'
    cases hm'
    exact hend
  intro pos x v hS hm
  exact Env.SourceAt.endHardShrBorrows hri.killSet_hidden
    (fun p hp => ⟨∅, hri.wellFormed.bindingsWf p (Env.mem_bindings_of_mem_curFrame hp)⟩)
    (fun _ hα => BC.LftDead.dead rfl hα) h₀ hS hm

end

end BorrowCheck.LLBCA

end

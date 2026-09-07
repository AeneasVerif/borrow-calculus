module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Pending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc

@[expose] public section

namespace BorrowCheck.LLBCA

def Env.AllNoHard
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.NoHardPending Alpha

private theorem Values.NoHardPending.set
    {Alpha : Finset Lifetime} {vs : List Value}
    {i : Nat} {v : Value}
    (h : Values.NoHardPending Alpha vs)
    (hi : i < vs.length) (hv : v.NoHardPending Alpha) :
    Values.NoHardPending Alpha (vs.set i v) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i =>
          exact ⟨h.1, ih h.2 (by simpa using hi)⟩

private theorem Value.NoHardPending.read
    {Alpha : Finset Lifetime} {v r : Value}
    {P : PathElems}
    (h : v.NoHardPending Alpha) (hread : Read v P r) :
    r.NoHardPending Alpha := by
  induction hread with
  | base hP hv =>
      subst hP
      subst hv
      exact h
  | var hv hP hinner ih =>
      subst hv
      exact ih h
  | derefBox hv hP hinner ih =>
      subst hv
      exact ih h
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      exact ih h.2
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      exact ih h
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      exact ih h
  | cyclicMutBorrow hv hP hinner ih =>
      subst hv
      exact ih h
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      exact ih h.2.2
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      exact ih h
  | bot hv hP hinner ih =>
      subst hv
      exact ih h
  | shrLoan hv hP hinner ih =>
      subst hv
      exact ih h
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hcomponent := Values.NoHardPending.get h _ hi
      rw [hget] at hcomponent
      exact ih hcomponent

  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hcomponent := Values.NoHardPending.get h _ hi
      rw [hget] at hcomponent
      exact ih hcomponent

theorem Env.AllNoHard.read
    {Alpha : Finset Lifetime} {Ω : Env}
    (h : Ω.AllNoHard Alpha)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.NoHardPending Alpha := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := h (b_mem, _) h_mem
      exact hroot.read hinner

private theorem Value.NoHardPending.write
    {Alpha : Finset Lifetime}
    {v new out : Value} {P : PathElems}
    (h : v.NoHardPending Alpha)
    (hnew : new.NoHardPending Alpha)
    (hwrite : Write v P new out) :
    out.NoHardPending Alpha := by
  induction hwrite with
  | base hP hout =>
      subst hout
      exact hnew
  | var hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | derefBox hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | derefMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨h.1, ih h.2 hnew⟩
  | deadMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | deadShrBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | virtualMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨h.1, h.2.1, ih h.2.2 hnew⟩
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | bot hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih h hnew
  | fieldTuple hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hcomponent := Values.NoHardPending.get h _ hi
      rw [hget] at hcomponent
      exact Values.NoHardPending.set h hi
        (ih hcomponent hnew)

  | fieldAdt hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hcomponent := Values.NoHardPending.get h _ hi
      rw [hget] at hcomponent
      exact Values.NoHardPending.set h hi
        (ih hcomponent hnew)

theorem EnvWrite.allValid
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hread : EnvRead Ω π old)
    (hnew : new.AllValidLifetimes Γ)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.AllValidLifetimes Γ Ω' := by
  cases hread with
  | base hlook hinner =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj
            (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hv⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hv
          have hrootValid :=
            hall b (List.mem_of_getElem? hget)
          have houtValid :=
            Value.AllValidLifetimes.write hrootValid hwrite hnew
          exact update_forall hget hall houtValid

theorem EnvWrite.allNoHard
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hall : Ω.AllNoHard Alpha)
    (hread : EnvRead Ω π old)
    (hnew : new.NoHardPending Alpha)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.AllNoHard Alpha := by
  cases hread with
  | base hlook hinner =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj
            (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hv⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hv
          have hrootHard :=
            hall b (List.mem_of_getElem? hget)
          have houtHard := hrootHard.write hnew hwrite
          exact update_forall hget hall houtHard

private theorem BC.LftDead.of_mem_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} (hα : BC.LftMem α Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  cases α with
  | none => simp [BC.LftMem] at hα
  | some α => exact BC.LftCtx.dead_killSet hα

inductive DirectSimpleEnd (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop where
  | deadMutBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {inner : Option Value},
      EnvRead Ω π (.deadMutBorrow α τ_p τ_c inner) →
      BC.LftMem α Alpha →
      EnvWrite Ω π (.deadMutBorrow none τ_p τ_c inner) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  | deadShrBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ : BC.Value} {inner : Option Value},
      EnvRead Ω π (.deadShrBorrow α τ inner) →
      BC.LftMem α Alpha →
      EnvWrite Ω π (.deadShrBorrow none τ inner) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  | shrBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      BC.LftMem α Alpha →
      BC.LftDead Γ α →
      BC.LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ P α₀ τ₀ none τ) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      BC.LftMem α Alpha →
      BC.LftDead Γ α →
      EnvWrite Ω π (.shrLoan vis ℓ none v) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  | mutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      BC.LftMem α Alpha →
      BC.LftDead Γ α →
      BC.LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p v) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  /-- A cyclic mutable borrow is a dead borrow, so — exactly like
      `deadMutBorrow` — its retained lifetime may simply be dropped to `∅`. -/
  | cyclicMutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {β : Option Lifetime} {τ_p τ_c : BC.Value} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v) →
      BC.LftMem β Alpha →
      EnvWrite Ω π (.cyclicMutBorrow ℓ none τ_p τ_c v) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  | fakeMutLoan : ∀ {π : Path} {α : Option Lifetime}
      {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      BC.LftMem α Alpha →
      BC.LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'
  /-- ReorgEnd-CyclicMutableLoan: a cyclic mutable loan stores no value, so its
      current lifetime may be dropped to `∅` as soon as it is dead, exactly like
      `shrLoan` / `fakeMutLoan`. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs) →
      BC.LftMem α Alpha →
      BC.LftDead Γ α →
      EnvWrite Ω π (.cyclicMutLoan vis ℓ none τ_f τs) Ω' →
      DirectSimpleEnd Γ Alpha Ω Ω'

def SimpleReorgEnd (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectSimpleEnd Γ Alpha) Ω Ω'

theorem DirectSimpleEnd.toDirect {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} (h : DirectSimpleEnd Γ Alpha Ω Ω') :
    DirectReorgEnd D Δ Γ Alpha Ω Ω' := by
  cases h with
  | deadMutBorrow hread hmem hwrite =>
      exact .deadMutBorrow hread hwrite
  | deadShrBorrow hread hmem hwrite =>
      exact .deadShrBorrow hread hwrite
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      exact .shrBorrowKeep hread hdead hlive hwrite
  | shrLoan hread hmem hdead hwrite =>
      exact .shrLoan hread hdead hwrite
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      exact .mutBorrowKeep hread hdead hlive hwrite
  | cyclicMutBorrowKeep hread hmem hwrite =>
      exact .cyclicMutBorrowKeep hread hwrite
  | fakeMutLoan hread hmem hdead hwrite =>
      exact .fakeMutLoan hread hdead hwrite
  | cyclicMutLoan hread hmem hdead hwrite =>
      exact .cyclicMutLoan hread hdead hwrite

theorem DirectSimpleEnd.allValid
    {Γ Γ' : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Alpha Ω Ω')
    (hall : Env.AllValidLifetimes Γ' Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  cases h with
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c inner
      have hold := hall.read hread
      have hnew :
          (Value.deadMutBorrow none τ_p τ_c inner).AllValidLifetimes Γ' := by
        cases inner with
        | none => exact ⟨trivial, hold.2.1, hold.2.2⟩
        | some v =>
            exact ⟨trivial, hold.2.1, hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ inner
      have hold := hall.read hread
      have hnew :
          (Value.deadShrBorrow none τ inner).AllValidLifetimes Γ' := by
        cases inner with
        | none => exact ⟨trivial, hold.2⟩
        | some v => exact ⟨trivial, hold.2.1, hold.2.2⟩
      exact hwrite.allValid hall hread hnew
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ P α₀ τ₀ α τ
      have hold := hall.read hread
      have hnew :
          (Value.shrBorrow ℓ P α₀ τ₀ none τ).AllValidLifetimes Γ' :=
        ⟨hold.1, hold.2.1, trivial, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α v
      have hold := hall.read hread
      have hnew :
          (Value.shrLoan vis ℓ none v).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2⟩
      exact hwrite.allValid hall hread hnew
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ β τ_p τ_c v
      have hold := hall.read hread
      have hnew :
          (Value.cyclicMutBorrow ℓ none τ_p τ_c v).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2.1, hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p v
      have hold := hall.read hread
      have hnew :
          (Value.mutBorrow ℓ α₀ none τ_p v).AllValidLifetimes Γ' :=
        ⟨hold.1, trivial, hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α v
      have hold := hall.read hread
      have hnew :
          (Value.fakeMutLoan none v).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2⟩
      exact hwrite.allValid hall hread hnew
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α τ_f τs
      have hold := hall.read hread
      have hnew :
          (Value.cyclicMutLoan vis ℓ none τ_f τs).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2⟩
      exact hwrite.allValid hall hread hnew
/-- **The *outer frames are frozen* invariant survives a simple end step.**

    Every `DirectSimpleEnd` rule replaces one optional lifetime by `∅` and
    rebuilds the value out of its own components, so — exactly as for
    `DirectSimpleEnd.allValid` — it preserves `all_valid_lifetimes` at *any*
    context, in particular at the frozen one
    (`doc/Proofs/llbca.typ`, § Environments). -/
theorem DirectSimpleEnd.outerFramesFrozen
    {Γ Γ' : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Alpha Ω Ω')
    (hfrozen : Env.OuterFramesFrozen Γ' Ω) :
    Env.OuterFramesFrozen Γ' Ω' := by
  cases h with
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c inner
      refine hfrozen.envWrite hread hwrite (fun hold => ?_)
      cases inner with
      | none => exact ⟨trivial, hold.2.1, hold.2.2⟩
      | some v => exact ⟨trivial, hold.2.1, hold.2.2.1, hold.2.2.2⟩
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ inner
      refine hfrozen.envWrite hread hwrite (fun hold => ?_)
      cases inner with
      | none => exact ⟨trivial, hold.2⟩
      | some v => exact ⟨trivial, hold.2.1, hold.2.2⟩
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ P α₀ τ₀ α τ
      exact hfrozen.envWrite hread hwrite
        (fun hold => ⟨hold.1, hold.2.1, trivial, hold.2.2.2⟩)
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α v
      exact hfrozen.envWrite hread hwrite
        (fun hold => ⟨trivial, hold.2⟩)
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p v
      exact hfrozen.envWrite hread hwrite
        (fun hold => ⟨hold.1, trivial, hold.2.2.1, hold.2.2.2⟩)
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ β τ_p τ_c v
      exact hfrozen.envWrite hread hwrite
        (fun hold => ⟨trivial, hold.2.1, hold.2.2.1, hold.2.2.2⟩)
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α v
      exact hfrozen.envWrite hread hwrite
        (fun hold => ⟨trivial, hold.2⟩)
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α τ_f τs
      exact hfrozen.envWrite hread hwrite
        (fun hold => ⟨trivial, hold.2⟩)

/-- A simple end step drops a lifetime to `∅` and never introduces a new loan or
    borrow, so it cannot create a hard obligation. This is what lets
    `Env.ReorgInvariant.end_virtualMutLoan` follow its hard step by a local
    cleanup run without losing the strict `Env.hardCount` decrease. -/
private theorem DirectSimpleEnd.hardCount_le
    {Γ : BC.LftCtx} {Alpha Alpha' : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Alpha Ω Ω') :
    Ω'.hardCount Alpha' ≤ Ω.hardCount Alpha' := by
  cases h with
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c inner
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      cases inner with
      | none => simp only [Value.hardCount] at hbalance; omega
      | some w => simp only [Value.hardCount] at hbalance; omega
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ inner
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      cases inner with
      | none => simp only [Value.hardCount] at hbalance; omega
      | some w => simp only [Value.hardCount] at hbalance; omega
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      simp only [Value.hardCount] at hbalance
      omega
  | shrLoan hread hmem hdead hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      simp only [Value.hardCount] at hbalance
      omega
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      simp only [Value.hardCount] at hbalance
      omega
  | cyclicMutBorrowKeep hread hmem hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      simp only [Value.hardCount] at hbalance
      omega
  | fakeMutLoan hread hmem hdead hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      simp only [Value.hardCount] at hbalance
      omega
  | cyclicMutLoan hread hmem hdead hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Alpha := Alpha') hread hwrite
      simp [Value.hardCount, BC.LftMem] at hbalance
      omega

theorem SimpleReorgEnd.hardCount_le
    {Γ : BC.LftCtx} {Alpha Alpha' : Finset Lifetime}
    {Ω Ω' : Env}
    (h : SimpleReorgEnd Γ Alpha Ω Ω') :
    Ω'.hardCount Alpha' ≤ Ω.hardCount Alpha' := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail hprefix hlast ih =>
      exact Nat.le_trans hlast.hardCount_le ih

theorem SimpleReorgEnd.allValid
    {Γ Γ' : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : SimpleReorgEnd Γ Alpha Ω Ω')
    (hall : Env.AllValidLifetimes Γ' Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  induction h with
  | refl => exact hall
  | tail hprefix hlast ih =>
      exact hlast.allValid ih
theorem SimpleReorgEnd.toReorgEnd {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} (h : SimpleReorgEnd Γ Alpha Ω Ω') :
    ReorgEnd D Δ Γ Alpha Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hsteps hstep ih =>
      exact ih.trans (.single hstep.toDirect)

private theorem Env.simpleEndStep
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hhard : Ω.AllNoHard Alpha)
    (hpos : 0 < Ω.pendingCount Alpha) :
    ∃ Ω',
      DirectSimpleEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Ω'.AllNoHard Alpha ∧
      Ω'.pendingCount Alpha < Ω.pendingCount Alpha := by
  obtain ⟨π, r, hread, hpending, hfree⟩ :=
    Env.pendingCount_pos_ready_read hpos
  have hvalid := hall.read hread
  have hnoHard := hhard.read hread
  cases hpending with
  | mutLoanFixed hr hα =>
      subst hr
      exact (hnoHard.1 hα).elim
  | mutLoanCurrent hr hα =>
      subst hr
      exact (hnoHard.2 hα).elim
  | mutBorrowFixed hr hα =>
      subst hr
      exact (hnoHard.1 hα).elim
  | mutBorrowCurrent hr hα =>
      rename_i ℓ α₀ α τ_p v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .mutBorrow ℓ α₀ none τ_p v)
      have hnewValid :
          (Value.mutBorrow ℓ α₀ none τ_p v).AllValidLifetimes Γ :=
        ⟨hvalid.1, trivial, hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.mutBorrow ℓ α₀ none τ_p v).NoHardPending Alpha :=
        hnoHard
      exact ⟨Ω',
        .mutBorrowKeep hread hα
          (BC.LftDead.of_mem_killSet hα)
          ⟨hvalid.1, hnoHard.1⟩ hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftMem] at hα
          | some α =>
              change α ∈ Alpha at hα
              simp only [Value.pendingCount, BC.LftMem,
                hα, ↓reduceIte]
              omega)⟩
  | deadMutBorrow hr hα =>
      rename_i α τ_p τ_c inner
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .deadMutBorrow none τ_p τ_c inner)
      have hnewValid :
          (Value.deadMutBorrow none τ_p τ_c inner).AllValidLifetimes Γ := by
        cases inner with
        | none => exact ⟨trivial, hvalid.2.1, hvalid.2.2⟩
        | some v =>
            exact ⟨trivial, hvalid.2.1,
              hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.deadMutBorrow none τ_p τ_c inner).NoHardPending Alpha :=
        by
          cases inner with
          | none => exact hnoHard
          | some v => exact hnoHard
      exact ⟨Ω', .deadMutBorrow hread hα hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftMem] at hα
          | some α =>
              change α ∈ Alpha at hα
              cases inner with
              | none =>
                  simp only [Value.pendingCount, BC.LftMem,
                    hα, ↓reduceIte]
                  omega
              | some v =>
                  simp only [Value.pendingCount, BC.LftMem,
                    hα, ↓reduceIte]
                  omega)⟩
  | cyclicMutLoan hr hα =>
      subst hr
      exact (hnoHard hα).elim
  | cyclicMutBorrow hr hα =>
      /- ReorgEnd-CyclicMutableBorrow-Keep: a cyclic mutable borrow is a dead
         borrow, so its retained lifetime may simply be dropped to `∅`, exactly
         as `ReorgEnd-DeadMutableBorrow` does. -/
      rename_i ℓ β τ_p τ_c v_c
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .cyclicMutBorrow ℓ none τ_p τ_c v_c)
      have hnewValid :
          (Value.cyclicMutBorrow ℓ none τ_p τ_c v_c).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.cyclicMutBorrow ℓ none τ_p τ_c v_c).NoHardPending Alpha :=
        hnoHard
      exact ⟨Ω', .cyclicMutBorrowKeep hread hα hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases β with
          | none => simp [BC.LftMem] at hα
          | some β =>
              change β ∈ Alpha at hα
              simp only [Value.pendingCount, BC.LftMem,
                hα, ↓reduceIte]
              omega)⟩
  | virtualMutLoanFixed hr hα =>
      subst hr
      exact (hnoHard.1 hα).elim
  | virtualMutLoanCurrent hr hα =>
      subst hr
      exact (hnoHard.2.1 hα).elim
  | fakeMutLoan hr hα =>
      rename_i α v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .fakeMutLoan none v)
      have hnewValid :
          (Value.fakeMutLoan none v).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2⟩
      have hnewHard :
          (Value.fakeMutLoan none v).NoHardPending Alpha :=
        hnoHard
      exact ⟨Ω', .fakeMutLoan hread hα
          (BC.LftDead.of_mem_killSet hα) hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftMem] at hα
          | some α =>
              change α ∈ Alpha at hα
              simp only [Value.pendingCount, BC.LftMem,
                hα, ↓reduceIte]
              omega)⟩
  | shrLoan hr hα =>
      rename_i vis ℓ α v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .shrLoan vis ℓ none v)
      have hnewValid :
          (Value.shrLoan vis ℓ none v).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2⟩
      have hnewHard :
          (Value.shrLoan vis ℓ none v).NoHardPending Alpha :=
        hnoHard
      exact ⟨Ω', .shrLoan hread hα
          (BC.LftDead.of_mem_killSet hα) hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftMem] at hα
          | some α =>
              change α ∈ Alpha at hα
              simp only [Value.pendingCount, BC.LftMem,
                hα, ↓reduceIte]
              omega)⟩
  | shrBorrowFixed hr hα =>
      subst hr
      exact (hnoHard hα).elim
  | shrBorrowCurrent hr hα =>
      rename_i ℓ P α₀ τ₀ α τ
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .shrBorrow ℓ P α₀ τ₀ none τ)
      have hnewValid :
          (Value.shrBorrow ℓ P α₀ τ₀ none τ).AllValidLifetimes Γ :=
        ⟨hvalid.1, hvalid.2.1, trivial, hvalid.2.2.2⟩
      have hnewHard :
          (Value.shrBorrow ℓ P α₀ τ₀ none τ).NoHardPending Alpha :=
        hnoHard
      exact ⟨Ω',
        .shrBorrowKeep hread hα
          (BC.LftDead.of_mem_killSet hα)
          ⟨hvalid.1, hnoHard⟩ hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftMem] at hα
          | some α =>
              change α ∈ Alpha at hα
              simp only [Value.pendingCount, BC.LftMem,
                hα, ↓reduceIte]
              omega)⟩
  | deadShrBorrow hr hα =>
      rename_i α τ inner
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .deadShrBorrow none τ inner)
      have hnewValid :
          (Value.deadShrBorrow none τ inner).AllValidLifetimes Γ := by
        cases inner with
        | none => exact ⟨trivial, hvalid.2⟩
        | some v => exact ⟨trivial, hvalid.2.1, hvalid.2.2⟩
      have hnewHard :
          (Value.deadShrBorrow none τ inner).NoHardPending Alpha := by
        cases inner with
        | none => exact hnoHard
        | some v => exact hnoHard
      exact ⟨Ω', .deadShrBorrow hread hα hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Alpha := Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftMem] at hα
          | some α =>
              change α ∈ Alpha at hα
              cases inner with
              | none =>
                  simp only [Value.pendingCount, BC.LftMem,
                    hα, ↓reduceIte]
                  omega
              | some v =>
                  simp only [Value.pendingCount, BC.LftMem,
                    hα, ↓reduceIte]
                  omega)⟩

theorem Env.simpleEndRun
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hhard : Ω.AllNoHard Alpha) :
    ∃ Ω',
      SimpleReorgEnd (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Ω'.AllNoHard Alpha ∧
      Ω'.noLifetimeFor Alpha := by
  induction hmeasure : Ω.pendingCount Alpha using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hz : Ω.pendingCount Alpha = 0
    · exact ⟨Ω, Relation.ReflTransGen.refl, hall, hhard,
        Env.pendingCount_eq_zero.mp hz⟩
    · have hpos : 0 < Ω.pendingCount Alpha :=
        Nat.pos_of_ne_zero hz
      obtain ⟨Ω₁, hstep, hall₁, hhard₁, hlt⟩ :=
        Env.simpleEndStep hall hhard hpos
      obtain ⟨Ω', hsteps, hall', hhard', hnone⟩ :=
        ih (Ω₁.pendingCount Alpha) (by omega)
          hall₁ hhard₁ rfl
      exact ⟨Ω',
        Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single hstep) hsteps,
        hall', hhard', hnone⟩

end BorrowCheck.LLBCA

end

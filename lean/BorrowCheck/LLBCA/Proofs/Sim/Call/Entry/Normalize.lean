module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Symbols

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem killSet_empty (Γ : BC.LftCtx) : Γ.killSet ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

/-- An unsealed LLBCα context whose hidden lifetimes are live is unchanged by
    ending no lifetime. -/
theorem LftCtx.killSet_empty_eq {Γ : LftCtx} (hhid : Γ.hidden ⊆ Γ.live)
    (hseal : Γ.sealed = false) : Γ.killSet ∅ = Γ := by
  obtain ⟨Γb, H, s⟩ := Γ
  simp only at hhid hseal
  subst hseal
  simp only [LftCtx.killSet, killSet_empty, Finset.inter_eq_left.mpr hhid]

/-- A live lifetime that is not hidden is live in the BC view. -/
theorem LftCtx.mem_toBC_live {Γ : LftCtx} {α : Lifetime} (h : α ∈ Γ.live)
    (hn : α ∉ Γ.hidden) : α ∈ Γ.toBC.live := by
  unfold LftCtx.toBC bcLftCtxRecord
  split
  · exact Finset.mem_sdiff.mpr ⟨h, hn⟩
  · exact h

theorem noOutliveFrozen_empty (Γ : BC.LftCtx) : BC.NoOutliveFrozen Γ ∅ := by
  rw [BC.NoOutliveFrozen, killSet_empty]
  rintro ⟨α, hα, hdead⟩
  exact hdead.not_live (Γ.frozenLive hα)

mutual
/-- `endable_dying` only constrains heads whose concrete lifetime is dead, and
    `no_lifetime(Γ, v)` makes every such lifetime live. -/
private theorem Value.endableDying_of_noLifetimeFor {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ {Α : BC.LftSet} (v : Value), v.noLifetimeFor Γ →
      v.EndableDying D Δ Γ Α
  | _, .lit _ _, _ => by simp only [Value.EndableDying]
  | _, .var _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h
  | _, .tuple vs, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Values.endableDying_of_noLifetimeFor vs h
  | _, .mutLoan _ _ _ _ _ _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact fun hd => absurd h.1 hd.not_live
  | _, .mutBorrow _ _ _ _ _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact ⟨fun hd => absurd h.1 hd.not_live,
        Value.endableDying_of_noLifetimeFor v h.2.2⟩
  | _, .deadMutBorrow .., _ => by simp only [Value.EndableDying]
  | _, .cyclicMutLoan .., _ => by simp only [Value.EndableDying]
  | _, .cyclicMutBorrow _ _ _ _ _ _ _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2
  | _, .virtualMutLoan _ _ v _ _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2.2
  | _, .fakeMutLoan _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2
  | _, .shrLoan _ _ _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2
  | _, .shrBorrow .., _ => by simp only [Value.EndableDying]
  | _, .deadShrBorrow .., _ => by simp only [Value.EndableDying]
  | _, .resBorrow .., h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact ⟨fun hd => absurd h.1 hd.not_live, fun hd => absurd h.2.2.1 hd.not_live⟩
  | _, .activatedResBorrow _ _ _ _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2.2
  | _, .cyclicResBorrow .., h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact fun hd => absurd h.1 hd.not_live
  | _, .resLoan _ _ _ _ _ v _ _ _ _ _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact ⟨fun hd => absurd h.1 hd.2.not_live, fun hd => absurd h.2.2.1 hd.not_live,
        Value.endableDying_of_noLifetimeFor v h.2.2.2.2⟩
  | _, .activatedResLoan _ _ _ _ _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2.2
  | _, .cyclicResLoan _ _ _ _ _ _ _ v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact ⟨fun hd => absurd h.1 hd.not_live, Value.endableDying_of_noLifetimeFor v h.2.2⟩
  | _, .box v, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h
  | _, .adt _ _ _ _ _ vs _ _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Values.endableDying_of_noLifetimeFor vs h.1
  | _, .bot none _, _ => by simp only [Value.EndableDying]
  | _, .bot (some v) _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h
  | _, .fnPtr .., _ => by simp only [Value.EndableDying]
  | _, .ifThenElse _ _ v _ _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h

private theorem Values.endableDying_of_noLifetimeFor {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ {Α : BC.LftSet} (vs : List Value), (∀ v ∈ vs, v.noLifetimeFor Γ) →
      Values.EndableDying D Δ Γ Α vs
  | _, [], _ => by simp only [Values.EndableDying]
  | _, v :: vs, h => by
      simp only [Values.EndableDying]
      exact ⟨Value.endableDying_of_noLifetimeFor v (h v (List.mem_cons_self ..)),
        Values.endableDying_of_noLifetimeFor vs (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩
end

/-- Empty-seed ending can normalize metadata without a source simulation
    invariant. Endability of the dying borrows is vacuous because no concrete
    lifetime is dead; phase-exit cleanliness is still a real premise. -/
theorem reorg_empty_ending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env}
    (hhidLive : Γ.hidden ⊆ Γ.live) (hseal : Γ.sealed = false)
    (hnone : Ω.noLifetimeFor Γ) (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' := by
  have hk : Γ.killSet ∅ = Γ := LftCtx.killSet_empty_eq hhidLive hseal
  have hendableTarget : Env.EndableDying D Δ (Γ.killSet ∅) Ω := by
    rw [hk]
    intro p hp
    exact Value.endableDying_of_noLifetimeFor p.2 (hnone p hp)
  apply Relation.ReflTransGen.single
  refine .endLifetimes (Α := ∅) (Ω_e := Ω) (noOutliveFrozen_empty Γ)
    (Finset.empty_inter _) hendableTarget hk.symm ?_ ?_ hclosed ?_
  · exact Relation.ReflTransGen.refl
  · rw [hk]
    exact hnone
  · rw [hk]
    exact hend

/-- Lift the exact BC ending and discharge every additional operational gate.
    Hereditary weak WF excludes malformed raw ADTs, including hidden bindings.
    The result is a legal reorganization, not just an unrelated normalized image. -/
theorem normalize_with_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hhidLive : Γ.hidden ⊆ Γ.live) (hseal : Γ.sealed = false)
    (hweak : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hnone : Ω.noLifetimeFor Γ) (hclosed : Ω.ClosedCycles)
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω'_r)
    (hD : D.WellFormed := by assumption) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧
      Env.EndLifetimes D Γ Ω Ω' ∧ Ω'.toBC = Ω'_r := by
  obtain ⟨Ω', hmeta, himage⟩ := Env.endLifetimes_lift hweak hnone hend
  exact ⟨Ω', reorg_empty_ending hhidLive hseal hnone hclosed hmeta, hmeta, himage⟩

/-- Normalize raw call-entry annotations into the unchanged full invariant.
    Endability is an operational obligation, not inferred from metadata
    existence. No source outer-frame invariant is assumed. -/
theorem normalize_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω)
    (hdrop : Env.AnonDroppable D Δ Γ.freeze Ω)
    (hnone : Ω.noLifetimeFor Γ.freeze) (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhid : Env.HiddenWf Γ.freeze Ω)
    (hview : Env.OuterFramesViewFrozen Γ.freeze Ω)
    (hkept : Env.OuterFramesInitsKept Γ.freeze Ω)
    (hend : BC.Env.EndLifetimes D Γ.freeze Ω.toBC Ω'_r) :
    ∃ Ω', Reorg D Δ Γ.freeze Ω Γ.freeze Ω' ∧
      Env.SimInvariant D Δ Γ.freeze [] Ω' ∧
      Env.EndLifetimes D Γ.freeze Ω Ω' ∧ Ω'.toBC = Ω'_r := by
  have hk : Γ.freeze.killSet ∅ = Γ.freeze := LftCtx.killSet_empty_eq hhid.1.1 rfl
  obtain ⟨Ω', hreorg, hmeta, himage⟩ :=
    normalize_with_image hhid.1.1 rfl
      (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf)
      hnone hclosed hend hwf.declsWf
  have hview' : Env.OuterFramesViewFrozen (Γ.freeze.killSet ∅) Ω' :=
    Env.OuterFramesViewFrozen.of_metadataEnding_entry (by rw [hk]; exact hwf)
      (by rw [hk]; exact hnone) (by rw [hk]; exact hmeta) (by rw [hk]; exact hview)
  have hkept' : Env.OuterFramesInitsKept (Γ.freeze.killSet ∅) Ω' :=
    Env.OuterFramesInitsKept.of_metadataEnding (by rw [hk]; exact hnone)
      (by rw [hk]; exact hmeta) (by rw [hk]; exact hkept)
  have hinv := Env.SimInvariant.of_metadataEnding (Γ := Γ.freeze) (Alpha := ∅)
    (by rw [hk]; exact hwf) (by rw [hk]; exact hdrop) hclosed hacyc (by rw [hk]; exact hnone)
    (by rw [hk]; exact hmeta) (by rw [hk]; exact hhid) hview' hkept'
  rw [hk] at hinv
  exact ⟨Ω', hreorg, hinv, hmeta, himage⟩

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

/-- Every block form admits a legal prefix by composing its initial Reorg.
    Fuel, syntax and the final outcome are unchanged. -/
theorem EvalBlock.reorg_prefix {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (hprefix : Reorg D Δ Γ Ω Γ' Ω') (hbody : EvalBlock D Δ Γ' Ω' n b o) :
    EvalBlock D Δ Γ Ω n b o := by
  cases hbody with
  | empty hb hr ho => exact .empty hb (hprefix.trans hr) ho
  | seqContinue hb hr hs ht => exact .seqContinue hb (hprefix.trans hr) hs ht
  | seqExit hb hr hs ho => exact .seqExit hb (hprefix.trans hr) hs ho

private theorem operandWithSymbols_id (op : BC.Operand) :
    operandWithSymbols id op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbols id op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbols id) = ops)
    (t := op)
  case move | copy | lit => intros; simp only [operandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbols, ih]
  case cons =>
    intro T c τs ops ih
    simp only [operandWithSymbols, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbols_id (rv : BC.Rvalue) :
    rvalueWithSymbols id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | binOp op a b | cast a τ =>
      simp only [rvalueWithSymbols, operandWithSymbols_id]
  | mutBorrow | shrBorrow | resBorrow | fnPtr => rfl

mutual
private theorem statementWithSymbols_id (s : BC.Statement) :
    statementWithSymbols id s = s := by
  cases s with
  | assign p rv => simp only [statementWithSymbols, rvalueWithSymbols_id]
  | abort | free | «return» | «break» | «continue» | nop =>
      simp only [statementWithSymbols]
  | call p f αs τs ops =>
      have htypes : BC.Value.substSymbols id = id :=
        funext BC.Value.substSymbols_id
      have hops : operandWithSymbols id = id := funext operandWithSymbols_id
      simp only [statementWithSymbols, htypes, hops, List.map_id]
  | callPtr p op ops =>
      have hops : operandWithSymbols id = id := funext operandWithSymbols_id
      simp only [statementWithSymbols, hops, List.map_id, id]
  | switch p bs fallback =>
      rw [statementWithSymbols, literalBranchesWithSymbols_id bs,
        fallbackWithSymbols_id fallback]
  | «match» p bs =>
      rw [statementWithSymbols, constructorBranchesWithSymbols_id bs]
  | loop b => rw [statementWithSymbols, blockWithSymbols_id b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbols_id (b : BC.Block) :
    blockWithSymbols id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbols, statementWithSymbols_id s, blockWithSymbols_id b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbols_id (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchesWithSymbols id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchesWithSymbols]
      congr
      funext k h
      exact blockWithSymbols_id (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbols_id (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchesWithSymbols id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchesWithSymbols]
      congr
      funext k h
      exact blockWithSymbols_id (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbols_id (fallback : Option BC.Block) :
    fallbackWithSymbols id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbols, blockWithSymbols_id b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

/-- Apply the unchanged body simulation contract only after a legal prefix
    has established its actual source invariant and exact BC input. -/
theorem evalBlock_of_normalized_simulation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} {n : Nat} {b : BC.Block}
    {Out : Set BC.Outcome}
    (hprefix : Reorg D Δ Γ Ω Γ' Ω') (hseal : Γ'.sealed = false)
    (hinv : Env.SimInvariant D Δ Γ' [] Ω')
    (hbc : BC.EvalBlock D Δ.toBC Γ'.toBC Ω'.toBC b Out)
    (hbody : BlockSim D Δ Γ' n Ω' b) :
    ∃ out, EvalBlock D Δ Γ Ω n b out ∧ Outcome.Sim D Δ Out out := by
  have hbc' : BC.EvalBlock D Δ.toBC Γ'.toBC (Ω'.toBCWithSymbols id)
      (blockWithSymbols id b) Out := by
    simpa only [Env.toBCWithSymbols_id, blockWithSymbols_id] using hbc
  obtain ⟨out, heval, hout⟩ := hbody id Function.injective_id hseal hinv Out hbc'
  exact ⟨out, heval.reorg_prefix hprefix, hout⟩

/-- Use the ordinary lower-fuel block contract after a legal call-entry
    normalization. The resulting evaluation starts at the original raw frame,
    not at a silently substituted source environment. -/
theorem Call.body_sim_of_normalizable_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω'_r : BC.Env} {n : Nat} {b : BC.Block}
    {Out : Set BC.Outcome}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω)
    (hdrop : Env.AnonDroppable D Δ Γ.freeze Ω)
    (hnone : Ω.noLifetimeFor Γ.freeze) (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhid : Env.HiddenWf Γ.freeze Ω)
    (hview : Env.OuterFramesViewFrozen Γ.freeze Ω)
    (hkept : Env.OuterFramesInitsKept Γ.freeze Ω)
    (hend : BC.Env.EndLifetimes D Γ.freeze Ω.toBC Ω'_r)
    (hbc : BC.EvalBlock D Δ.toBC Γ.freeze.toBC Ω'_r b Out)
    (hbody : ∀ Ω', BlockSim D Δ Γ.freeze n Ω' b) :
    ∃ out, EvalBlock D Δ Γ.freeze Ω n b out ∧ Outcome.Sim D Δ Out out := by
  obtain ⟨Ω', hreorg, hinv, hmeta, himage⟩ :=
    normalize_entry hwf hdrop hnone hclosed hacyc hhid hview hkept hend
  have hbc' : BC.EvalBlock D Δ.toBC Γ.freeze.toBC Ω'.toBC b Out := by
    rw [himage]
    exact hbc
  exact evalBlock_of_normalized_simulation hreorg rfl hinv hbc' (hbody Ω')

end BorrowCheck.LLBCA

end

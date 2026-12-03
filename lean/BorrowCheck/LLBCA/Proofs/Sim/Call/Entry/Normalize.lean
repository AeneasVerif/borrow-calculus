module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Symbols
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem killSet_empty (Γ : BC.LftCtx) : Γ.kill ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]

theorem noOutliveFrozen_empty (Γ : BC.LftCtx) : BC.NoOutliveFrozen Γ ∅ := by
  rw [BC.NoOutliveFrozen, killSet_empty]
  exact fun α hα => Γ.frozenLive hα

mutual
/-- `endable_dying` only constrains heads whose concrete lifetime is dead, and
    `no_lifetime(Γ, v)` makes every such lifetime live. -/
private theorem Value.endableDying_of_noLifetimeFor {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} :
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
  | _, .deadMutBorrow _ _ _ _ _ none, _ => by simp only [Value.EndableDying]
  | _, .deadMutBorrow _ _ _ _ _ (some v), h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2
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
  | _, .deadShrBorrow _ _ _ none, _ => by simp only [Value.EndableDying]
  | _, .deadShrBorrow _ _ _ (some v), h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Value.endableDying_of_noLifetimeFor v h.2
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
  | _, .adt _ _ _ _ _ vs, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Values.endableDying_of_noLifetimeFor vs h
  | _, .variants _ _ _ vs _, h => by
      simp only [Value.noLifetimeFor] at h
      simp only [Value.EndableDying]
      exact Values.endableDying_of_noLifetimeFor vs h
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
    {Γ : BC.LftCtx} :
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
theorem reorg_empty_ending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hnone : Ω.noLifetimeFor Γ) (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' := by
  have hendableTarget : Env.EndableDying D Δ (Γ.kill ∅) Ω := by
    rw [killSet_empty]
    intro p hp
    exact Value.endableDying_of_noLifetimeFor p.2 (hnone p hp)
  apply Reorg.single
  refine .endLifetimes (Α := ∅) (Ω_e := Ω) (noOutliveFrozen_empty Γ)
    hendableTarget (killSet_empty Γ).symm ?_ ?_ hclosed ?_
  · exact Relation.ReflTransGen.refl
  · simpa only [killSet_empty] using hnone
  · simpa only [killSet_empty] using hend

/-- Lift the exact BC ending and discharge every additional operational gate.
    Hereditary weak WF excludes malformed raw ADTs, including hidden bindings.
    The result is a legal reorganization, not just an unrelated normalized image. -/
theorem normalize_with_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hweak : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hnone : Ω.noLifetimeFor Γ) (hclosed : Ω.ClosedCycles)
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω'_r)
    (hD : D.WellFormed := by assumption) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧
      Env.EndLifetimes D Γ Ω Ω' ∧ Ω'.toBC = Ω'_r := by
  obtain ⟨Ω', hmeta, himage⟩ := Env.endLifetimes_lift hweak hnone hend
  exact ⟨Ω', reorg_empty_ending hnone hclosed hmeta, hmeta, himage⟩

/-- Normalize raw call-entry annotations into the unchanged full invariant.
    Endability is an operational obligation, not inferred from metadata
    existence. No source outer-frame invariant is assumed. -/
theorem normalize_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω)
    (hdrop : Env.AnonDroppable D Δ Γ.freeze Ω)
    (hnone : Ω.noLifetimeFor Γ.freeze) (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hend : BC.Env.EndLifetimes D Γ.freeze Ω.toBC Ω'_r) :
    ∃ Ω', Reorg D Δ Γ.freeze Ω Γ.freeze Ω' ∧
      Env.SimInvariant D Δ Γ.freeze [] Ω' ∧
      Env.EndLifetimes D Γ.freeze Ω Ω' ∧ Ω'.toBC = Ω'_r := by
  obtain ⟨Ω', hreorg, hmeta, himage⟩ :=
    normalize_with_image
      (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf)
      hnone hclosed hend hwf.declsWf
  have hwf₀ : Env.WellFormedAndLive D Δ (Γ.freeze.kill ∅) Ω := by
    simpa only [killSet_empty] using hwf
  have hdrop₀ : Env.AnonDroppable D Δ (Γ.freeze.kill ∅) Ω := by
    rw [killSet_empty]
    exact hdrop
  have hnone₀ : Ω.noLifetimeFor (Γ.freeze.kill ∅) := by
    simpa only [killSet_empty] using hnone
  have hmeta₀ : Env.EndLifetimes D (Γ.freeze.kill ∅) Ω Ω' := by
    simpa only [killSet_empty] using hmeta
  have hfrozen : ∀ α, BC.LftLive (Γ.freeze.kill ∅) α →
      α ∈ (Γ.freeze.kill ∅).frozen := by
    simp only [killSet_empty, BC.LftLive, BC.LftCtx.freeze]
    intro α hα
    exact Finset.mem_union_left _ hα
  have hinv := Env.SimInvariant.of_metadataEnding
    hwf₀ hdrop₀ hclosed hacyc hnone₀ hmeta₀ hfrozen
  have hinv' : Env.SimInvariant D Δ Γ.freeze [] Ω' := by
    simpa only [BC.LftCtx.endLifetimes, killSet_empty] using hinv
  exact ⟨Ω', hreorg, hinv', hmeta, himage⟩

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

/-- Every block form admits a legal prefix by composing its initial Reorg.
    Fuel, syntax and the final outcome are unchanged. -/
theorem EvalBlock.reorg_prefix {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (hprefix : Reorg D Δ Γ Ω Γ' Ω') (hbody : EvalBlock D Δ Γ' Ω' n b o) :
    EvalBlock D Δ Γ Ω n b o := by
  cases hbody with
  | empty hb hr ho => exact .empty hb (hprefix.trans hr) ho
  | seqContinue hb hr hs ht => exact .seqContinue hb (hprefix.trans hr) hs ht
  | seqExit hb hr hs ho => exact .seqExit hb (hprefix.trans hr) hs ho

private theorem operandWithSymbolicIds_id (op : BC.Operand) :
    operandWithSymbolicIds id op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbolicIds id op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbolicIds id) = ops)
    (t := op)
  case move | copy | lit => intros; simp only [operandWithSymbolicIds]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbolicIds, ih]
  case cons =>
    intro T c τs ops ih
    simp only [operandWithSymbolicIds, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbolicIds_id (rv : BC.Rvalue) :
    rvalueWithSymbolicIds id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | binOp op a b | cast a τ =>
      simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_id]
  | mutBorrow | shrBorrow | resBorrow | fnPtr => rfl

mutual
private theorem statementWithSymbolicIds_id (s : BC.Statement) :
    statementWithSymbolicIds id s = s := by
  cases s with
  | assign p rv => simp only [statementWithSymbolicIds, rvalueWithSymbolicIds_id]
  | abort | free | «return» | «break» | «continue» | nop =>
      simp only [statementWithSymbolicIds]
  | call p f αs τs ops =>
      have htypes : BC.Ty.substSymbolicIds id = id :=
        funext BC.Ty.substSymbolicIds_id
      have hops : operandWithSymbolicIds id = id := funext operandWithSymbolicIds_id
      simp only [statementWithSymbolicIds, htypes, hops, List.map_id]
  | callPtr p op ops =>
      have hops : operandWithSymbolicIds id = id := funext operandWithSymbolicIds_id
      simp only [statementWithSymbolicIds, hops, List.map_id, id]
  | switch p bs fallback =>
      rw [statementWithSymbolicIds, literalBranchesWithSymbolicIds_id bs,
        fallbackWithSymbolicIds_id fallback]
  | «match» p bs =>
      rw [statementWithSymbolicIds, constructorBranchesWithSymbolicIds_id bs]
  | loop b => rw [statementWithSymbolicIds, blockWithSymbolicIds_id b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbolicIds_id (b : BC.Block) :
    blockWithSymbolicIds id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbolicIds, statementWithSymbolicIds_id s, blockWithSymbolicIds_id b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbolicIds_id (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchesWithSymbolicIds id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchesWithSymbolicIds]
      congr
      funext k h
      exact blockWithSymbolicIds_id (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbolicIds_id (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchesWithSymbolicIds id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchesWithSymbolicIds]
      congr
      funext k h
      exact blockWithSymbolicIds_id (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbolicIds_id (fallback : Option BC.Block) :
    fallbackWithSymbolicIds id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbolicIds, blockWithSymbolicIds_id b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

/-- Apply the unchanged body simulation contract only after a legal prefix
    has established its actual source invariant and exact BC input. -/
theorem evalBlock_of_normalized_simulation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {n : Nat} {b : BC.Block}
    {Out : Set BC.Outcome}
    (hprefix : Reorg D Δ Γ Ω Γ' Ω')
    (hinv : Env.SimInvariant D Δ Γ' [] Ω')
    (hbc : BC.EvalBlock D Δ.toBC Γ' Ω'.toBC b Out)
    (hbody : BlockSim D Δ Γ' n Ω' b) :
    ∃ out, EvalBlock D Δ Γ Ω n b out ∧ Outcome.Sim D Δ Out out := by
  have hbc' : BC.EvalBlock D Δ.toBC Γ' (Ω'.toBCWithSymbolicIds id)
      (blockWithSymbolicIds id b) Out := by
    simpa only [Env.toBCWithSymbolicIds_id, blockWithSymbolicIds_id] using hbc
  obtain ⟨out, heval, hout⟩ := hbody id Function.injective_id hinv Out hbc'
  exact ⟨out, heval.reorg_prefix hprefix, hout⟩

/-- Use the ordinary lower-fuel block contract after a legal call-entry
    normalization. The resulting evaluation starts at the original raw frame,
    not at a silently substituted source environment. -/
theorem Call.body_sim_of_normalizable_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env} {n : Nat} {b : BC.Block}
    {Out : Set BC.Outcome}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω)
    (hdrop : Env.AnonDroppable D Δ Γ.freeze Ω)
    (hnone : Ω.noLifetimeFor Γ.freeze) (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hend : BC.Env.EndLifetimes D Γ.freeze Ω.toBC Ω'_r)
    (hbc : BC.EvalBlock D Δ.toBC Γ.freeze Ω'_r b Out)
    (hbody : ∀ Ω', BlockSim D Δ Γ.freeze n Ω' b) :
    ∃ out, EvalBlock D Δ Γ.freeze Ω n b out ∧ Outcome.Sim D Δ Out out := by
  obtain ⟨Ω', hreorg, hinv, hmeta, himage⟩ :=
    normalize_entry hwf hdrop hnone hclosed hacyc hend
  have hbc' : BC.EvalBlock D Δ.toBC Γ.freeze Ω'.toBC b Out := by
    rw [himage]
    exact hbc
  exact evalBlock_of_normalized_simulation hreorg hinv hbc' (hbody Ω')

end BorrowCheck.LLBCA

end

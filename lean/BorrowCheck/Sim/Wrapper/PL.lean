module

public import BorrowCheck.PL.Proofs.Simulation
public import BorrowCheck.LLBC.Proofs.Lemmas.RuntimePreservation
public import BorrowCheck.Sim.WrapperDefs

@[expose] public section

namespace BorrowCheck.Sim

open PL.Sim

/-- The identifier substitution mapping no box and no loan. -/
def wrapperIdSubst : IdSubst where
  box := fun _ => none
  loan := fun _ => none
  box_inj := fun _ _ _ h => by cases h

/-- Every read in the LLBC wrapper environment is the root read of `⊥(u32)`. -/
theorem wrapperLLBCEnv_read {ρ : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead wrapperLLBCEnv ρ v) :
    ρ = ⟨0, []⟩ ∧ v = .bot (.lit (.int .u32)) := by
  cases h with
  | base hlook hr =>
      obtain ⟨pos, projs⟩ := ρ
      cases pos with
      | zero =>
          simp only [wrapperLLBCEnv, LLBC.Env.lookup, List.getElem?_cons_zero,
            Option.bind_some, Option.some.injEq] at hlook
          subst hlook
          obtain ⟨hp, hv⟩ := LLBC.Read.bot_inv hr
          subst hp
          exact ⟨rfl, hv⟩
      | succ pos =>
          simp [wrapperLLBCEnv, LLBC.Env.lookup] at hlook

/-- The LLBC wrapper environment has no borrow dependency. -/
theorem wrapperLLBCEnv_not_borrowDep {ℓ ℓ' : LLBC.LoanId} {k : Nat} :
    ¬ BorrowDep wrapperLLBCEnv ℓ ℓ' k := by
  intro hdep
  induction hdep with
  | borrow hr hc =>
      rw [(wrapperLLBCEnv_read hr).2] at hc
      simp [current] at hc
  | loan hr hc =>
      rw [(wrapperLLBCEnv_read hr).2] at hc
      simp [current] at hc
  | trans _ _ _ ih => exact ih

/-- The LLBC wrapper environment satisfies the LLBC environment invariant. -/
theorem wrapperLLBCEnv_envInv {D : BC.DeclCtx} : EnvInv D wrapperLLBCEnv where
  layoutWf := by
    intro b v hm
    simp only [wrapperLLBCEnv, LLBC.Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    refine .intro ⟨.lit (.int .u32), by simp [LLBC.Value.layout]⟩ ?_ trivial
    intro w hw
    cases hw
  loanUnique := by
    intro ρ ρ' v v' ℓ hr hr' hl hl'
    rw [(wrapperLLBCEnv_read hr).1, (wrapperLLBCEnv_read hr').1]
  exclusiveUnique := by
    intro ρ ρ' v v' ℓ hr hr' hl hl'
    rw [(wrapperLLBCEnv_read hr).1, (wrapperLLBCEnv_read hr').1]
  exclusiveLoanLinked := by
    intro ρ v_l ℓ hr hl
    rw [(wrapperLLBCEnv_read hr).2] at hl
    simp [exclusiveLoan] at hl
  exclusiveLinked := by
    intro ρ v_b ℓ hr hb
    rw [(wrapperLLBCEnv_read hr).2] at hb
    simp [exclusive] at hb
  shrBorrowLoan := by
    intro ρ_b ρ_l ℓ τ v_l hb
    cases (wrapperLLBCEnv_read hb).2
  boxUnique := by
    intro ρ ρ' id_box v w hr
    cases (wrapperLLBCEnv_read hr).2
  acyclic := fun _ _ hdep => absurd hdep wrapperLLBCEnv_not_borrowDep

/-- The PL wrapper state is closed. -/
theorem wrapperState_closed : wrapperState.Closed := by
  constructor
  · intro x id_block hm
    simp only [wrapperState, List.mem_singleton, PL.EnvElem.binding.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    simp [wrapperState, PL.Heap.dom, PL.Heap.update, Finmap.mem_keys]
  · intro id_block v hlook
    simp only [wrapperState, PL.Heap.lookup, PL.Heap.update] at hlook
    by_cases he : id_block = wrapperBlock
    · subst he
      simp only [Finmap.lookup_insert, wrapperBlockValue, Option.some.injEq,
        PL.Block.value.injEq] at hlook
      subst hlook
      simp [PL.Value.ids]
    · rw [Finmap.lookup_insert_of_ne _ he] at hlook
      simp at hlook

/-- No named PL binding is matched in empty environments. -/
theorem matchedBinder_nil {x : String} {id_block : PL.BlockId} {i : Nat} :
    ¬ MatchedBinder x id_block [] [] i := by
  intro h
  cases h with
  | here hl => cases hl
  | frame hl => cases hl
  | binder hl => cases hl
  | anon hr => cases hr

/-- The only binding of the wrapper environments is matched at position `0`. -/
theorem wrapper_matchedBinder {x : String} {id_block : PL.BlockId} {i : Nat}
    (h : MatchedBinder x id_block wrapperState.env wrapperLLBCEnv.elems i) :
    id_block = wrapperBlock ∧ i = 0 := by
  cases h with
  | here hl _ hi =>
      simp only [wrapperState, List.cons.injEq, PL.EnvElem.binding.injEq] at hl
      exact ⟨hl.1.2.symm, hi⟩
  | frame hl => cases hl
  | binder hl hr hm =>
      simp only [wrapperState, List.cons.injEq] at hl
      simp only [wrapperLLBCEnv, List.cons.injEq] at hr
      rw [← hl.2, ← hr.2] at hm
      exact absurd hm matchedBinder_nil
  | anon hr => cases hr

/-- The only location of the wrapper environments is the root of `x`. -/
theorem wrapper_loc {ρ : LLBC.Path} {π : PL.Path}
    (h : Loc wrapperState.env wrapperLLBCEnv wrapperIdSubst ρ π) :
    ρ = ⟨0, []⟩ ∧ π = ⟨wrapperBlock, []⟩ := by
  induction h with
  | binder hm hρ hπ =>
      obtain ⟨rfl, rfl⟩ := wrapper_matchedBinder hm
      exact ⟨hρ, hπ⟩
  | loan _ _ hσ => cases hσ
  | mutBorrow _ hσ => cases hσ
  | cyclicMutBorrow _ hσ => cases hσ
  | box _ hσ => cases hσ
  | field _ hr hf =>
      rw [(wrapperLLBCEnv_read hr).2] at hf
      simp [HasField] at hf
  | transparentLoan _ hr ht =>
      rw [(wrapperLLBCEnv_read hr).2] at ht
      simp [TransparentLoan] at ht

/-- The wrapper environments are separated. -/
theorem wrapper_separated :
    Separated wrapperState.env wrapperLLBCEnv wrapperIdSubst where
  locUnique := by
    intro ρ π π' h h'
    rw [(wrapper_loc h).2, (wrapper_loc h').2]
  inPlace := by
    intro ρ ρ' π Pi v v' h h' hr hr' hc hc'
    obtain ⟨rfl, rfl⟩ := wrapper_loc h
    obtain ⟨rfl, hπ⟩ := wrapper_loc h'
    have hPi : Pi = [] := congrArg PL.Path.projs hπ
    exact .base hPi rfl
  boxFresh := by
    intro b id_block x hσ
    cases hσ
  blocksDistinct := by
    simp [wrapperState]

/-- The wrapper environments are related at every depth. -/
theorem wrapper_envRel {D : BC.DeclCtx} (n : Nat) :
    EnvRel D wrapperState.heap wrapperLLBCEnv wrapperIdSubst n wrapperState.env
      wrapperLLBCEnv := by
  cases n with
  | zero => exact .envZero rfl
  | succ n =>
      have hread : PL.HeapRead wrapperState.heap ⟨wrapperBlock, []⟩ (.bot (.lit (.int .u32))) :=
        .base rfl (by simp [wrapperState, wrapperBlockValue, PL.Heap.lookup, PL.Heap.update])
          (.empty rfl rfl)
      have hcompat : (PL.Value.bot (.lit (.int .u32))).Compatible D (.lit (.int .u32)) :=
        ⟨.lit (.int .u32), by simp [PL.Value.HasLayout, PL.Value.layout], .refl rfl⟩
      have hlayout : LayoutCompat D (.bot (.lit (.int .u32))) (.bot (.lit (.int .u32))) :=
        ⟨.lit (.int .u32), .lit (.int .u32), by simp [PL.Value.layout], by simp [LLBC.Value.layout],
          .refl rfl⟩
      exact .binder (Ω_r := LLBC.Env.empty) rfl rfl rfl hread
        (.bottom rfl rfl hcompat hlayout) (.empty rfl rfl rfl)

end BorrowCheck.Sim

end

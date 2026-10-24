module

public import BorrowCheck.PL.Proofs.Determinism.Core
public import BorrowCheck.PL.EvalProgram

@[expose] public section

namespace BorrowCheck.PL

/-- **Determinism of statements**: from a closed state, two evaluations of a
statement reach the same outcome up to a renaming of the freshly allocated
blocks. -/
theorem EvalStmt.deterministic {D : BC.DeclCtx} {S : State} {n : Nat}
    {s : BC.Statement} {o o' : Outcome}
    (hS : S.Closed)
    (h : EvalStmt D S n s o) (h' : EvalStmt D S n s o') :
    ∃ σ : BlockSubst, S.rename σ = S ∧ o' = o.rename σ := by
  obtain ⟨τ, hfix, hEq⟩ := EvalStmt.deterministic_aux h hS o' h'
  exact ⟨τ.toEmbedding, State.rename_eq_self hS hfix, hEq⟩

/-- Block counterpart of `EvalStmt.deterministic`. -/
theorem EvalBlock.deterministic {D : BC.DeclCtx} {S : State} {n : Nat}
    {b : BC.Block} {o o' : Outcome}
    (hS : S.Closed)
    (h : EvalBlock D S n b o) (h' : EvalBlock D S n b o') :
    ∃ σ : BlockSubst, S.rename σ = S ∧ o' = o.rename σ := by
  obtain ⟨τ, hfix, hEq⟩ := EvalBlock.deterministic_aux h hS o' h'
  exact ⟨τ.toEmbedding, State.rename_eq_self hS hfix, hEq⟩

/-- Program initializations agree up to a block renaming, from a closed
state. -/
theorem ProgramInit.comparable {D : BC.DeclCtx} {f : String} {v : UInt32}
    {S_e S_e' : State} {b b' : BC.Block}
    (h : ProgramInit D f v S_e b) (h' : ProgramInit D f v S_e' b') :
    b' = b ∧ S_e.Closed ∧ ∃ σ : BlockRenaming, S_e' = S_e.rename σ := by
  have hS₀ : State.Closed ⟨∅, []⟩ := by
    constructor
    · intro x id_block hm
      simp at hm
    · intro id_block w hlook
      simp [Heap.lookup] at hlook
  cases h with
  | @init _ _ _ _ x_input locals vars _ hdecl _ _ hin _ hlocals hvars halloc hb =>
      cases h' with
      | @init _ _ _ _ x_input' locals' vars' _ hdecl' _ _ hin' _ hlocals' hvars' halloc'
          hb' =>
          have hfd := BC.DeclCtx.HasFunDecl.unique hdecl hdecl'
          subst hfd
          rw [hin] at hin'
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hin'
          subst hin'
          rw [hlocals] at hlocals'
          subst hlocals'
          have hvv : vars' = vars := by rw [hvars, hvars']
          subst hvv
          have hids : ∀ q ∈ vars'.reverse, q.2.ids ⊆ (⟨∅, []⟩ : State).heap.dom := by
            intro q hq
            rw [List.mem_reverse, hvars] at hq
            rcases List.mem_cons.mp hq with hq₁ | hq₁
            · subst hq₁
              simp [Value.ids]
            · rcases List.mem_cons.mp hq₁ with hq₂ | hq₂
              · subst hq₂
                simp [Value.ids]
              · obtain ⟨r, -, hrq⟩ := List.mem_map.mp hq₂
                subst hrq
                simp [Value.ids]
          refine ⟨by rw [hb, hb'], (AllocFrame.closed halloc hS₀ hids).1, ?_⟩
          obtain ⟨σ, -, hσ⟩ := AllocFrame.comparable hS₀ _ _ _ hids halloc halloc'
          exact ⟨σ, hσ⟩

/-- Two evaluations of the body of a program reach the same outcome up to a
block renaming. -/
theorem ProgramInit.body_comparable {D : BC.DeclCtx} {n : Nat} {f : String}
    {v : UInt32} {S_e S_e' : State} {b b' : BC.Block} {o o' : Outcome}
    (hi : ProgramInit D f v S_e b) (hi' : ProgramInit D f v S_e' b')
    (hb : EvalBlock D S_e n b o) (hb' : EvalBlock D S_e' n b' o') :
    ∃ τ : BlockRenaming, o' = o.rename τ := by
  obtain ⟨hbb, hcl, σ, hσ⟩ := ProgramInit.comparable hi hi'
  subst hbb
  subst hσ
  have hb'' := EvalBlock.rename (σ⁻¹ : BlockRenaming) hb'
  rw [State.rename_symm] at hb''
  obtain ⟨τ, -, hτ⟩ := EvalBlock.deterministic_aux hb hcl _ hb''
  refine ⟨σ * τ, ?_⟩
  rw [← Outcome.rename_rename]
  exact Outcome.eq_rename_of_rename_inv hτ

/-- **Determinism of programs**: a program has at most one outcome at a given
fuel. -/
theorem EvalProgram.deterministic {D : BC.DeclCtx} {n : Nat} {f : String}
    {v : UInt32} {o_p o'_p : ProgramOutcome}
    (h : EvalProgram D n f v o_p) (h' : EvalProgram D n f v o'_p) :
    o'_p = o_p := by
  cases h with
  | «return» hi hb hout ho =>
      cases h' with
      | «return» hi' hb' hout' ho' =>
          obtain ⟨τ, hτ⟩ := ProgramInit.body_comparable hi hi' hb hb'
          rw [Outcome.rename_state] at hτ
          injection hτ with _ hS
          subst hS
          have hout'' := EvalOp.rename τ hout
          rw [Value.rename_lit] at hout''
          have hv := EvalOp.deterministic hout'' _ hout'
          simp only [Value.lit.injEq] at hv
          injection hv with _ hbv
          rw [ho, ho', UInt32.toBitVec_inj.mp hbv]
      | stop hi' hb' hstop' ho' =>
          obtain ⟨τ, hτ⟩ := ProgramInit.body_comparable hi hi' hb hb'
          rw [Outcome.rename_state] at hτ
          rcases hstop' with hst | hst
          · rw [hst] at hτ
            exact absurd hτ (by simp)
          · rw [hst] at hτ
            exact absurd hτ (by simp)
  | stop hi hb hstop ho =>
      cases h' with
      | «return» hi' hb' hout' ho' =>
          obtain ⟨τ, hτ⟩ := ProgramInit.body_comparable hi hi' hb hb'
          rcases hstop with hst | hst
          · rw [hst, Outcome.rename_abort] at hτ
            exact absurd hτ (by simp)
          · rw [hst, Outcome.rename_outOfFuel] at hτ
            exact absurd hτ (by simp)
      | stop hi' hb' hstop' ho' =>
          obtain ⟨τ, hτ⟩ := ProgramInit.body_comparable hi hi' hb hb'
          rw [ho, ho', hτ]
          rcases hstop with hst | hst
          · rw [hst, Outcome.rename_abort]
          · rw [hst, Outcome.rename_outOfFuel]

end BorrowCheck.PL

end

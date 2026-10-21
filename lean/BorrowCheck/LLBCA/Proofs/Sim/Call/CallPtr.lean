module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelowGhost
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrNoHard
public import BorrowCheck.LLBCA.Proofs.EmptyInst

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. The statement has no type
    arguments, so there is no symbol-freedom premise, and the caller-frame conclusion
    (`OutcomeCallerFrame`, specific to `Eval-Call`) is not provided. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : LLBCA.LftCtx} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand}
      {ν : SymbolId → SymbolId} {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbols ν)
      (statementWithSymbols ν (.callPtr p op αs ops)) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op αs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Ω out ∧
      OutcomeGhosts Γ.ghosts Γ.anchors out

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : Env.SimInvariant D Δ Γ [.fnPtr f τs τ_fn τ_fn_0] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hrgm⟩ := h
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_, hacyc.tail_consAnonList, hrgm⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f τs τ_fn τ_fn_0]) hclosed

/-- The BC image of an environment satisfying the invariant has valid lifetimes. -/
theorem Env.SimInvariant.image_allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    BC.Env.AllValidLifetimes Γ (Ω.toBCWithSymbols ν) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hw := hi.core.wellFormedAndLive.bindingsWf (b, v) hmem
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (allValidLifetimes_substSymbols ν Γ v.toBC).mpr
        (toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl)

/-- The operand evaluation of `Eval-CallPtr` carries over to `Γ.freshBelow γ`. -/
theorem callPtr_bc_op_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {γ : Lifetime} {ν : SymbolId → SymbolId} {Ω : Env} {op : BC.Operand}
    {Ω_r Ω_r' : BC.Env} {τ : BC.Value}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hstart : Ω_r = Ω.toBCWithSymbols ν)
    (hop : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    BC.EvalOp D Δ.toBC (Γ.freshBelow γ) Ω_r op τ Ω_r' :=
  (BC.EvalOp.freshBelow hop (hstart ▸ Env.SimInvariant.image_allValid hi ν)).1

private theorem BC.Value.substSymbols_eq_fnPtr {ν : SymbolId → SymbolId} {X : BC.Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : X.substSymbols ν = .fnPtr n C τs τ) :
    ∃ n' C' τs' τ', X = .fnPtr n' C' τs' τ' := by
  cases X with
  | fnPtr n' C' τs' τ' => exact ⟨n', C', τs', τ', rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
  | box | adt | cons | bot | symbolic | ifThenElse =>
      simp [BC.Value.substSymbols] at h

/-- The LLBCα values whose BC view is a function-pointer type: function pointers
    and hidden loans. -/
private theorem Value.toBC_eq_fnPtr :
    ∀ {v : Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
      {τ : BC.Value}, v.toBC = .fnPtr n C τs τ →
      (∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0) ∨
      (∃ ℓ α₀ α τ_f ts, v = .mutLoan false ℓ α₀ α τ_f ts) ∨
      (∃ ℓ Α_c α τ_f ts, v = .cyclicMutLoan false ℓ Α_c α τ_f ts) ∨
      (∃ ℓ α w, v = .shrLoan false ℓ α w) ∨
      (∃ ℓ α₀ α τ_p w β₀ β τ_f ts, v = .resLoan false ℓ α₀ α τ_p w false β₀ β τ_f ts) ∨
      (∃ ℓ Α_c β₀ β τ_f ts w, v = .cyclicResLoan false ℓ Α_c β₀ β τ_f ts w)
  | .fnPtr .., _, _, _, _, _ => Or.inl ⟨_, _, _, _, rfl⟩
  | .mutLoan false .., _, _, _, _, _ => Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
  | .cyclicMutLoan false .., _, _, _, _, _ => Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
  | .shrLoan false .., _, _, _, _, _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
  | .resLoan false _ _ _ _ _ false .., _, _, _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩))))
  | .cyclicResLoan false .., _, _, _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, rfl⟩))))
  | .lit none _, _, _, _, _, h | .lit (some (_, false)) _, _, _, _, _, h | .lit (some (_, true)) _, _, _, _, _, h
  | .var .., _, _, _, _, h | .tuple _, _, _, _, _, h | .mutLoan true .., _, _, _, _, h | .mutBorrow .., _, _, _, _, h
  | .deadMutBorrow .., _, _, _, _, h | .cyclicMutLoan true .., _, _, _, _, h
  | .cyclicMutBorrow .., _, _, _, _, h | .virtualMutLoan .., _, _, _, _, h | .fakeMutLoan .., _, _, _, _, h
  | .shrLoan true .., _, _, _, _, h | .shrBorrow .., _, _, _, _, h | .deadShrBorrow .., _, _, _, _, h
  | .resBorrow true .., _, _, _, _, h | .resBorrow false .., _, _, _, _, h
  | .activatedResBorrow .., _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, h
  | .resLoan true .., _, _, _, _, h | .resLoan false _ _ _ _ _ true .., _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, h | .cyclicResLoan true .., _, _, _, _, h | .box _, _, _, _, _, h
  | .adt _ _ true .., _, _, _, _, h | .adt _ _ false (some _) .., _, _, _, _, h
  | .adt _ _ false none .., _, _, _, _, h | .bot .., _, _, _, _, h
  | .ifThenElse _ true .., _, _, _, _, h | .ifThenElse _ false .., _, _, _, _, h => by
      simp [Value.toBC] at h

/-- A copy is never a loan. -/
private theorem Copy.not_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v v' : Value} (hc : Copy D Δ Γ v v') :
    (∀ vis ℓ α₀ α τ_f ts, v' ≠ .mutLoan vis ℓ α₀ α τ_f ts) ∧
    (∀ vis ℓ Α_c α τ_f ts, v' ≠ .cyclicMutLoan vis ℓ Α_c α τ_f ts) ∧
    (∀ vis ℓ α w, v' ≠ .shrLoan vis ℓ α w) ∧
    (∀ res ℓ α₀ α τ_p w vis β₀ β τ_f ts, v' ≠ .resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f ts) ∧
    (∀ vis ℓ Α_c β₀ β τ_f ts w, v' ≠ .cyclicResLoan vis ℓ Α_c β₀ β τ_f ts w) := by
  induction hc with
  | var _ hv' _ _ => subst hv'; simp
  | lit _ hv' => subst hv'; simp
  | literalValue _ hv' => subst hv'; simp
  | shrBorrow _ hv' => subst hv'; simp
  | tuple _ hv' => subst hv'; simp
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | ifThenElseSkip _ _ ih => exact ih
  | symbolicElim _ hv' => subst hv'; simp
  | ifThenElse _ ht => subst ht; simp
  | fnPtr _ hv' => subst hv'; simp

/-- The value of the function-pointer operand is a function pointer: copies
    produce no loan, and a moved value is not a hidden loan (a hidden ML or CRL
    has a dead concrete current lifetime, a hidden SL is not well formed at the
    root, RLs are not moveable, and a cyclic mutable loan lies inside its borrow,
    out of reach of a mutable place, `Place.mutable_no_cycle`). -/
theorem callPtr_operand_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {ν : SymbolId → SymbolId} {Ω Ω₁ : Env} {op : BC.Operand} {v : Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_out : BC.Value}
    (heop : EvalOp D Δ Γ Ω op v Ω₁) (hclosed : Ω.ClosedCycles)
    (hwf : v.WellFormed D Δ Γ ∅) (hvalid : v.AllValidLifetimes Γ)
    (hto : v.toBCWithSymbols ν = .fnPtr n C τs τ_out) :
    ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 ∧ τ_fn.substSymbols ν = .fnPtr n C τs τ_out := by
  obtain ⟨n', C', τs', τ', hX⟩ := BC.Value.substSymbols_eq_fnPtr hto
  have hcopy : ∀ {v₀ : Value}, Copy D Δ Γ v₀ v → ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 := by
    intro v₀ hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Copy.not_loan hc
    rcases Value.toBC_eq_fnPtr hX with hfn | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ |
      ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, he⟩
    · exact hfn
    · exact (h₁ _ _ _ _ _ _ he).elim
    · exact (h₂ _ _ _ _ _ _ he).elim
    · exact (h₃ _ _ _ _ he).elim
    · exact (h₄ _ _ _ _ _ _ _ _ _ _ _ he).elim
    · exact (h₅ _ _ _ _ _ _ _ _ he).elim
  have hfn : ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 := by
    rcases Value.toBC_eq_fnPtr hX with hfn | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ |
      ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, he⟩
    · exact hfn
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
    · subst he
      cases heop with
      | move _ hplace _ _ _ =>
          exact absurd (hclosed.cml_has_cycle hplace.read_at_output)
            (hplace.mutable_no_cycle hclosed)
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      rcases hwf.1 rfl with ⟨hd, -⟩ | ⟨_, hmem, -⟩
      · exact absurd hd (by simp)
      · simp at hmem
    · subst he
      cases heop with
      | move _ _ hmov _ _ =>
          cases hmov with
          | lit hv | var hv | tuple hv | adt hv | mutBorrow hv | deadMutBorrow hv
          | cyclicMutBorrow hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv
          | activatedResBorrow hv | cyclicResBorrow hv | activatedResLoan hv | box hv | bot hv
          | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv => cases hv
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
  obtain ⟨f, τs_v, τ_fn, τ_fn_0, rfl⟩ := hfn
  exact ⟨f, τs_v, τ_fn, τ_fn_0, rfl, by simpa [Value.toBCWithSymbols, Value.toBC] using hto⟩

/-- The instantiation equations of `Eval-Call` for the live lifetimes `lγ` and
    `γ`-instances `τs_i` of the type arguments `τs_v`, in the form of
    `Eval-CallPtr`. -/
theorem callPtr_inst_facts {f_d : BC.FunDecl} {σ : BC.Subst} {γ : Lifetime}
    {Γ₀ : BC.LftCtx} {lγ : List Lifetime} {τs_v τs_i : List BC.Value}
    (hinst : List.Forall₂ (EmptyInst γ) τs_v τs_i)
    (hlive : ∀ α ∈ lγ, BC.LftLive Γ₀ α)
    (hlenα : lγ.length = f_d.lifetimes.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α))
    (hlenτ : τs_i.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs_i[j]? = some (σ.applyTy a)) :
    τs_v.length = f_d.typeVars.length ∧
    (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) ∧
    (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      EmptyInst γ τ (σ.applyTy a)) ∧
    f_d.lifetimes.map σ.applyLft = lγ ∧
    f_d.typeVars.map σ.applyTy = τs_i := by
  refine ⟨hinst.length_eq.trans hlenτ, ?_, ?_, ?_, ?_⟩
  · intro i α h₁
    exact hlive _ (List.mem_of_getElem? (hσlft i α h₁))
  · intro j a τ h₁ h₂
    have h := hσty j a h₁
    have hj : j < τs_v.length := (List.getElem?_eq_some_iff.mp h₂).1
    have hj' : j < τs_i.length := (List.getElem?_eq_some_iff.mp h).1
    have hr := List.forall₂_iff_get.mp hinst |>.2 j hj hj'
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h₂
    rw [List.getElem?_eq_getElem hj', Option.some.injEq] at h
    rw [← h₂, ← h]
    exact hr
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases h : f_d.lifetimes[i]? with
    | none =>
        have hi : f_d.lifetimes.length ≤ i := List.getElem?_eq_none_iff.mp h
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some α => exact (hσlft i α h).symm
  · apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    cases h : f_d.typeVars[j]? with
    | none =>
        have hj : f_d.typeVars.length ≤ j := List.getElem?_eq_none_iff.mp h
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some a => exact (hσty j a h).symm


/-- **The BC side of `Eval-CallPtr` in the ghost design** (B18, WP2). The function-pointer
    value `fnPtr f τs_v τ_fn τ_fn_0` of the operand, read in `Γ.freshBelow γ`, is called with a
    lifetime instance `lγ` live in `Γ₀ = Γ.freshBelowGhost γ` (the ghost `γ` where the lifetime
    stored or opened at the call has ended, a live lifetime otherwise) and with the type
    arguments collapsed in `kill(Γ₀, {γ}) = Γ` (every lifetime dead in `Γ`, `∅` included, becomes
    `γ`: the instance fixed by `Eval-CallPtr-Body-*`). For every substitution `σ` agreeing with
    these instances on the parameters of `f`:
    - the constraints of `f` hold in `Γ₀`;
    - the BC arguments `υs k` of `Eval-CallPtr` are below the instantiated inputs in the mixed
      typing `⊢_ghost` of `Γ₀` (function-pointer comparisons in `kill(Γ₀, ghosts)`, where `γ` is
      dead; this is where the counterexample E9 of the former BC-typed design is accepted);
    - the instantiated output is below the opened visible output `τ_out` in BC at
      `kill(Γ₀, {γ}) = Γ`, where `γ` is dead (the widening of E2/E3).
    The collapsed type arguments satisfy the clauses of `f` in `Γ₀` (the analogue of the
    (*) conditions of the function-pointer well-formedness, read at `Γ₀`). -/
theorem callPtr_bc_reduction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {γ : Lifetime}
    {ν : SymbolId → SymbolId} {Ω : Env} {op : BC.Operand} {p : BC.Place}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_fnout τ_dest : BC.Value} {π_dest : BC.Path} {Ω' : BC.Env}
    {n : Nat} {C : List BC.LftVarConstraint} {αs : List Lifetime}
    {τs τs' : List BC.Value} {Ωs : Nat → BC.Env} {υs : Nat → BC.Value}
    {f : String} {τs_v : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hi : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes (Γ.freshBelow γ))
    (hτfn : τ_fn.substSymbols ν = .fnPtr n C τs τ_fnout)
    (hstart : Ωs 0 = Ω.toBCWithSymbols ν)
    (hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr n C τs τ_fnout) (Ωs 1))
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, BC.LftLive Γ α)
    (hlen' : τs'.length = τs.length)
    (hτs' : ∀ (k : Nat) (τ_k : BC.Value), τs[k]? = some τ_k →
      τs'[k]? = some (BC.Value.openBody (αs.map some) τ_k))
    (hτout : τ_out = τ_fnout.openBody (αs.map some))
    (hclosed : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (αs.map some) C))
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C))
    (hcallables : ∀ τ'_k ∈ τs', τ'_k.Callable D Δ.toBC Γ)
    (hcallable : τ_out.Callable D Δ.toBC Γ)
    (hmops : m = ops.length) (hmτs : m = τs.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)))
    (hargs : ∀ k < m, ∀ (τ_k : BC.Value), τs'[k]? = some τ_k →
      BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k)
    (hacc : BC.EnvAccess Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω') :
    ∃ (f_d : BC.FunDecl) (lγ : List Lifetime),
      D.HasFunDecl f f_d ∧
      lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelowGhost γ) α) ∧
      τs_v.length = f_d.typeVars.length ∧
      m = f_d.inputs.length ∧
      (∀ σ : BC.Subst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
        (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
          σ.applyTy a = Value.collapse Γ.toLftCtx γ τ) →
        (∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelowGhost γ) (some (σ.applyLft c.shorter))
            (some (σ.applyLft c.longer))) ∧
        (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
          SubtypeGhost D Δ (Γ.freshBelowGhost γ) ∅ (υs k) (τ.subst σ)) ∧
        BC.Subtype D Δ.toBC Γ ∅ (f_d.output.subst σ) τ_out) ∧
      (∀ τ ∈ τs_v, let τ_i := Value.collapse Γ.toLftCtx γ τ
        BC.Value.WellFormed D Δ.toBC τ_i ∧ τ_i.symbols = ∅ ∧
        τ_i.AllLiveLifetimes (Γ.freshBelowGhost γ)) ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.moveClause j = true →
        (Value.collapse Γ.toLftCtx γ τ).isMoveable D Δ.toBC) ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.forgetClause j = true →
        BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ) ∅ false (Value.collapse Γ.toLftCtx γ τ)) ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.callableClause j = true →
        (Value.collapse Γ.toLftCtx γ τ).Callable D Δ.toBC (Γ.freshBelowGhost γ)) ∧
      BC.Env.AllValidLifetimes Γ Ω' ∧
      BC.CallWF D Δ.toBC BC.LftLiveNonempty Γ τ_out := by
  /- PN-TODO(B18-WP2): the higher-ranked content of the pointer call. The pinned visible type
     `τ_fn` of the value (`Pin`, in the well-formedness `hwfv`) relates the signature of `f`,
     instantiated with the stored type arguments `τs_v`, to `fnPtr n C τs τ_fnout`; opening it at
     the lifetimes `αs` of the statement (`hτs'`, `hτout`, `hsat`) needs the opening of shared
     subtyping between function-pointer types (contravariant inputs, entailment of the bound
     constraints; `Subtype.fnPtr_open_at` and the `DeepTF` machinery) at the instance `lγ`, in
     the mixed typing of `Γ₀`. A lifetime of the pointer that has ended in `Γ` is instantiated
     by the ghost `γ`, which is dead in `kill(Γ₀, ghosts)`, so the opened comparisons hold by
     `Lft-Dead-Le` (E9 positive, `Tests/E9GhostInstance.lean`; E2/E3 for the output widening,
     which is read in BC at `kill(Γ₀, {γ}) = Γ`). The clauses of the collapsed type arguments
     at `Γ₀` follow from the (*) conditions of the function-pointer well-formedness, read in an
     extension `Γ ∪ {β⃗', C₀}` of `Γ` whose dead lifetimes may differ from those of `Γ`
     (`LftCtx.liftExtend`), hence a transport of the collapse between the two contexts. -/
  sorry

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBC).substSymbols
        (BC.Value.ClosedIn.toLCv (hv.weak hw.declsWf).toBC_closed) σ

private theorem image_bindings_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.LCv [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := (toBC_allLive ((hw.bindingsWf _ hmem).weak hw.declsWf) (hw.allLive _ hmem) rfl).toLCv
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols σ

private theorem image_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.ClosedIn [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (hv.weak hw.declsWf).toBC_closed.substSymbols σ

private theorem envSubtype_substSymbols' {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    BC.EnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold BC.EnvSubtype BC.Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbols_of_compatRec hD
        (fun hw hl => hw.compat_substSymbols hl ρ) (hw p (List.mem_cons_self ..))
        (hc p (List.mem_cons_self ..))
        ((hp.2.closed_iff hD).mp (hc p (List.mem_cons_self ..)))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc p (List.mem_cons_of_mem _ hp)))

/-- Every BC environment has an ending image. -/
private theorem bcEnv_exists_endLifetimes {D : BC.DeclCtx} (Ξ : BC.LftCtx) (Ω : BC.Env)
    (hl : ∀ p ∈ Ω.bindings, p.2.LCv []) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- Ending the lifetimes of `Ξ` transports an environment widening whose target
    mentions none of them. -/
private theorem envSubtype_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ₀ Ξ : BC.LftCtx} (hD : D.WellFormed) (hctx : BC.EndCtx Γ₀ Ξ Ξ)
    {Ω Ω' Ω_e : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hl : ∀ p ∈ Ω.bindings, p.2.ClosedIn [])
    (hsub : BC.EnvSubtype D Δ Γ₀ Ω Ω')
    (hend : BC.Env.EndLifetimes D Ξ Ω Ω_e)
    (hnone : ∀ p ∈ Ω'.bindings, p.2.noLifetimeFor Ξ) :
    BC.EnvSubtype D Δ Ξ Ω_e Ω' := by
  unfold BC.EnvSubtype BC.Env.EndLifetimes at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  generalize Ω_e.bindings = rs at *
  induction hsub generalizing rs with
  | nil =>
      cases hend
      exact .nil
  | @cons p q ps qs hp _ ih =>
      cases hend with
      | cons hr hrs =>
          /- `q.2` mentions no lifetime of `Ξ`, so its ending only changes layout
             annotations and is a subtyping equivalent of it. -/
          have hcq : q.2.ClosedIn [] :=
            (hp.2.closed_iff hD).mp (hl p (List.mem_cons_self ..))
          obtain ⟨q', hq⟩ := BC.Value.existsEndLifetimes (D := D) Ξ q.2 (BC.Value.ClosedIn.toLCv hcq)
          have hwq := (hp.2.wellFormedL_iff hD (hl p (List.mem_cons_self ..))).mp
            (hw p (List.mem_cons_self ..))
          have h := BC.Subtype.endLifetimesCtx_imageRec hD hctx hp.2
            (hw p (List.mem_cons_self ..)) hr.2 hq (hl p (List.mem_cons_self ..)) hcq
          rw [Finset.image_empty] at h
          have hback := (BC.Value.EndLifetimes.subtype_of_noLifetime hD hq
            (hnone q (List.mem_cons_self ..)) hwq Ξ ∅).2
          exact .cons ⟨hr.1.symm.trans hp.1, BC.Subtype.transRule h hback⟩
            (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
              (fun p hp => hl p (List.mem_cons_of_mem _ hp))
              (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) _ hrs)

/-- **Ending the ghost of `Eval-CallPtr-Body-Return`** (B18, WP5): the lifetime-ending pipeline
    from the in-step context `Γ.freshBelowGhost γ`, where `γ` is a ghost that is not frozen, back to
    `Γ`. The analogue of `reorganization_endLifetimes_frameTransport_of` at `Α = {γ}`, from the
    in-step invariant `Env.GhostSimInvariant` instead of `Env.SimInvariant`. -/
theorem reorganization_endGhost_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LLBCA.LftCtx} {γ : Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen)
    (hinv : Env.GhostSimInvariant D Δ (Γ.freshBelowGhost γ) [] Ω)
    (hendable : Env.EndableOrNoHard D Δ Γ Ω)
    (hend : BC.Env.EndLifetimes D Γ.toLftCtx Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ (Γ.freshBelowGhost γ) Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  /- PN-TODO(B18-WP5-end): `reorganization_endLifetimes_frameTransport_of` asks for
     `Env.SimInvariant` at the context being ended, whose `ghosts_frozen` fails at
     `Γ.freshBelowGhost γ` (`γ` is a ghost that is not frozen). Its entry
     (`Sim/Reorg/EndLifetimes/Initialize.lean`) uses `ghosts_frozen` to keep every ghost through
     the ending (`Env.WellFormed.mono` with equal ghost sets), which fails here since the ended
     `γ` is a ghost (`kill` removes it from the ghosts). Needed: the pipeline from
     `returned_ghost_min` (`LftCtx.freshBelowGhost_returnedGhostMin`), with a ghost-shrinking
     entry transport (the mixed judgements of the invariant from `G ∪ {γ}` to `G` when `γ` is
     ended: `kill(Γ₀, G ∪ {γ}) = kill(kill(Γ₀, {γ}), G)`), and the final context
     `(Γ.freshBelowGhost γ).endLifetimes {γ} = Γ` (`LftCtx.endLifetimes_freshBelowGhost`),
     where `ghosts_frozen(Γ)` (`hgf`) restores `Env.SimInvariant`. -/
  sorry

/-- **The reorganization after `Eval-CallPtr`** (B18, WP5): end the ghost `γ`, then widen the
    written output to the visible output type at `Γ`. The widening is given on the BC image, in
    `kill(Γ₀, {γ}) = Γ` (`Γ₀ = Γ.freshBelowGhost γ`; the comparisons of the ghost design are
    read in this killed context, where `γ` is dead), under an injective symbol map `ν'`; the
    final image is taken under a permutation agreeing with `ν'` on the symbols of `S`. Ending
    `γ` before widening means that the endability premise concerns the environment produced by
    the call itself. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Γ₀ : BC.LftCtx}
    {γ : Lifetime} {Ω'' : Env} {ν' : SymbolId → SymbolId} {Ω' : BC.Env} (S : Finset SymbolId)
    (hinj' : Function.Injective ν')
    (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hi : Env.GhostSimInvariant D Δ (Γ.freshBelowGhost γ) [] Ω'')
    (hwiden : BC.EnvSubtype D Δ.toBC Γ (Ω''.toBCWithSymbols ν') Ω')
    (hvalid : BC.Env.AllValidLifetimes Γ Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ Γ Ω'') :
    ∃ Ω_fin, Reorg D Δ (Γ.freshBelowGhost γ) Ω'' Γ Ω_fin ∧ Env.SimInvariant D Δ Γ [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbols η = Ω') ∧
      FrameTransport Ω''.outFrames Ω_fin.outFrames ∧
      ∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbols ∪ S)
  have hinput : Ω''.toBCWithSymbols η = Ω''.toBCWithSymbols ν' :=
    Ω''.toBCWithSymbols_congr_of_symbols (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hwiden₀ := envSubtype_substSymbols' η.symm hD
    (image_bindings_wellFormed hi.core.wellFormedAndLive η)
    (image_bindings_closed hi.core.wellFormedAndLive η) hwiden
  rw [toBCWithSymbols_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.AllValidLifetimes Γ (Ω'.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ q.2).mpr (hvalid q hq)
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) Γ.toLftCtx Ω''.toBC
      (by simpa only [Env.toBCWithSymbols_id, Env.consAnonList_nil] using
        image_bindings_lcv hi.core.wellFormedAndLive id)
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe⟩ :=
    reorganization_endGhost_frameTransport hf hfresh hgf hi hL1 hend hv
  have hsubΓ : BC.EnvSubtype D Δ.toBC Γ Ω_e.toBC (Ω'.substSymbols η.symm) := by
    rw [htoe]
    refine envSubtype_endLifetimes hD (BC.EndCtx.refl _) ?_ ?_ hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_wellFormed hi.core.wellFormedAndLive id
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_closed hi.core.wellFormedAndLive id
    · intro q hq
      exact BC.Value.AllValidLifetimes.noLifetimeFor (hvalidΓ q hq)
  obtain ⟨bs, -, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ hD
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ Ω_e Γ (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive)
  refine ⟨Ω_e.withCurFrame bs, hre.trans hrw, hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    envSubtype_preserves_var_frozen hs hve⟩
  · simp only [Env.toBCWithSymbols, hb, env_substSymbols_perm_symm]
  · rw [hout]
    exact hfe


/-- **The call part of `Eval-CallPtr-Body-*` in the ghost context** (B18, WP4/WP5). From the
    pre-call reorganization to `Γ₀ = Γ.freshBelowGhost γ`, the function-pointer operand
    (evaluated in `Γ.freshBelow γ`, where the simulation invariant holds) and the instance of
    `callPtr_bc_reduction` (lifetimes `lγ`, collapsed type arguments, mixed argument typing,
    output widening in `kill(Γ₀, {γ}) = Γ`): either the callee stops, or it returns and every
    premise of `Eval-CallPtr-Body-Return` but the final reorganization holds, at an environment
    `Ω'₆` satisfying the in-step invariant whose BC image widens to the BC result `Ω'` in
    `kill(Γ₀, {γ}) = Γ`. -/
theorem callPtr_ghost_call {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n' : Nat}
    (hLower : ∀ m, m < n' + 1 → SourceBlockAt D Δ Γ₀ m)
    {Γ : LLBCA.LftCtx} {Ω Ω₁ : Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} {ν : SymbolId → SymbolId} {protectedSymbols : Finset SymbolId}
    {Out : Set BC.Outcome} {γ : Lifetime}
    {m : Nat} {τ_out τ_dest : BC.Value} {π_dest : BC.Path} {Ω' : BC.Env}
    {Ωs : Nat → BC.Env} {υs : Nat → BC.Value}
    {f : String} {τs_v : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    {f_d : BC.FunDecl} {lγ : List Lifetime}
    (hinj : Function.Injective ν) (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hc : Γ₀.constraints ⊆ Γ.constraints)
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hfresh : Γ.fresh γ)
    (hpre : Reorg D Δ Γ Ω (Γ.freshBelowGhost γ) Ω)
    (hiG : Env.GhostSimInvariant D Δ (Γ.freshBelowGhost γ) [] Ω)
    (heop : EvalOp D Δ (Γ.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hi₁ : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω₁)
    (himg₁ : Ω₁.toBCWithSymbols ν = Ωs 1)
    (hframes₁ : Ω₁.outFrames = Ω.outFrames)
    (hv₁ : ∀ q ∈ Ω₁.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hmops : m = ops.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)))
    (hacc : BC.EnvAccess Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω')
    (hOut : Out = {.abort, .state .unit Γ Ω'})
    (hdecl : D.HasFunDecl f f_d) (hlenα : lγ.length = f_d.lifetimes.length)
    (hlγ : ∀ α ∈ lγ, BC.LftLive (Γ.freshBelowGhost γ) α)
    (hlenτ : τs_v.length = f_d.typeVars.length) (hminputs : m = f_d.inputs.length)
    (hσ : ∀ σ : BC.Subst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
      (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
        σ.applyTy a = Value.collapse Γ.toLftCtx γ τ) →
      (∀ c ∈ f_d.lifetimeConstraints,
        BC.LftLe (Γ.freshBelowGhost γ) (some (σ.applyLft c.shorter))
          (some (σ.applyLft c.longer))) ∧
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        SubtypeGhost D Δ (Γ.freshBelowGhost γ) ∅ (υs k) (τ.subst σ)) ∧
      BC.Subtype D Δ.toBC Γ ∅ (f_d.output.subst σ) τ_out)
    (hτi : ∀ τ ∈ τs_v, let τ_i := Value.collapse Γ.toLftCtx γ τ
      BC.Value.WellFormed D Δ.toBC τ_i ∧ τ_i.symbols = ∅ ∧
      τ_i.AllLiveLifetimes (Γ.freshBelowGhost γ))
    (hmoveC : ∀ j τ, τs_v[j]? = some τ → f_d.moveClause j = true →
      (Value.collapse Γ.toLftCtx γ τ).isMoveable D Δ.toBC)
    (hforgetC : ∀ j τ, τs_v[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ) ∅ false (Value.collapse Γ.toLftCtx γ τ))
    (hcallC : ∀ j τ, τs_v[j]? = some τ → f_d.callableClause j = true →
      (Value.collapse Γ.toLftCtx γ τ).Callable D Δ.toBC (Γ.freshBelowGhost γ))
    (hvalid : BC.Env.AllValidLifetimes Γ Ω')
    (hcwf : BC.CallWF D Δ.toBC BC.LftLiveNonempty Γ τ_out) :
    (∃ out, (out.isAbort ∨ out.isOutOfFuel) ∧
      EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out ∧ Outcome.Sim D Δ Out out) ∨
    (∃ (Ω'₆ : Env) (ν' : SymbolId → SymbolId),
      (∀ Ω_fin, Reorg D Δ (Γ.freshBelowGhost γ) Ω'₆ Γ Ω_fin →
        EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) (.state .unit Γ Ω_fin)) ∧
      Env.GhostSimInvariant D Δ (Γ.freshBelowGhost γ) [] Ω'₆ ∧
      Function.Injective ν' ∧ (∀ s ∈ protectedSymbols, ν' s = ν s) ∧
      BC.EnvSubtype D Δ.toBC Γ (Ω'₆.toBCWithSymbols ν') Ω' ∧
      FrameTransport Ω.outFrames Ω'₆.outFrames ∧
      (∀ q ∈ Ω'₆.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.EndableOrNoHard D Δ Γ Ω'₆) := by
  /- PN-TODO(B18-WP4): the call part of the step, the analogue of `call_frozen_induction_step`
     (Sim/Call/ExecutionStep.lean) for `Eval-CallPtr-Body-*`, with three differences.
     (1) Context: the operand and the arguments are evaluated in `Γ₀ = Γ.freshBelowGhost γ`,
     where only `Env.GhostSimInvariant` holds; the existing caller-side lemmas
     (`arguments_sim_framed_namespace`, `restore_call_return_framed`,
     `store_held_result_namespace`) ask for `Env.SimInvariant`. Either run them in
     `Γ.freshBelow γ` (as for `heop`, `hi₁`) and promote `γ` to a ghost (`EvalOp`/`Copy` read the
     ghosts through `SharedSubtypeGhost` and `Pin`; the invariants through
     `Env.SimInvariant.promoteGhost`, PN-TODO(B18-WP1-ghost)), or generalize them to
     `Env.GhostSimInvariant`.
     (2) Entry (the RC-11-dependent part, agent A): the arguments are only typed in the mixed
     typing `⊢_ghost` of `Γ₀` (`hσ`, from `callPtr_bc_reduction`), not in BC, so
     `declared_entry_framed` (which takes BC typings `HasType … Γ.freeze`) does not apply. The
     entry environment subtyping `EnvSubtype D Δ Γ₁ ((envCall f_d σ υs).pushCallFrame Ω_m) Ω_e`
     in `Γ₁ = Γ₀.freeze` must be built from the mixed typings: the `±Γ` premises of the
     environment subtyping (promises of `Subtype-MutableBorrow`/`-ReservedLoan`, futures of
     `-ReservedBorrow`) re-established as links, function-pointer arguments re-pinned by
     `Subtype-FnPtr` against the signature of `f` (pins read at `ghosts(Γ₁)`), and, at each
     output position of a link read in `Γ₁`, a lifetime dead in `kill(Γ₀, {γ})` dead in `Γ₀` or
     the comparison protected by `-FnPtr-Link` (O-links, `doc/Proofs/llbca.typ`, *Function
     calls*, pointer calls). This depends on the RC-11 verdict (anchors of `freeze(Γ₀)` are
     only the caller-frozen anchors, so the protections by `γ` and by the lifetimes frozen by
     the call have no anchor).
     (3) Return: as for `Eval-Call` (`widen_move_named_root_framed`,
     `return_frame_cleanup_held`, `restore_call_return_framed`,
     `store_held_result_namespace`), in `Γ₀` with `Env.GhostSimInvariant`; the destination
     receives the output at the instantiated output type, whose BC image widens to `τ_out` in
     `kill(Γ₀, {γ}) = Γ` (`hσ`, `envWrite_subtype_congr`), and `Env.EndableOrNoHard` of the
     result needs `Value.noHard_of_callable_bound` (PN-TODO(B18-S4)). -/
  sorry

/-- **BC→LLBCα simulation of `Eval-CallPtr`** (B18, WP6): the pre-call reorganization
    `Reorg-FreshGhost` + `Reorg-AddConstraint` to `Γ₀ = Γ.freshBelowGhost γ` (WP1), the
    function-pointer operand, the instance (`callPtr_bc_reduction`, WP2), the call part
    (`callPtr_ghost_call`, WP4/WP5), and the return to `Γ` (`callPtr_return`, WP5). -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p op αs ops ν protectedSymbols Out hinj hty hf hc hi hv hbc
  have hopid : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
  simp only [statementWithSymbols, hopid, List.map_id, id_eq] at hbc
  cases hbc with
  | callPtr he hstart hop hαlen hαlive hlen' hτs' hτout hclosed hsat hcallables hcallable
      hmops hmτs hops hargs hacc hforget hcompat hwrite hOut =>
      injection he with hp hop' hα' hops'
      subst hp hop' hα' hops'
      rename_i m τ_fnout τ_out τ_dest π_dest Ω' nfn C τs τs' Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial, trivial, trivial⟩
      | succ n' =>
          obtain ⟨γ, hfresh⟩ := Γ.toLftCtx.exists_fresh
          have hpre : Reorg D Δ Γ Ω (Γ.freshBelowGhost γ) Ω := reorg_freshBelowGhost hfresh
          obtain ⟨-, hiγ⟩ := reorganization_freshBelow_sim hfresh hi hi.ghostsFrozen
          have hiG := hiγ.promoteGhost hfresh hi.ghostsFrozen
          have hopγ := callPtr_bc_op_transfer (γ := γ) hi hstart hop
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelow γ) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Value.fnPtr nfn C τs τ_fnout)
              hinj hstart
              (by
                intro k hk op' hget
                have hk0 : k = 0 := by simpa using hk
                subst hk0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                simpa only [operandWithSymbols_eq_self] using hopγ)
              hiγ hv
          obtain ⟨himg₁, hinv₁, hframes₁, hvars₁⟩ := hstages 1 (by simp)
          have heop := hchain 0 (by simp) op rfl
          simp only [List.range_zero, List.map_nil, List.reverse_nil, Env.consAnonList_nil,
            hl0, zero_add] at heop
          simp only [List.range_one, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append] at hinv₁ hvars₁
          have hwfv : (vl 0).WellFormed D Δ (Γ.freshBelow γ) ∅ :=
            held_value_wellFormed hinv₁ (List.mem_singleton_self _)
          have hvalidv : (vl 0).AllValidLifetimes (Γ.freshBelow γ) :=
            hinv₁.core.wellFormedAndLive.allLive (.anon, vl 0)
              (by rw [Env.bindings_consAnonList]; exact List.mem_append_left _ (by simp))
          obtain ⟨f, τs_v, τ_fn, τ_fn_0, hvl, hτfn⟩ :=
            callPtr_operand_fnPtr heop
              (by simpa only [Env.consAnonList_nil] using hiγ.closedCycles) hwfv hvalidv
              (htypes 0 (by simp))
          rw [hvl] at hwfv hvalidv hinv₁ heop
          have hi₁ := Env.SimInvariant.drop_fnPtr hinv₁
          have hv₁ : ∀ q ∈ (Ωl 1).bindings, ∀ {P name w}, Read q.2 P (.var name w) →
              w.Frozen Γ₀ := by
            intro q hq P name w hr
            apply hvars₁ q _ hr
            rw [Env.bindings_consAnonList]
            exact List.mem_append_right _ hq
          obtain ⟨f_d, lγ, hdecl, hlenα, hlγ, hlenτ, hminputs, hσ, hτi, hmoveC, hforgetC,
            hcallC, hvalΩ', hcwf⟩ :=
            callPtr_bc_reduction hi hfresh hwfv hvalidv hτfn hstart hop hαlen hαlive hlen' hτs'
              hτout hclosed hsat hcallables hcallable hmops hmτs hops hargs hacc hforget
              hcompat hwrite
          rcases callPtr_ghost_call hLower hinj hty hf hc hi hv hfresh hpre hiG heop hi₁ himg₁
              hframes₁ hv₁ hmops hops hacc hforget hcompat hwrite hOut hdecl hlenα hlγ hlenτ
              hminputs hσ hτi hmoveC hforgetC hcallC hvalΩ' hcwf with
            ⟨out, hstop, hrule, hsim⟩ |
            ⟨Ω'₆, ν', hhole, hiG₆, hinj', hagree', hwiden, hframe₆, hvars₆, hL1⟩
          · refine ⟨out, hrule, hsim, ?_, ?_, ?_⟩
            · cases out with
              | outOfFuel => trivial
              | abort => exact hsim
              | state r Γ' Ω'' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
            · cases out with
              | outOfFuel => trivial
              | abort => trivial
              | state r Γ' Ω'' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
            · cases out with
              | outOfFuel => trivial
              | abort => trivial
              | state r Γ' Ω'' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
          · obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin⟩ :=
              callPtr_return protectedSymbols hinj' hfresh hi.ghostsFrozen hf hiG₆ hwiden hvalΩ'
                hvars₆ hL1
            have hmemOut : BC.Outcome.state .unit Γ (Ω_fin.toBCWithSymbols η) ∈ Out := by
              rw [hOut, himgfin]
              exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
            exact ⟨.state .unit Γ Ω_fin, hhole Ω_fin hpost, ⟨hifin, η, η.injective, hmemOut⟩,
              ⟨η, η.injective, fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
              ⟨hframe₆.trans hframefin, hvarsfin⟩, rfl, rfl⟩
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
      cases he

end BorrowCheck.LLBCA.Call

end

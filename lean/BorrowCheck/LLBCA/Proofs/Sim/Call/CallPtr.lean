module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelowGhost
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndGhost
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrInstance
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrForget
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrOutput
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.LLBCA.Proofs.EmptyInst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.ExecutionStep
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable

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

/-- The trivial re-instantiation of the type arguments of a pointer call (RC-24), chosen when
    the call instantiates the stored type arguments themselves. -/
theorem reinstDead_list_refl (Γ : LftCtx) (τs : List BC.Value) :
    ∀ (j : Nat) τ τ'', τs[j]? = some τ → τs[j]? = some τ'' → ReinstDead Γ τ τ'' :=
  fun _ _ _ h₁ h₂ => by
    rw [h₁, Option.some.injEq] at h₂
    subst h₂
    exact ReinstDead.refl _ _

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
    lifetime instance `lγ` live in `Γ₀ = Γ.freshBelowGhost γ` (`callPtr_pin_lifetimes`: the
    instance `κ⃗'` of the pin opened at the lifetimes of the statement, collapsed in
    `kill(Γ₀, ghosts(Γ) ∪ {γ})`: the ghost `γ` where `κ'_i` is dead there) and with the type
    arguments collapsed in `kill(Γ₀, {γ}) = Γ` (every lifetime dead in `Γ`, `∅` included, becomes
    `γ`: the instance fixed by `Eval-CallPtr-Body-*`). For every substitution `σ` agreeing with
    these instances on the parameters of `f`:
    - the constraints of `f` hold in `Γ₀`;
    - the LLBCα argument values (whose BC images are the arguments `υs k` of `Eval-CallPtr`)
      have the instantiated inputs as types in the mixed typing of `Γ₁ = freeze_ptr(Γ₀)` read
      at `±Γ₁` (the links consumed by the retargeting of the callee's entry frame; their
      function-pointer leaves are either `-FnPtr-Pos` comparisons in `Γ₁` or `-Neg-Kill` leaves
      in `kill(Γ₁, ghosts)`, where `γ` is dead; this is where the counterexample E9 of the former
      BC-typed design is accepted). By P-kill they give the typing `⊢_ghost` of `Γ₀` checked by
      `Eval-CallPtr-Body-*` (`callPtr_ghost_call`). They cannot be obtained from the `⊢_ghost`
      typings alone (WP4, reports/pD7-log.md: `fn() → &∅ u32 ≤ fn() → &γ u32` holds at `∘` but
      not at `±Γ₁`);
    - the instantiated output is below the opened visible output `τ_out` in BC at
      `kill(Γ₀, {γ}) = Γ`, where `γ` is dead (the widening of E2/E3).
    The collapsed type arguments satisfy the clauses of `f` in `freeze_ptr(Γ₀)`, the body
    context of `Eval-CallPtr-Body-*` (the analogue of the (*) conditions of the function-pointer
    well-formedness; the rule itself does not check them, they are needed by the simulation of
    the callee's body). -/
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
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω')
    {values : Nat → Value}
    (hvals : ∀ k < m, (values k).toBCWithSymbols ν = υs k)
    (hwvals : ∀ k < m, (values k).WellFormed D Δ (Γ.freshBelow γ) ∅) :
    ∃ (f_d : BC.FunDecl) (lγ : List Lifetime),
      D.HasFunDecl f f_d ∧
      lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelowGhost γ) α) ∧
      τs_v.length = f_d.typeVars.length ∧
      m = f_d.inputs.length ∧
      (∀ c ∈ f_d.lifetimeConstraints,
        BC.LftLe (Γ.freshBelowGhost γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) ∧
      (∀ σ : BC.Subst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
        (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
          σ.applyTy a = Value.collapse Γ.toLftCtx γ τ) →
        (∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelowGhost γ) (some (σ.applyLft c.shorter))
            (some (σ.applyLft c.longer))) ∧
        (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
          HasTypeGhostPol D Δ (Γ.freshBelowGhost γ).freezePtr
            (.pm (Γ.freshBelowGhost γ).freezePtr) ∅ (values k) (τ.subst σ)) ∧
        BC.Subtype D Δ.toBC Γ ∅ (f_d.output.subst σ) τ_out) ∧
      (∀ τ ∈ τs_v, let τ_i := Value.collapse Γ.toLftCtx γ τ
        BC.Value.WellFormed D Δ.toBC τ_i ∧ τ_i.symbols = ∅ ∧
        τ_i.AllLiveLifetimes (Γ.freshBelowGhost γ).freezePtr) ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.moveClause j = true →
        (Value.collapse Γ.toLftCtx γ τ).isMoveable D Δ.toBC) ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.forgetClause j = true →
        BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr ∅ false
          (Value.collapse Γ.toLftCtx γ τ)) ∧
      (∀ j τ, τs_v[j]? = some τ → f_d.callableClause j = true →
        (Value.collapse Γ.toLftCtx γ τ).Callable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr) ∧
      (τ_out.AllValidLifetimes Γ ∧ BC.Env.AllValidLifetimes Γ Ω') ∧
      BC.CallWF D Δ.toBC BC.LftLiveNonempty Γ τ_out := by
  have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
  obtain ⟨f_d, hdecl, hlenτ, hpin, hwτfn, hwτs, hsym, hval, hmove, hcall⟩ :=
    fnPtr_wellFormed_unpack hwfv
  obtain ⟨lγ, hlenα, hlγ, hleninputs, hcons⟩ :=
    callPtr_pin_lifetimes hD hdecl hlenτ hwτs hsym hpin hwτfn hτfn hαlen hsat
  have hwτfn' : BC.Value.WellFormed D Δ.toBC (.fnPtr n C τs τ_fnout) :=
    hτfn ▸ hwτfn.substSymbols ν
  have hnd : f_d.lifetimes.Nodup := (hD.2 f f_d hdecl).1
  refine ⟨f_d, lγ, hdecl, hlenα, hlγ, hlenτ, hmτs.trans hleninputs, hcons, ?_,
    fun τ hτ => ?_, fun j τ hj hmc => ?_, ?_, fun j τ hj _ => ?_, ?_,
    ⟨hcallable, hτout ▸ (BC.Value.WellFormed.fnPtr_at hD hwτfn' hαlen).2.2⟩⟩
  · intro σ hσlft _
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨hs, hl⟩ := (hD.2 f f_d hdecl).validLftCtx c hc
      have h := hcons c hc
      rwa [lftSubst_of_inst hnd hσlft hs, lftSubst_of_inst hnd hσlft hl] at h
    · /- PN-TODO(B18-WP2): the argument typings at `±Γ₁` of `Γ₁ = freeze_ptr(Γ₀)` and the
         output widening.
         Arguments (BLOCKED, owner decision; reports/pD12-log.md): the conjunct is false even
         when `Γ` has no ghost. Counterexample: `f<'a>(p : for<b,b2 where b ≤ 'a> fn(&b2 u32)
         → &b u32)`, called through a pointer of visible type
         `fn(for<b,b2 where b ≤ b2> fn(&b2 u32) → &b u32)` (from `f<ρ>` after `ρ` ended, pin
         instance `'a ↦ ∅`), with an argument of type `τ' = for<b,b2 where b ≤ b2> fn(&b2 u32)
         → &b u32`. The collapse gives `'a ↦ γ` and the declared type
         `Y = for<b,b2 where b ≤ γ> fn(&b2 u32) → &b u32`. At `±Γ₁`, `τ' ≤ Y` has no
         derivation: `-FnPtr-Pos` and `-Neg-Local` need `b ≤ b2` in `Γ₁ ∪ {b, b2, b ≤ γ}`
         (false, `b` stays live), and `-Neg-Kill` (whose BC comparison holds in
         `kill(Γ₁, {γ})`, where opening kills `b`) is not protected: the output occurrence
         `b` of `Y` is live in the opened `Γ₁` and unsafe (its only upper bound is `γ`). The
         WP4 analysis (reports/pD7-log.md) only covered free lifetimes; a where-clause on a collapsed
         lifetime is the missing case. Proposal (P-SafeGhost): a rule `Safe-Ghost`
         (`o ≤*_K g` with `g ∈ G` makes `o` safe), or reading the liveness of the output
         occurrences of `protected` in `kill(Γ', G)`. With it, such leaves are `-FnPtr-Link`
         + `-Neg-Kill` leaves; the per-leaf construction (`-FnPtr-Pos` where a leaf compares
         live lifetimes only, BC in `Γ₁` by `Subtype.freshBelow` and P-mono) remains to be
         written; the step `υ_k ≤ τ'_k` lifts by `Subtype.freshBelow` and
         `SubtypeMixed.of_bc_le_pm`.
         Output, no ghost in `Γ` (`Φ = Γ`): `BC.FunDecl.sig_output_inst`
         (`Sim/Call/CallPtrOutput.lean`) gives `Γ ⊢ X_out ≤ τ_out` for the pinned instance
         `X_out = output[κ⃗[β⃗ ↦ α⃗], τ⃗''[β⃗ ↦ α⃗]]`. Remaining: `Γ ⊢ output.subst σ ≤ X_out`,
         with (i) `callPtr_pin_lifetimes` exposing `lγ = collapse_Γ(κ⃗[β⃗ ↦ α⃗])` for the same
         pin witnesses (a dead move of the lifetime arguments, `LftDeadMove.lftComp`);
         (ii) the type arguments: `τ⃗''` is fixed by the renaming (`β⃗` fresh for `τ⃗_v`) and
         off-layout equal to `τ⃗_v` (`τ⃗_v` is callable with `∅` read as live, so it has no
         dead lifetime outside its layout annotations), hence layout equivalent; `τ_j` and
         `collapse_Γ(τ_j)` are equivalent in `Γ` (`Value.CallableAt.deadMove` with
         `LftDeadMove.collapse`); (iii) the congruence of the instantiation of `f`'s
         (invariant) binders at equivalent arguments (`SubstHdr.transport` needs `WfDeclTy`
         of the signature types, or a direct induction).
         Nested case (ghosts in `Γ`): part of the nested design of all WP2 parts (RC-24,
         agent A); see agent A's PS-1 counterexample `R = fn() → for<c where c ≤ g> fn(&r u32)`
         for the output. -/
      sorry
  · exact callPtr_typeArg_collapse hD hfresh.1 (hwτs τ hτ) (hsym τ hτ) (hval τ hτ) (hcall τ hτ)
      |>.imp_right fun h => ⟨h.1, h.2.1⟩
  · have hτm := List.mem_of_getElem? hj
    exact callPtr_typeArg_collapse_moveable hD (hwτs τ hτm) (hcall τ hτm) (hmove j τ hj hmc)
  · intro j τ hj hfc
    by_cases hng : Γ.ghosts = ∅
    · exact callPtr_typeArg_collapse_forgettable hD hfresh.1 hng hdecl hlenτ hwτs hsym hpin hwτfn
        hτfn hαlen hsat j τ hj hfc
    · /- PN-TODO(B18-WP2-forget, nested): the forget clause of the collapsed type arguments in
         `freeze_ptr(Γ₀)` when `Γ` has ghosts. The pin's forget clause (RC-21, `PinForgetCl`)
         is transported by `Forgettable.collapse_of_gammaClause_typing_at` as soon as the
         opened constraints `open(α⃗, C_κ)` of the pinned signature hold in the typing context
         `Φ` of the collapse (`callPtr_typeArg_collapse_forgettable`). F-inst on the pin only
         gives them in `Ψ = kill(Γ₀, ghosts(Γ) ∪ {γ})`, which is `Γ` exactly when
         `ghosts(Γ) = ∅`. With ghosts, the collapse fixed by `Eval-CallPtr-Body-*` is taken in
         `kill(Γ₀, {γ}) = Γ`, where the ghosts are live: a constraint `g ≤ β'` or `g ≤ x` of
         `C_κ` with a ghost `g`, trivial in `Ψ` (where `g` is dead), has no counterpart in
         `Γ`, and the collapse in `Ψ` (the lemma with `Φ = Ψ`) differs from the collapse in
         `Γ` on the ghosts occurring in `τ_j`. RC-24 (reports/pA7-log.md): `Eval-CallPtr-Body-*`
         now instantiates the type parameters with the collapse of a re-instantiation `τ''_j`
         of the stored type arguments; the nested case restates this lemma with the pin's own
         re-instantiated type arguments (occurrences read dead by the pin moved to `γ`,
         `G = {γ}`), and needs the forget clause of the pin at those type arguments (RC-24,
         part 2, an invariant change planned in the log). -/
      sorry
  · have hτm := List.mem_of_getElem? hj
    exact (callPtr_typeArg_collapse hD hfresh.1 (hwτs τ hτm) (hsym τ hτm) (hval τ hτm)
      (hcall τ hτm)).2.2.2
  · have hΩ0 : BC.Env.AllValidLifetimes Γ (Ωs 0) :=
      hstart ▸ Env.SimInvariant.image_allValid hi ν
    have hchain : ∀ k ≤ m, BC.Env.AllValidLifetimes Γ (Ωs (k + 1)) := by
      intro k
      induction k with
      | zero => intro _; exact (BC.EvalOp.freshBelow (γ := γ) hop hΩ0).2
      | succ k ih =>
          intro hk
          obtain ⟨op_k, hopk⟩ : ∃ op_k, ops[k]? = some op_k :=
            ⟨ops[k], List.getElem?_eq_getElem (by omega)⟩
          exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) op_k hopk) (ih (by omega))).2
    have hτv : τ_out.AllValidLifetimes Γ := by
      have h := (BC.Value.AllValidLifetimes.fnPtr_at (evalOp_value_allValid hop hΩ0) hαlen).2.2
      have h' := BC.Value.AllValidLifetimes.rename (Γ' := Γ.toLftCtx) (σ := id)
        (fun α hα => (BC.LftLive.addLives_iff.mp hα).elim id (hαlive α)) h
      rwa [BC.Value.substLifetimes_id, ← hτout] at h'
    exact ⟨hτv, BC.EnvWrite.allValid hwrite (hchain m le_rfl) hτv⟩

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
    from the context `Γ₀ = Γ.freshBelowGhost γ`, where `γ` is a ghost that is not frozen, back to
    `Γ`. The analogue of `reorganization_endLifetimes_frameTransport_of` at `Α = {γ}`. After the
    return, the environment satisfies the simulation invariant read in the body context
    `freeze_ptr(Γ₀)` (every live lifetime frozen and an anchor, RC-11b), not in `Γ₀`: the links
    created at the entry may be protected by lifetimes that are anchors only in
    `freeze_ptr(Γ₀)` (agent A, `Tests/RC11bEntry.lean`, `caller_unsafe`). The caller invariant
    is only re-established in `Γ`, after `γ` is ended. -/
theorem reorganization_endGhost_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LLBCA.LftCtx} {γ : Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hfresh : Γ.fresh γ) (hgf : Γ.GhostsFrozen)
    (hinv : Env.SimInvariant D Δ (Γ.freshBelowGhost γ).freezePtr [] Ω)
    (hof : Env.OuterFramesFrozen Γ Ω)
    (hendable : Env.EndableOrNoHard D Δ Γ Ω)
    (hend : BC.Env.EndLifetimes D Γ.toLftCtx Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (htv : TyVarCtx.WellFormed D Δ Γ.toLftCtx) :
    ∃ Ω', Reorg D Δ (Γ.freshBelowGhost γ) Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  -- the pipeline from the reorganization invariant built in `freeze_ptr(Γ₀)` (`EndGhost.lean`;
  -- the RC-11b transport of the well-formedness is `Env.WellFormed.endGhost_ofFreezePtr`)
  have hctx : (Γ.freshBelowGhost γ).killSet {γ} = Γ := LftCtx.endLifetimes_freshBelowGhost hfresh.1
  have hgfk : ((Γ.freshBelowGhost γ).killSet {γ}).GhostsFrozen := by
    rw [hctx]
    exact hgf
  obtain ⟨Ω', hre, hsi, hto, hv, hft⟩ :=
    reorganization_endLifetimes_frameTransport_ofReorg (Γ := Γ.freshBelowGhost γ) hf
      (Env.ReorgInvariant.ofFreezePtr hfresh hgf hinv hof hendable hend htv
        (fun b hb _ _ _ hr => (hvars b hb hr).mono hf)) hinv.closedCycles hgfk
      hvars
  rw [LftCtx.endLifetimes_freshBelowGhost hfresh.1] at hre hsi
  exact ⟨Ω', hre, hsi, hto, hv, hft⟩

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
    (hi : Env.SimInvariant D Δ (Γ.freshBelowGhost γ).freezePtr [] Ω'')
    (hwiden : BC.EnvSubtype D Δ.toBC Γ (Ω''.toBCWithSymbols ν') Ω')
    (hvalid : BC.Env.AllValidLifetimes Γ Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hof : Env.OuterFramesFrozen Γ Ω'')
    (hL1 : Env.EndableOrNoHard D Δ Γ Ω'') (htv : TyVarCtx.WellFormed D Δ Γ.toLftCtx) :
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
    reorganization_endGhost_frameTransport hf hfresh hgf hi hof hL1 hend hv htv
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


/-- **Promoting the fresh lifetime to a ghost in an operand evaluation** (B18, WP1): the
    operand evaluations of the pointer call are simulated in `Γ.freshBelow γ`, where the
    simulation invariant holds, and moved to `Γ₀ = Γ.freshBelowGhost γ`, which has the same BC
    context and the extra ghost `γ`. -/
theorem EvalOp.promoteGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {γ : Lifetime}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (hfresh : Γ.fresh γ)
    (h : EvalOp D Δ (Γ.freshBelow γ) Ω op v Ω') :
    EvalOp D Δ (Γ.freshBelowGhost γ) Ω op v Ω' :=
  h.grow (LftCtx.freshBelow_ghostGrow hfresh)

/-- The arguments of a pointer call, typed at `±Γ₁` in the body context `Γ₁ = freeze_ptr(Γ₀)`,
    give the links of the entry frame into the declared environment. -/
theorem declaredEnv_subtypeGhostPol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} (Ω : Env)
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasTypeGhostPol D Δ Γ (.pm Γ) ∅ (values k) (τ.subst σ)) :
    List.Forall₂ (fun p p' : String × BC.Value =>
      p.1 = p'.1 ∧ SubtypeGhostPol D Δ Γ (.pm Γ) ∅ p.2 p'.2)
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω).toBC.bindings
      (declaredEnv f_d σ).bindings := by
  have hi : List.Forall₂
      (fun p p' : String × BC.Value =>
        p.1 = p'.1 ∧ SubtypeGhostPol D Δ Γ (.pm Γ) ∅ p.2 p'.2)
      (f_d.inputs.zipIdx.map (fun q => (q.1.1, (values q.2).toBC)))
      (f_d.inputs.map (fun p => (p.1, p.2.subst σ))) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro i hi hi'
    simp only [List.length_map, List.length_zipIdx] at hi
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact ⟨trivial, hargs i hi f_d.inputs[i].1 f_d.inputs[i].2 (List.getElem?_eq_getElem hi)⟩
  rw [FunDecl.envCall_pushCallFrame_toBC, FunDecl.envCall_toBC, declaredEnv_eq]
  apply List.rel_append
  · apply List.rel_append
    · exact List.forall₂_same.mpr (fun _ _ => ⟨rfl, .refl rfl⟩)
    · exact List.rel_reverse hi
  · exact .cons ⟨rfl, .refl rfl⟩ .nil

/-- **The entry of `Eval-CallPtr-Body-*`** (B18, WP4): the analogue of `declared_entry_framed`
    in which the arguments are typed at `±Γ₁` in the body context `Γ₁ = freeze_ptr(Γ)`
    (`Γ = Γ.freshBelowGhost γ` in the pointer call; RC-11b: every lifetime live in `Γ` is an
    anchor) instead of BC: these typings are the links of the retargeted entry frame
    (`Env.exists_retargeted_link_subtype_withCurFrame`). They are not obtained from the typings
    `⊢_ghost` checked by the rule, which do not determine them (reports/pD7-log.md, WP4), but
    from the argument typing of the call (`callPtr_bc_reduction`). -/
theorem callPtr_declared_entry_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Γ : LLBCA.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ.freezePtr []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω))
    (hvars : ∀ b ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings,
      ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasTypeGhostPol D Δ Γ.freezePtr (.pm Γ.freezePtr) ∅ (values k) (τ.subst σ))
    (hlive : ∀ τ ∈ f_d.inputs.map Prod.snd, (τ.subst σ).AllValidLifetimes Γ.freezePtr) :
    ∃ Ω_c Ω_e : Env,
      EnvSubtype D Δ Γ.freezePtr ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e ∧
      Ω_e = Ω_c.pushCallFrame Ω ∧
      Env.SimInvariant D Δ Γ.freezePtr [] Ω_e ∧
      Ω_e.toBC = declaredEnv f_d σ ∧ Ω_e.outFrames = Ω ∧
      (∀ b ∈ Ω_e.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨bs, -, hs, hi, ht⟩ := Env.exists_retargeted_link_subtype_withCurFrame
    hinv (declaredEnv_subtypeGhostPol Ω hargs) (declaredEnv_allValid hlive) hD
  have hf : (((FunDecl.envCall f_d σ values).pushCallFrame Ω).withCurFrame bs).outFrames =
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω).outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame _ bs)
  rw [Env.outFrames_pushCallFrame _ _ (FunDecl.envCall_noFrame f_d σ values)] at hf
  exact ⟨⟨bs.map (fun p => .binding p.1 p.2)⟩, _, hs,
    withCurFrame_pushCallFrame (FunDecl.envCall_noFrame f_d σ values) bs,
    hi, ht, hf, envSubtype_preserves_var_frozen hs hvars⟩

/-- **The call part of `Eval-CallPtr-Body-*` in the ghost context** (B18, WP4/WP5). From the
    pre-call reorganization to `Γ₀ = Γ.freshBelowGhost γ`, the operand and argument evaluations
    (simulated in `Γ.freshBelow γ`, where the simulation invariant holds) and the instance of
    `callPtr_bc_reduction`: either the callee stops, or it returns and every premise of
    `Eval-CallPtr-Body-Return` but the final reorganization holds, at an environment `Ω'₆`
    satisfying the simulation invariant read in the body context `freeze_ptr(Γ₀)` (RC-11b),
    whose BC image widens to the BC result `Ω'` in `kill(Γ₀, {γ}) = Γ`. The analogue of
    `call_frozen_induction_step`, with `freeze_ptr(Γ₀)` as the caller context of the callee
    simulation; the entry frame is retargeted along the argument typings at `±Γ₁`
    (`callPtr_declared_entry_framed`), whose P-kill gives the typings `⊢_ghost` of `Γ₀` checked
    by the rule. The caller's frame is deeply endable in `Γ` (RC-23): the output is anchored by
    the visible output type `τ'_out`, which is callable (`hτout_end`) and valid in `Γ`. -/
theorem callPtr_ghost_call {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n' : Nat}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (hLower : ∀ m, m < n' + 1 → SourceBlockAt D Δ Γ₀ m)
    {Γ : LLBCA.LftCtx} {Ω Ω₁ : Env} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} {ν : SymbolId → SymbolId} {protectedSymbols : Finset SymbolId}
    {Out : Set BC.Outcome} {γ : Lifetime}
    {m : Nat} {τ_out τ_dest : BC.Value} {π_dest : BC.Path} {Ω' : BC.Env}
    {Ωs : Nat → BC.Env}
    {f : String} {τs_v : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    {f_d : BC.FunDecl} {lγ : List Lifetime} {Ωa : Nat → Env} {values : Nat → Value}
    (hinj : Function.Injective ν) (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hc : Γ₀.constraints ⊆ Γ.constraints)
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : Γ.fresh γ)
    (hpre : Reorg D Δ Γ Ω (Γ.freshBelowGhost γ) Ω)
    (heop : EvalOp D Δ (Γ.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hframes₁ : Ω₁.outFrames = Ω.outFrames)
    (ha0 : Ωa 0 = Ω₁)
    (hachain : ∀ k < ops.length, ∀ op', ops[k]? = some op' →
      EvalOp D Δ (Γ.freshBelow γ)
        (Env.consAnonList ((List.range k).map values).reverse (Ωa k)) op' (values k)
        (Env.consAnonList ((List.range k).map values).reverse (Ωa (k + 1))))
    (himgm : (Ωa ops.length).toBCWithSymbols ν = Ωs (m + 1))
    (hinvm : Env.SimInvariant D Δ (Γ.freshBelow γ)
      ((List.range ops.length).map values).reverse (Ωa ops.length))
    (hframem : (Ωa ops.length).outFrames = Ω₁.outFrames)
    (hvarsm : ∀ b ∈ (Env.consAnonList ((List.range ops.length).map values).reverse
      (Ωa ops.length)).bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hmops : m = ops.length)
    (haccG : BC.EnvAccess (Γ.freshBelowGhost γ) (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforgetG : BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ) ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω')
    (hOut : Out = {.abort, .state .unit Γ Ω'})
    (hdecl : D.HasFunDecl f f_d) (hlenα : lγ.length = f_d.lifetimes.length)
    (hlγ : ∀ α ∈ lγ, BC.LftLive (Γ.freshBelowGhost γ) α)
    (hlenτ : τs_v.length = f_d.typeVars.length) (hminputs : m = f_d.inputs.length)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe (Γ.freshBelowGhost γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer))
    (hσ : ∀ σ : BC.Subst,
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
      (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
        σ.applyTy a = Value.collapse Γ.toLftCtx γ τ) →
      (∀ c ∈ f_d.lifetimeConstraints,
        BC.LftLe (Γ.freshBelowGhost γ) (some (σ.applyLft c.shorter))
          (some (σ.applyLft c.longer))) ∧
      (∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
        HasTypeGhostPol D Δ (Γ.freshBelowGhost γ).freezePtr
          (.pm (Γ.freshBelowGhost γ).freezePtr) ∅ (values k) (τ.subst σ)) ∧
      BC.Subtype D Δ.toBC Γ ∅ (f_d.output.subst σ) τ_out)
    (hτi : ∀ τ ∈ τs_v, let τ_i := Value.collapse Γ.toLftCtx γ τ
      BC.Value.WellFormed D Δ.toBC τ_i ∧ τ_i.symbols = ∅ ∧
      τ_i.AllLiveLifetimes (Γ.freshBelowGhost γ).freezePtr)
    (hmoveC : ∀ j τ, τs_v[j]? = some τ → f_d.moveClause j = true →
      (Value.collapse Γ.toLftCtx γ τ).isMoveable D Δ.toBC)
    (hforgetC : ∀ j τ, τs_v[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr ∅ false
          (Value.collapse Γ.toLftCtx γ τ))
    (hcallC : ∀ j τ, τs_v[j]? = some τ → f_d.callableClause j = true →
      (Value.collapse Γ.toLftCtx γ τ).Callable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr)
    (hτout_valid : τ_out.AllValidLifetimes Γ) (hτout_end : τ_out.Endable D Δ.toBC Γ) :
    (∃ out, (out.isAbort ∨ out.isOutOfFuel) ∧
      EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out ∧ Outcome.Sim D Δ Out out) ∨
    (∃ (Ω'₆ : Env) (ν' : SymbolId → SymbolId),
      (∀ Ω_fin, Reorg D Δ (Γ.freshBelowGhost γ) Ω'₆ Γ Ω_fin →
        EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) (.state .unit Γ Ω_fin)) ∧
      Env.SimInvariant D Δ (Γ.freshBelowGhost γ).freezePtr [] Ω'₆ ∧
      Function.Injective ν' ∧ (∀ s ∈ protectedSymbols, ν' s = ν s) ∧
      BC.EnvSubtype D Δ.toBC Γ (Ω'₆.toBCWithSymbols ν') Ω' ∧
      FrameTransport Ω.outFrames Ω'₆.outFrames ∧
      (∀ q ∈ Ω'₆.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.EndableOrNoHard D Δ Γ Ω'₆) := by
  classical
  have hwf := hD.2 f f_d hdecl
  -- the type arguments of the rule: the stored ones, collapsed in `kill(Γ₀, {γ}) = Γ`
  let τs_i := τs_v.map (Value.collapse Γ.toLftCtx γ)
  have hlenτi : τs_i.length = f_d.typeVars.length := by simp [τs_i, hlenτ]
  have hτi' : ∀ τ ∈ τs_i, BC.Value.WellFormed D Δ.toBC τ ∧ τ.symbols = ∅ ∧
      τ.AllLiveLifetimes (Γ.freshBelowGhost γ).freezePtr := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    exact hτi τ₀ h₀
  have hgetτi : ∀ (j : Nat) (τ : BC.Value), τs_i[j]? = some τ →
      ∃ τ₀, τs_v[j]? = some τ₀ ∧ τ = Value.collapse Γ.toLftCtx γ τ₀ := by
    intro j τ h
    rw [List.getElem?_map] at h
    cases hj : τs_v[j]? with
    | none => simp [hj] at h
    | some τ₀ =>
        simp only [hj, Option.map_some, Option.some.injEq] at h
        exact ⟨τ₀, rfl, h.symm⟩
  obtain ⟨σ, hσlft, hσty, hfreshσ, hfallback⟩ :=
    exists_freshSubst_with_type_fallback f_d (Γ.freshBelowGhost γ) lγ τs_i (Ωa ops.length)
      hwf.1 hwf.2.1 hlenα hlenτi
  obtain ⟨hconsσ, hargsσ, houtσ⟩ := hσ σ hσlft (by
    intro j a τ ha hτ
    have h := hσty j a ha
    rw [List.getElem?_map, hτ, Option.map_some, Option.some.injEq] at h
    exact h.symm)
  -- the type arguments and the lifetime arguments of the instantiation
  have hwargsRaw : ∀ τ ∈ τs_i, τ.WellFormed D Δ.toBC := fun τ hτ => (hτi' τ hτ).1
  have hτsym : ∀ τ ∈ τs_i, τ.symbols = ∅ := fun τ hτ => (hτi' τ hτ).2.1
  have hlargsLive : ∀ τ ∈ τs_i, τ.AllLiveLifetimes (Γ.freshBelowGhost γ).freezePtr :=
    fun τ hτ => (hτi' τ hτ).2.2
  have hlargsRaw : ∀ τ ∈ τs_i, τ.AllValidLifetimes (Γ.freshBelowGhost γ).freezePtr :=
    fun τ hτ => (hlargsLive τ hτ).allValid
  have heargsRaw : ∀ τ ∈ τs_i, τ.Endable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr :=
    BC.Values.AllLiveLifetimes.endable hwargsRaw hlargsLive
  have hmoveRaw : ∀ j τ, τs_i[j]? = some τ → f_d.moveClause j = true →
      τ.isMoveable D Δ.toBC := by
    intro j τ hget hcl
    obtain ⟨τ₀, h₀, rfl⟩ := hgetτi j τ hget
    exact hmoveC j τ₀ h₀ hcl
  have hforgetRaw : ∀ j τ, τs_i[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr ∅ false τ := by
    intro j τ hget hcl
    obtain ⟨τ₀, h₀, rfl⟩ := hgetτi j τ hget
    exact hforgetC j τ₀ h₀ hcl
  have hcallRaw : ∀ j τ, τs_i[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr := by
    intro j τ hget hcl
    obtain ⟨τ₀, h₀, rfl⟩ := hgetτi j τ hget
    exact hcallC j τ₀ h₀ hcl
  have hαsEq : f_d.lifetimes.map σ.applyLft = lγ := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases h : f_d.lifetimes[i]? with
    | none =>
        have hi' : f_d.lifetimes.length ≤ i := List.getElem?_eq_none_iff.mp h
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some α => exact (hσlft i α h).symm
  have hτsEq : f_d.typeVars.map σ.applyTy = τs_i := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    cases h : f_d.typeVars[j]? with
    | none =>
        have hj : f_d.typeVars.length ≤ j := List.getElem?_eq_none_iff.mp h
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some a => exact (hσty j a h).symm
  have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
  /- The callee runs in `Γ₁ = freeze_ptr(Γ₀)` (RC-11b); the simulation of its body takes
     `freeze_ptr(Γ₀)` as the caller context of `liftContext` (`freeze(freeze_ptr(Γ₀)) =
     freeze_ptr(Γ₀)`, `LftCtx.freezePtr_freeze`), which has the live lifetimes and the
     constraints of `Γ₀`. -/
  have hfreshσP : SubstFresh σ f_d (Γ.freshBelowGhost γ).freezePtr.toLftCtx lγ τs_i (Ωa ops.length) := hfreshσ
  have hlγP : ∀ α ∈ lγ, BC.LftLive (Γ.freshBelowGhost γ).freezePtr α := hlγ
  have hconsP : ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe (Γ.freshBelowGhost γ).freezePtr (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer) :=
    fun c hc' => (BC.Ctx.Le.freeze_self _).lftLe (hcons c hc')
  have hcontext := callee_context_morphism hwf hσlft hconsP hfreshσP
  have hghosts : (Γ.freshBelowGhost γ).freezePtr.ghosts ⊆ (Γ.freshBelowGhost γ).freezePtr.live := (Γ.freshBelowGhost γ).freezePtr.ghostsLive
  have hcontextEq := callee_liftContext_equiv hwf hσlft hlγP hcontext hghosts
  have hdeclared := declared_types_subst_wellFormed hD hwf hlenτi hσty hwargsRaw
  -- the held arguments, with the ghost promoted
  have hinvG : Env.GhostSimInvariant D Δ (Γ.freshBelowGhost γ)
      ((List.range f_d.inputs.length).map values).reverse (Ωa ops.length) := by
    simpa only [hleninputs] using hinvm.promoteGhost hfresh hi.ghostsFrozen
  have hentryVars : ∀ b ∈ (Env.consAnonList
      ((List.range f_d.inputs.length).map values).reverse (Ωa ops.length)).bindings,
      ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
    simpa only [hleninputs] using hvarsm
  have hentry := (callee_entry_core (f_d := f_d) (σ := σ) hinvG.core hinvG.closedCycles
    hinvG.borrowDepAcyclic hdeclared).toFreezePtr
  have hinputTypesPol : ∀ k < ops.length, ∀ x τ,
      f_d.inputs[k]? = some (x, τ) →
        HasTypeGhostPol D Δ (Γ.freshBelowGhost γ).freezePtr
          (.pm (Γ.freshBelowGhost γ).freezePtr) ∅ (values k) (τ.subst σ) :=
    fun k hk => hargsσ k (hmops ▸ hk)
  -- the typings `⊢_ghost` of `Γ₀` checked by the rule: P-kill, and `freeze_ptr(Γ₀)` has the
  -- live lifetimes, the constraints and the ghosts of `Γ₀`
  have hinputTypesGhost : ∀ k < ops.length, ∀ x τ,
      f_d.inputs[k]? = some (x, τ) →
        HasTypeGhost D Δ (Γ.freshBelowGhost γ) ∅ (values k) (τ.subst σ) := by
    intro k hk x τ hget
    have hle : BC.Ctx.LeExcept ∅ (Γ.freshBelowGhost γ).freezePtr.toLftCtx
        (Γ.freshBelowGhost γ).toLftCtx :=
      ⟨fun _ hc => .assum hc, fun _ _ hl => .mem hl⟩
    exact SubtypeMixed.leExcept_subset (hinputTypesPol k hk x τ hget).pkill hle
      (Finset.Subset.refl _) (by simp) (by simp) (by simp) (by simp)
  have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
      (τ.subst σ).AllValidLifetimes (Γ.freshBelowGhost γ).freezePtr := by
    intro τ hτ
    exact signature_subst_allValid hwf hσlft hσty hlγP hlargsRaw
      (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ)
  obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
    callPtr_declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
      (fun k hk => hinputTypesPol k (by omega)) hsignatureLive
  -- the callee body, as for `Eval-Call`
  have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
    hb_e.trans (declaredEnv_eq_substEnv f_d σ)
  have hΓ₀ : Γ₀.frozen ⊆ (Γ.freshBelowGhost γ).freezePtr.live :=
    fun α hα => (Γ.freshBelowGhost γ).frozenLive (hf hα)
  have hcΓ : Γ₀.constraints ⊆ (Γ.freshBelowGhost γ).freezePtr.constraints :=
    fun c hc' => Finset.mem_union_left _ (hc hc')
  have htransport := callee_sourceTransport hD hwf hlenτi.symm hσlft hσty hfallback
    hfreshσP hwargsRaw hτsym hlargsLive heargsRaw hmoveRaw hforgetRaw hcallRaw hΓ₀
  have hsig : ∀ α ∈ f_d.lifetimes,
      α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
    fun α hα => List.mem_toFinset.mpr hα
  have hi_e' : Env.SimInvariant D Δ (Γ.freshBelowGhost γ).freezePtr.freeze [] Ω_e := by
    rw [LftCtx.freezePtr_freeze]
    exact hi_e
  have hi_lift := hi_e'.equiv hcontextEq.1.1 hcontextEq.2.1 hcontextEq.1.2
  have hsaved : FrameTransport (Ωa ops.length) Ω_e.outFrames := by
    rw [hf_e]
    exact FrameTransport.refl _
  obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk f f_d hdecl hwf
  have hprepared := htransport.entry ν Ω_e protectedSymbols
  have himported : sourceCallerSymbols f_d σ (Ωa ops.length) ⊆
      sourceEntryImportedSymbols f_d σ (Ωa ops.length) Ω_e protectedSymbols := by
    intro symbol hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
  have hentryPrepared : Ω_e.toBCWithSymbols ν =
      instantiateEnvWithSymbols ν σ f_d.env := by
    rw [Env.toBCWithSymbols, hentryImage, callee_env_namespace hwf]
  have hbodyFixed : blockWithSymbols ν f_d.body = f_d.body := by
    apply checking_block_fixed
    intro s hs
    have he := callee_source_symbols_empty hwf
    have hm : s ∈ blockSymbols f_d.body ∪ f_d.output.symbols :=
      Finset.mem_union_left _ hs
    rw [he] at hm
    exact (Finset.notMem_empty s hm).elim
  have hbodyPrepared : BC.EvalBlock D f_d.tyVarCtx
      (f_d.lftCtx hwf.validLftCtx) f_d.env (blockWithSymbols ν f_d.body) Out_b := by
    rw [hbodyFixed]
    exact hbodyBC
  obtain ⟨o_b, hbodyLift, hbodyResult⟩ :=
    hLower n' (Nat.lt_succ_self _) hinj hinj
      (fun _ _ => rfl) himported Finset.subset_union_left
      (callee_source_symbols_empty hwf) hprepared
      htransport hty hΓ₀ hcΓ hsig
      (fun p hp => (funDecl_env_wellFormed hwf p hp).toV) hi_lift hentryPrepared hv_e hsaved
      hbodyPrepared
  have hprefix : Reorg D Δ (Γ.freshBelowGhost γ).freezePtr.freeze Ω_e
      (liftContext (Γ.freshBelowGhost γ).freezePtr (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Ω_e :=
    Reorg.single (.equiv hcontextEq.1 hcontextEq.2 rfl)
  have hbodyExec := hbodyLift.reorg_prefix hprefix
  rw [LftCtx.freezePtr_freeze] at hbodyExec
  -- the premises of `Eval-CallPtr-Body-*` before the body
  let ΩsP : Nat → Env := fun k => match k with
    | 0 => Ω
    | k + 1 => Ωa k
  have heopP : EvalOp D Δ (Γ.freshBelowGhost γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
    change EvalOp D Δ (Γ.freshBelowGhost γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) (Ωa 0)
    rw [ha0]
    exact EvalOp.promoteGhost hfresh heop
  have hchainP : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ (Γ.freshBelowGhost γ)
        (Env.consAnonList ((List.range k).map values).reverse (ΩsP (k + 1)))
        op_k (values k)
        (Env.consAnonList ((List.range k).map values).reverse (ΩsP (k + 2))) :=
    fun k hk op_k h => EvalOp.promoteGhost hfresh (hachain k hk op_k h)
  have hσlftP : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      BC.LftLive (Γ.freshBelowGhost γ) (σ.applyLft α) :=
    fun i α h => hlγ _ (List.mem_of_getElem? (hσlft i α h))
  have hσtyP : ∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      σ.applyTy a =
        Value.collapse ((Γ.freshBelowGhost γ).toLftCtx.killSet {γ}) γ τ := by
    intro j a τ ha hτ
    rw [LftCtx.killSet_freshBelowGhost hfresh.1]
    have h := hσty j a ha
    rw [List.getElem?_map, hτ, Option.map_some, Option.some.injEq] at h
    exact h.symm
  have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
    intro a ha
    apply hwargsRaw
    rw [← hτsEq]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have hfreshP : SubstFresh σ f_d (Γ.freshBelowGhost γ) (f_d.lifetimes.map σ.applyLft)
      (f_d.typeVars.map σ.applyTy) (ΩsP (ops.length + 1)) := by
    rw [hαsEq, hτsEq]
    exact hfreshσ
  cases o_b with
  | outOfFuel =>
      exact Or.inl ⟨.outOfFuel, Or.inr (by simp only [Outcome.isOutOfFuel]),
        .callPtrBodyStop (σ := σ) (Ωs := ΩsP) (υs := values) (m := ops.length)
          (Ω_c := Ω_c) (Ω_e := Ω_e) (γ := γ) (G := {γ})
          rfl rfl hpre heopP (LftCtx.freshBelowGhost_live_self Γ γ)
          (Finset.mem_singleton_self _) (LftCtx.freshBelowGhost_ghosts Γ γ)
          (LftCtx.freshBelowGhost_below hfresh.1) hdecl rfl hleninputs hlenτ
          hσlftP rfl (reinstDead_list_refl _ _) hσtyP hchainP hinputTypesGhost hwargsP hconsσ hfreshP rfl
          hentrySubtype hentryFrame hbodyExec
          (Or.inr (by simp only [Outcome.isOutOfFuel])), trivial⟩
  | abort =>
      have hm : BC.Outcome.abort ∈ Out := by
        rw [hOut]
        exact Set.mem_insert _ _
      exact Or.inl ⟨.abort, Or.inl (by simp only [Outcome.isAbort]),
        .callPtrBodyStop (σ := σ) (Ωs := ΩsP) (υs := values) (m := ops.length)
          (Ω_c := Ω_c) (Ω_e := Ω_e) (γ := γ) (G := {γ})
          rfl rfl hpre heopP (LftCtx.freshBelowGhost_live_self Γ γ)
          (Finset.mem_singleton_self _) (LftCtx.freshBelowGhost_ghosts Γ γ)
          (LftCtx.freshBelowGhost_below hfresh.1) hdecl rfl hleninputs hlenτ
          hσlftP rfl (reinstDead_list_refl _ _) hσtyP hchainP hinputTypesGhost hwargsP hconsσ hfreshP rfl
          hentrySubtype hentryFrame hbodyExec
          (Or.inl (by simp only [Outcome.isAbort])), hm⟩
  | state r Γ_b Ω_b =>
      obtain ⟨ρ, hρ, hsim_b, hnamespace_b, ⟨hf_b, hv_b⟩, hghosts_b⟩ := hbodyResult
      have hi_b := hsim_b.1
      obtain ⟨ν_b, hinj_b, hagree_b, hsource_b⟩ := hnamespace_b
      obtain ⟨Ξ_b, Ω_s, hmem_b, hcontext_b, hlayout_b, hsig_b, hw_s, hprepared_b⟩ :=
        SourceOutcomeWithSymbols.preimage hsource_b
      rcases hbodyOut _ hmem_b with habort | ⟨Ξ, Ω'', he, hbottoms, houtput, hle⟩
      · cases habort
      · cases he
        obtain ⟨τ_s, hlookup_s, hsub_s⟩ := houtput
        have hwτ_s := lookupVar_wellFormed hw_s hlookup_s
        have houtputSymbols : f_d.output.symbols = ∅ := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsymbols, _⟩ := hwf
          exact hsymbols _ (List.mem_append_right _ (List.mem_singleton_self _))
        have houtputFixed : f_d.output.substSymbols ρ = f_d.output := by
          calc
            f_d.output.substSymbols ρ = f_d.output.substSymbols id :=
              BC.Value.substSymbols_congr _ (by simp [houtputSymbols])
            _ = f_d.output := BC.Value.substSymbols_id _
        have hwout_s : f_d.output.WellFormed D f_d.tyVarCtx := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hwty, _⟩ := hwf
          exact hwty _ (List.mem_append_right _ (List.mem_singleton_self _))
        have hsub_ρ := hsub_s.substSymbols_of_compatRec hD
          (fun hw hl => hw.compat_substSymbols hl ρ) hwτ_s.2 hwτ_s.1
          (BC.Value.WellFormed.closed _ hwout_s)
        rw [houtputFixed] at hsub_ρ
        have houtputNS : instantiateValueWithSymbols ν σ f_d.output =
            (f_d.output.subst σ).substSymbols ν :=
          instantiate_source_value_namespace σ ν ν (fun _ _ => rfl)
            f_d.output hwout_s.toL houtputSymbols
        have hsub_inst : BC.Subtype D Δ.toBC Γ_b ∅
            (instantiateValueWithSymbols ν σ (τ_s.substSymbols ρ))
            ((f_d.output.subst σ).substSymbols ν) := by
          rw [hcontext_b, ← houtputNS]
          exact callee_subtype_namespace ν hinj hD hwf hlenτi hσlft hσty hfreshσP
            (fun α ha => Ξ_b.frozenLive (hsig_b α ha))
            hwargsRaw hlargsRaw hforgetRaw (hwτ_s.substSymbols ρ) hwout_s hsub_ρ
        have hlookup_inst :
            (instantiateEnvWithSymbols ν σ (Ω_s.substSymbols ρ)).lookupVar BC.outVar =
              some (instantiateValueWithSymbols ν σ (τ_s.substSymbols ρ)) := by
          rw [instantiate_lookupVar, lookupVar_substSymbols, hlookup_s]
          rfl
        obtain ⟨τ_actual, hlookup_actual, hlayout_out⟩ :=
          layout_lookupVar hlayout_b hlookup_inst
        have hw_actual := lookupVar_wellFormedL
          (actual_return_wellFormed hi_b ν_b) hlookup_actual
        have hwout_inst : (f_d.output.subst σ).WellFormed D Δ.toBC :=
          callee_wellFormed_subst hD hwf.2.1 hlenτi hσty hwargsRaw hwout_s
        have hw_tgt := hwout_inst.substSymbols ν
        have hw_instC := (hsub_inst.closed_iff hD).mpr hw_tgt.closed
        have hw_instRec := (hsub_inst.wellFormedL_iff hD hw_instC).mpr hw_tgt.toL
        have hsub_actual : BC.Subtype D Δ.toBC Γ_b ∅ τ_actual
            ((f_d.output.subst σ).substSymbols ν) :=
          .trans (hlayout_out.symm.subtypeV hD Δ.toBC Γ_b ∅ ⟨hw_instC, hw_instRec⟩
            hw_actual).2 hsub_inst
        have hsupport : (f_d.output.subst σ).symbols ⊆
            sourceEntryImportedSymbols f_d σ (Ωa ops.length) Ω_e protectedSymbols ∪
              (blockSymbols f_d.body ∪ f_d.output.symbols) := by
          intro symbol hs
          exact Finset.mem_union_left _
            (himported (declared_subst_symbols (Ωa ops.length) hfallback houtputSymbols hs))
        obtain ⟨τ_raw, hlookup_raw, hsub_raw⟩ :=
          return_bound_pullback_namespace hD hi_b hinj_b hagree_b hsupport
            (BC.Value.WellFormed.closed _ hwout_inst) hlookup_actual hsub_actual
        have hvalid_out : (f_d.output.subst σ).AllValidLifetimes Γ_b := by
          rw [hcontext_b]
          exact BC.Value.AllValidLifetimes.monoLive
            (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inl ha))
            (signature_subst_allValid hwf hσlft hσty hlγP hlargsRaw
              (fun τ hτ => (hwargsRaw τ hτ).closed)
              (List.mem_append_right _ (List.mem_singleton_self _)))
        have hmove_out : (f_d.output.subst σ).isMoveable D Δ.toBC := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmove_s, _⟩ := hwf
          exact callee_moveable_subst hσty hmoveRaw hmove_s
        obtain ⟨i_o, j_o, old_out, v_out, Ω_w, Ω_r,
          hget_out, hplace_out, hwiden_out, htype_out, hwrite_out,
          hmove_out_rt, hi_r, himage_r, hframes_r, hv_r, hi_w, hlook_w, hΩ_r⟩ :=
          widen_move_named_root_framed hi_b hv_b hlookup_raw hsub_raw hvalid_out hmove_out
        have houtSym : (f_d.output.subst σ).symbols = ∅ := by
          apply value_subst_symbols_empty _ houtputSymbols
          intro a
          by_cases ha : a ∈ f_d.typeVars
          · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
            exact hτsym _ (List.mem_of_getElem? (hσty j a hj))
          · rw [hfallback a ha]
            simp [BC.Value.symbols]
        have hreturned : v_out.toBCWithSymbols ν = f_d.output.subst σ := by
          rw [Value.toBCWithSymbols, htype_out]
          exact BC.Value.substSymbols_eq_self_of_symbols _ houtSym
        have hbottoms_raw : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
            ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ') := by
          intro x τ hmem
          obtain ⟨τ', hl⟩ := hbottoms x τ hmem
          exact return_bottom_lookup_namespace hlayout_b hl
        obtain ⟨hd_r, hi_pop, hpop_image, hpop_values, hpop_scope⟩ :=
          return_frame_cleanup_held hwf hentrySubtype hbodyExec hwrite_out
            hmove_out_rt hi_r hbottoms_raw hget_out himage_r
        have hover_frame : ∀ bv ∈ Ω_w.curFrame.bindings, Overwritable Ω_w bv.2 :=
          hi_w.curFrame_overwritable_of_move hlook_w hmove_out_rt.moveable_of_move
            (by rw [← hΩ_r]; exact fun p hp => (hd_r p hp).pkill)
        have hle_b : Γ_b.Le (Γ.freshBelowGhost γ).freezePtr.freeze := by
          refine ⟨?_, hghosts_b.1.trans (Finset.inter_eq_left.mpr hghosts), hghosts_b.2⟩
          rw [hcontext_b]
          have hlift := liftContext_le hσlft hfreshσP
            (fun α ha => (f_d.lftCtx hwf.validLftCtx).frozenLive (hsig α ha)) hle
          exact ⟨fun α ha => hcontextEq.2.1.1 α (hlift.1.1 α ha),
            fun α ha => hcontextEq.2.1.2.1 α (hlift.1.2.1 α ha),
            fun α β hab => hcontextEq.2.1.2.2 α β (hlift.1.2.2 α β hab)⟩
        have hle_bP : Γ_b.Le (Γ.freshBelowGhost γ).freezePtr := LftCtx.freezePtr_freeze _ ▸ hle_b
        have hcon_b : ∀ c ∈ (Γ.freshBelowGhost γ).freezePtr.constraints,
            BC.LftLe Γ_b (some c.shorter) (some c.longer) := by
          rw [hcontext_b]
          exact fun c hc => liftContext_caller_constraint hc
        have hframe_r : FrameTransport (Ωa ops.length) Ω_r.outFrames := by
          rw [hframes_r]
          exact hsaved.trans hf_b
        obtain ⟨hi_return, hreturn_image, hreturn_frame, hv_return⟩ :=
          restore_call_return_framed (Γ := (Γ.freshBelowGhost γ).freezePtr) hle_b hcon_b
            (fun α hα => Finset.mem_union_right _ (hf hα))
            hi_e.core.wellFormedAndLive.tyVarsWf hv_r hframe_r
            (Env.OuterFramesFrozen.mono (fun _ hα => Finset.mem_union_right _ hα)
              hinvG.core.outerFrozen)
            (fun _ hg => Finset.mem_union_left _ ((Γ.freshBelowGhost γ).ghostsLive hg)) hi_r hd_r
        have hcaller_image : Ω_r.popFrame.toBCWithSymbols ν = Ωs (m + 1) := by
          rw [Env.toBCWithSymbols, hreturn_image]
          simpa only [Env.toBCWithSymbols] using himgm
        have hacc_return : BC.EnvAccess (Γ.freshBelowGhost γ).freezePtr (Ω_r.popFrame.toBCWithSymbols ν)
            p .mut τ_dest π_dest := by
          rw [hcaller_image]
          exact BC.EnvAccess.freeze haccG
        have hforgetP : BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ).freezePtr ∅ false τ_dest :=
          BC.Forgettable.mono (BC.Ctx.Le.freeze_self _) hforgetG
        obtain ⟨Ω_inst, hwrite_inst⟩ := envWrite_exists (f_d.output.subst σ) hwrite
        have hwrite_return : BC.EnvWrite (Ω_r.popFrame.toBCWithSymbols ν)
            π_dest (f_d.output.subst σ) Ω_inst := by
          rw [hcaller_image]
          exact hwrite_inst
        have hmoved : v_out.toBC.isMoveable D Δ.toBC := by
          rw [htype_out]
          exact hmove_out
        have hcompat_inst : BC.Compat D (f_d.output.subst σ) τ_dest :=
          .trans (houtσ.toCompat hD hwout_inst) hcompat
        obtain ⟨v_dest, π_runtime, Ω_dest, hplace_dest, hforget_dest,
          hcompat_dest, hwrite_dest, hi_final, himage_final, hframes_final, hv_final⟩ :=
          store_held_result_namespace hinj hi_return hv_return hreturned hmoved
            hacc_return hforgetP hcompat_inst hwrite_return
        have hover_dest := hi_return.overwritable_held_place hplace_dest hforget_dest
        -- the destination premises are read in `Γ₀`, which has the BC context of `Γ₁` unfrozen
        have hplace_destG : Place (Γ.freshBelowGhost γ) Ω_r.popFrame p .mut v_dest π_runtime :=
          Place.of_freeze hplace_dest
        have hforget_destG : Forgettable D Δ (Γ.freshBelowGhost γ) ∅ false v_dest :=
          Forgettable.mono (Γ := (Γ.freshBelowGhost γ).freezePtr) (Γ' := Γ.freshBelowGhost γ)
            (BC.Ctx.Le.freeze_back (Γ.freshBelowGhost γ).toLftCtx)
            ((BC.Ctx.Le.freeze_back (Γ.freshBelowGhost γ).toLftCtx).killSet
              (Γ.freshBelowGhost γ).ghosts) hforget_dest
        have hwiden : BC.EnvSubtype D Δ.toBC Γ
            ((Ω_dest.pushAnon v_dest).toBCWithSymbols ν) Ω' := by
          have hwfin := hi_final.core.wellFormedAndLive
          rw [Env.consAnonList_nil] at hwfin
          rw [himage_final]
          refine envWrite_subtype_congr hD
            (fun Α => houtσ.mono_alpha (Finset.empty_subset _)) hwrite_inst hwrite ?_
          intro q hq
          rw [← himage_final] at hq
          exact ⟨image_bindings_closed hwfin ν q hq, image_bindings_wellFormed hwfin ν q hq⟩
        refine Or.inr ⟨Ω_dest.pushAnon v_dest, ν, ?_, hi_final, hinj, fun _ _ => rfl, hwiden,
          ?_, hv_final, ?_⟩
        · intro Ω_fin hpost
          exact .callPtrBodyReturn (σ := σ) (Ωs := ΩsP) (υs := values) (m := ops.length)
            (Ω_c := Ω_c) (Ω_e := Ω_e) (γ := γ) (G := {γ})
            rfl rfl hpre heopP (LftCtx.freshBelowGhost_live_self Γ γ)
            (Finset.mem_singleton_self _) (LftCtx.freshBelowGhost_ghosts Γ γ)
            (LftCtx.freshBelowGhost_below hfresh.1) hdecl rfl hleninputs hlenτ
            hσlftP rfl (reinstDead_list_refl _ _) hσtyP hchainP hinputTypesGhost hwargsP hconsσ hfreshP rfl
            hentrySubtype hentryFrame hbodyExec
            hle_bP hplace_out hwiden_out hwrite_out hover_frame hmove_out_rt (fun p hp => (hd_r p hp).pkill) rfl
            hplace_destG hcompat_dest hforget_destG hover_dest hwrite_dest rfl hpost rfl
        · rw [hframes_final]
          simpa only [hframem, hframes₁] using hreturn_frame
        · -- the caller's named bindings keep their erased validity at `Γ`; the destination root
          -- receives the output
          have hargsCaller : CallerTransport Ω (Ωa ops.length) := by
            refine CallerTransport.trans (EvalOp.callerTransport heop) ?_
            rw [← ha0]
            exact CallerTransport.of_chain (fun k hk =>
              EvalOp.callerTransport (hachain k hk ops[k] (List.getElem?_eq_getElem hk)))
          have hcallerValid : ∀ {x : String} {u : Value},
              (.named x, u) ∈ Ω.curFrame.bindings → u.AllValidLifetimes Γ := by
            intro x u hmem
            have h := hi.core.wellFormedAndLive.allLive _
              (Env.mem_bindings_of_mem_curFrame hmem)
            simpa only [Env.consAnonList_nil] using h
          /- The written output is anchored by the visible output type: `v_out` is read in BC
             at the instantiated output `out σ`, which is below `τ'_out` in `Γ`; `τ'_out` is
             callable, hence endable, and valid in `Γ`. -/
          have hout : v_out.EndableOrNoHardDeep D Δ Γ.toLftCtx :=
            Value.EndableOrNoHardDeep.of_anchor
              (Or.inr ⟨τ_out, by rw [htype_out]; exact houtσ, hτout_end, hτout_valid⟩)
          exact @Env.EndableOrNoHard.of_return D Δ Γ.toLftCtx Ω _ Ω_r Ω_dest _ v_out v_dest
            hcallerValid hargsCaller hframe_r hwrite_dest hout

/-- **BC→LLBCα simulation of `Eval-CallPtr`** (B18, WP6): the pre-call reorganization
    `Reorg-FreshGhost` + `Reorg-AddConstraint` to `Γ₀ = Γ.freshBelowGhost γ` (WP1), the
    function-pointer operand, the instance (`callPtr_bc_reduction`, WP2), the call part
    (`callPtr_ghost_call`, WP4/WP5), and the return to `Γ` (`callPtr_return`, WP5). -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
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
          -- the BC environments of `Eval-CallPtr` are valid in `Γ`
          have hvalid1 : BC.Env.AllValidLifetimes Γ (Ωs 1) :=
            (BC.EvalOp.freshBelow (γ := γ) hop (hstart ▸ Env.SimInvariant.image_allValid hi ν)).2
          have hvalidk : ∀ k ≤ m, BC.Env.AllValidLifetimes Γ (Ωs (k + 1)) := by
            intro k hk
            induction k with
            | zero => exact hvalid1
            | succ k ih =>
                have hk' : k < m := by omega
                have hkops : k < ops.length := hmops ▸ hk'
                exact (BC.EvalOp.freshBelow (γ := γ)
                  (hops k hk' ops[k] (List.getElem?_eq_getElem hkops)) (ih (by omega))).2
          obtain ⟨Ωa, values, ha0, hachain, hastages, hatypes⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelow γ) (ops := ops)
              (Ωr := fun k => Ωs (k + 1)) (υr := υs) hinj himg₁.symm
              (by
                intro k hk op' hget
                have hk' : k < m := hmops ▸ hk
                rw [operandWithSymbols_eq_self]
                exact (BC.EvalOp.freshBelow (γ := γ) (hops k hk' op' hget)
                  (hvalidk k (by omega))).1)
              hi₁ hv₁
          obtain ⟨himgm, hinvm, hframem, hvarsm⟩ := hastages ops.length le_rfl
          have hwvals : ∀ k < m, (values k).WellFormed D Δ (Γ.freshBelow γ) ∅ := by
            intro k hk
            apply held_value_wellFormed hinvm
            exact List.mem_reverse.mpr
              (List.mem_map.mpr ⟨k, List.mem_range.mpr (hmops ▸ hk), rfl⟩)
          obtain ⟨f_d, lγ, hdecl, hlenα, hlγ, hlenτ, hminputs, hcons, hσ, hτi, hmoveC,
            hforgetC, hcallC, ⟨hτoutValid, hvalΩ'⟩, hcwf⟩ :=
            callPtr_bc_reduction hi hfresh hwfv hvalidv hτfn hstart hop hαlen hαlive hlen' hτs'
              hτout hclosed hsat hcallables hcallable hmops hmτs hops hargs hacc hforget
              hcompat hwrite (values := values) (fun k hk => hatypes k (hmops ▸ hk)) hwvals
          have hdestValid : τ_dest.AllValidLifetimes Γ :=
            envAccess_allValid (hvalidk m le_rfl) hacc
          have hdestWf : τ_dest.WellFormed D Δ.toBC := by
            have himgm' : (Ωa ops.length).toBCWithSymbols ν = Ωs (m + 1) := by
              simpa only [hmops] using himgm
            rw [← himgm'] at hacc
            exact (envAccess_wellFormed (fun q hq => ⟨namespace_bindings_closed hinvm ν q hq,
              held_namespace_wellFormed hinvm ν q hq⟩) hacc).toWF
          have haccG : BC.EnvAccess (Γ.freshBelowGhost γ) (Ωs (m + 1)) p .mut τ_dest π_dest :=
            BC.EnvAccess.freshBelow (Or.inl rfl) hacc (hvalidk m le_rfl)
          have hforgetG : BC.Forgettable D Δ.toBC (Γ.freshBelowGhost γ) ∅ false τ_dest :=
            Forgettable.freshBelow hD hforget hdestWf hdestValid
          rcases callPtr_ghost_call hD hbchk hLower hinj hty hf hc hi hfresh hpre heop
              hframes₁ ha0 hachain (by simpa only [hmops] using himgm) hinvm
              hframem hvarsm hmops haccG hforgetG hcompat hwrite hOut hdecl hlenα hlγ hlenτ
              hminputs hcons hσ hτi hmoveC hforgetC hcallC hτoutValid
              (BC.Value.Callable.endable hcallable) with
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
                hvars₆ (Env.OuterFramesFrozen.of_outFrames_transport hframe₆ hi.core.outerFrozen)
                hL1 hi.core.wellFormedAndLive.tyVarsWf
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

module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrozenIntersection
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Retake
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.TrivEq
public import BorrowCheck.BC.Proofs.HR.CallPtrInst
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : LftCtx} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand} {ν : SymbolId → SymbolId}
      {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen →
    Γ.sealed = false →
    Env.SimInvariant D Δ Γ [] Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) (.callPtr p op αs ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op αs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Ω out

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : Env.SimInvariant D Δ Γ [.fnPtr f τs τ_fn τ_fn_0] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen, hhid⟩, hclosed, hacyc⟩ := h
  refine ⟨⟨?_, hanon, hfrozen, hhid.tail_consAnonList⟩, ?_, hacyc.tail_consAnonList⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f τs τ_fn τ_fn_0]) hclosed

/-- The BC image of an environment satisfying the invariant has valid lifetimes. -/
theorem Env.SimInvariant.image_allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
private theorem Copy.not_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
  | adt _ hv' _ _ _ => subst hv'; simp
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
theorem callPtr_operand_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    the `replace_dead` instances `τs_i` of the type arguments `τs_v`, in the form of
    `Eval-CallPtr`. -/
theorem callPtr_inst_facts {f_d : BC.FunDecl} {σ : BC.Subst} {γ : Lifetime}
    {Γ₀ : BC.LftCtx} {lγ : List Lifetime} {τs_v τs_i : List BC.Value}
    (hinst : τs_i = τs_v.map (BC.Value.replaceDead Γ₀ γ))
    (hlive : ∀ α ∈ lγ, BC.LftLive Γ₀ α)
    (hlenα : lγ.length = f_d.lifetimes.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α))
    (hlenτ : τs_i.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs_i[j]? = some (σ.applyTy a)) :
    τs_v.length = f_d.typeVars.length ∧
    (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) ∧
    (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      σ.applyTy a = BC.Value.replaceDead Γ₀ γ τ) ∧
    f_d.lifetimes.map σ.applyLft = lγ ∧
    f_d.typeVars.map σ.applyTy = τs_i := by
  refine ⟨by rw [← hlenτ, hinst, List.length_map], ?_, ?_, ?_, ?_⟩
  · intro i α h₁
    exact hlive _ (List.mem_of_getElem? (hσlft i α h₁))
  · intro j a τ h₁ h₂
    have h := hσty j a h₁
    rw [hinst, List.getElem?_map, h₂, Option.map_some, Option.some.injEq] at h
    exact h.symm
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


/-- **The BC side of the reduction of `Eval-CallPtr` to `Eval-Call`** (in the
    context `Γ.freshBelow γ`, `γ` fresh for `Γ`, where the function-pointer value
    `fnPtr(f, τ⃗_v, τ_fn, τ_fn,0)` is well formed): the arguments evaluated by BC
    `Eval-CallPtr` in `Γ` (from `Ωs 1`, the image of `Ω₁`, the environment after the
    evaluation of the pointer operand) also evaluate in the extended context, and they
    are typed against the signature of `f` instantiated with some lifetimes `lγ` live
    in `Γ.freshBelow γ` and with the `replace_dead` instances
    `τs_i = replace_dead(Γ.freshBelow γ, γ, τ⃗_v)` of the type arguments (LLBCα change
    G-2), so BC `Eval-Call` applies to the instantiated function. The final BC
    environment, where the output has the instantiated signature's type, widens to the
    one of `Eval-CallPtr`, where it has the visible output type. The lifetimes `lγ` are
    the arguments `κ^?⃗` of the function-pointer well-formedness opened at the lifetimes
    `α⃗` of the statement, their dead lifetimes (in particular `∅`) replaced with `γ`.
    `γ` is also chosen fresh for the argument values, the visible input types and the
    destination type, which thus keep their subtyping and forgettability in
    `Γ.freshBelow γ`. Proof: the pin `sig ≤ τ_fn,0 ≤ τ_fn` collapsed at `α⃗`
    (`BC.FunDecl.callPtr_collapse`), the constraints of `τ_fn,0` (its dead lifetimes
    replaced with a fresh `γ₂`) at some lifetimes `ζ⃗` live in
    `(Γ.freshBelow γ).freshBelow γ₂` (`BC.SharedSubtype.callPtr_satisfies_source`) and the
    forget clause of the function-pointer invariant collapsed at `ζ⃗`
    (`BC.Forgettable.callPtr_inst`). -/
theorem callPtr_bc_reduction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {K : LftCtx}
    {γ : Lifetime}
    {ν : SymbolId → SymbolId} {Ω₁ : Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_fnout τ_dest : BC.Value} {π_dest : BC.Path} {Ω' : BC.Env}
    {n : Nat} {C : List BC.LftVarConstraint} {αs : List Lifetime}
    {τs τs' : List BC.Value} {Ωs : Nat → BC.Env} {υs : Nat → BC.Value}
    {f : String} {τs_v : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hD : D.WellFormed)
    (hfresh : Γ.fresh γ)
    (hK : K.toLftCtx = Γ.freshBelow γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ K ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes K)
    (hτfn : τ_fn.substSymbols ν = .fnPtr n C τs τ_fnout)
    (hvalid0 : BC.Env.AllValidLifetimes Γ (Ωs 0))
    (hstart₁ : Ω₁.toBCWithSymbols ν = Ωs 1)
    (hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr n C τs τ_fnout) (Ωs 1))
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs' : ∀ (k : Nat) (τ_k : BC.Value), τs[k]? = some τ_k →
      τs'[k]? = some (BC.Value.openBody (αs.map some) τ_k))
    (hτout : τ_out = τ_fnout.openBody (αs.map some))
    (hclosed : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (αs.map some) C))
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ'_k ∈ τs', BC.Value.AllLiveLifetimes Γ τ'_k)
    (hliveout : BC.Value.AllLiveLifetimes Γ τ_out)
    (hmτs : m = τs.length) (hmops : m = ops.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)))
    (hargs : ∀ k < m, ∀ (τ_k : BC.Value), τs'[k]? = some τ_k →
      BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k)
    (hacc : BC.EnvAccess Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω')
    (hγυ : ∀ k < m, γ ∉ (υs k).allLifetimes) (hγτ' : ∀ τ ∈ τs', γ ∉ τ.allLifetimes)
    (hγdest : γ ∉ τ_dest.allLifetimes) :
    ∃ (lγ : List Lifetime) (τs_i : List BC.Value) (Ω''_bc : BC.Env),
      τs_i = τs_v.map (BC.Value.replaceDead (Γ.freshBelow γ) γ) ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelow γ) α) ∧
      BC.EvalStmt D Δ.toBC (Γ.freshBelow γ) (Ω₁.toBCWithSymbols ν)
        (statementWithSymbols ν (.call p f lγ τs_i ops))
        {.state .unit (Γ.freshBelow γ) Ω''_bc} ∧
      (∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.Subst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
        ∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelow γ) (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) ∧
      ((∀ q ∈ Ω''_bc.bindings, q.2.WellFormed D Δ.toBC) →
        BC.EnvSubtype D Δ.toBC (Γ.freshBelow γ) Ω''_bc Ω') ∧
      (∀ τ ∈ τs_i, τ.AllLiveLifetimes (Γ.freshBelow γ)) ∧
      BC.Env.AllValidLifetimes Γ Ω' ∧
      (∀ f_d, D.HasFunDecl f f_d →
        (BC.Value.substFunDecl f_d lγ τs_i f_d.output).WellFormed D Δ.toBC ∧
        BC.Subtype D Δ.toBC (Γ.freshBelow γ) ∅
          (BC.Value.substFunDecl f_d lγ τs_i f_d.output) τ_out) ∧
      BC.CallWF D Δ.toBC Γ τ_out := by
  have hγΓ : γ ∉ Γ.live := hfresh.1
  obtain ⟨f_d, hdecl, hlenτ, n₀, C₀, τs_fn, τ₀', hτ0, ⟨βs, κs, hβfr, hκlen, hpin0, -⟩,
    hwτfn, hwτs, hsym, hvτs, hmove, -, hstar, hpin1, hwτ0, -⟩ := hwfv
  simp only [Bool.false_eq_true, ↓reduceIte] at hvτs hstar
  simp only [LftCtx.extend] at hstar
  rw [hK] at hβfr hpin0 hvτs hstar hpin1
  have hvalidv₀ : τ_fn_0.AllValidLifetimes (Γ.freshBelow γ) := hK ▸ hvalidv.2.2
  have hwf := hD.funDecl hdecl
  have hop₀ := BC.EvalOp.freshBelow (γ := γ) hop hvalid0
  have hopk : ∀ k < m, ∃ op_k, ops[k]? = some op_k := by
    intro k hk
    exact ⟨ops[k], List.getElem?_eq_getElem (by omega)⟩
  have hvalid : ∀ k ≤ m, BC.Env.AllValidLifetimes Γ (Ωs (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact hop₀.2
    | succ k ih =>
        intro hk
        obtain ⟨op_k, hget⟩ := hopk k (by omega)
        exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) op_k hget) (ih (by omega))).2
  -- the pins, seen through the symbol map `ν` of BC's view; the signature is symbol free
  have hwsig := BC.FunDecl.sig_wellFormed hD hdecl βs κs hlenτ hwτs
  have hsigν : (f_d.sig βs κs τs_v).substSymbols ν = f_d.sig βs κs τs_v :=
    BC.Value.substSymbols_eq_self_of_symbols _ (BC.FunDecl.sig_symbols_empty hwf hsym)
  have hcompatν : ∀ {Δ' : BC.TyVarCtx} {τ : BC.Value}, τ.WellFormedL D Δ' → τ.LCv [] →
      BC.Compat D τ (τ.substSymbols ν) := fun hw hl => hw.compat_substSymbols hl ν
  have hpin0ν := hpin0.substSymbols_of_compatRec hD hcompatν hwsig.toL hwsig.closed
    hwτ0.closed
  rw [hsigν] at hpin0ν
  have hpin1ν := hpin1.substSymbols_of_compatRec hD hcompatν hwτ0.toL hwτ0.closed
    hwτfn.closed
  rw [hτfn] at hpin1ν
  have hwV : (BC.Value.fnPtr n C τs τ_fnout).WellFormed D Δ.toBC :=
    hτfn ▸ hwτfn.substSymbols ν
  subst hτ0
  have hvV : (BC.Value.fnPtr n C τs τ_fnout).AllValidLifetimes Γ :=
    evalOp_value_allValid hop hvalid0
  have hCγ : γ ∉ BC.LftVarConstraint.lifetimes C := fun hm =>
    hγΓ (BC.Value.lifetimes_allLive hvV γ (by
      simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hm)))
  obtain ⟨-, hwτs', hwτout'⟩ := hwV.fnPtr_at hD hαlen
  have hwτout : τ_out.WellFormed D Δ.toBC := hτout ▸ hwτout'
  have hτs'mem : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].openBody (αs.map some)) :=
    fun k hk => hτs' k τs[k] (List.getElem?_eq_getElem hk)
  have hlivek' : ∀ τ ∈ τs, (τ.openBody (αs.map some)).AllLiveLifetimes Γ := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
    exact hlivek _ (List.mem_of_getElem? (hτs'mem k hk))
  -- the pin `sig ≤ τ_fn,0 ≤ τ_fn`
  have hpin : BC.SharedSubtype D Δ.toBC (Γ.freshBelow γ) (f_d.sig βs κs τs_v)
      (.fnPtr n C τs τ_fnout) := .transRule hpin0ν hpin1ν
  have hCv : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ (Γ.freshBelow γ).live := fun x hx =>
    BC.Value.lifetimes_allLive hvalidv₀ x (by
      simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx))
  -- the collapse at `α⃗`
  obtain ⟨lγ, hlγlen, hlγlive, hinlen, hcons, hinputs, hwoutγ, houtput⟩ :=
    BC.FunDecl.callPtr_collapse hD hdecl hγΓ hβfr hκlen hlenτ hwτs hpin hwV hαlen
      hαlive hclosed hsat hlivek' (hτout ▸ hliveout)
  rw [← hτout] at houtput
  set τs_i := τs_v.map (BC.Value.replaceDead (Γ.freshBelow γ) γ) with hτs_i
  have hτs_iget : ∀ (j : Nat) (τ_j : BC.Value), τs_i[j]? = some τ_j →
      ∃ τ₀, τs_v[j]? = some τ₀ ∧ BC.Value.replaceDead (Γ.freshBelow γ) γ τ₀ = τ_j := by
    intro j τ_j h
    simpa only [hτs_i, List.getElem?_map, Option.map_eq_some_iff] using h
  have hsymi : ∀ τ ∈ τs_i, τ.symbols = ∅ := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Value.replaceDead, BC.Value.symbols_mapOptLifetimes]
    exact hsym τ₀ h₀
  -- the BC write of the instantiated output
  set τ_outγ := BC.Value.substFunDecl f_d lγ τs_i f_d.output with hτ_outγ
  obtain ⟨Ω''_bc, hwriteγ⟩ := envWrite_exists τ_outγ hwrite
  have hcompatγ : BC.Compat D τ_outγ τ_dest :=
    .trans (BC.Subtype.toCompat hD houtput hwoutγ) hcompat
  have hvalid_i : ∀ τ ∈ τs_i, τ.AllLiveLifetimes (Γ.freshBelow γ) := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    refine BC.Value.AllValidLifetimes.mapOpt_live (fun a ha => ?_) τ₀ (hvτs τ₀ h₀)
    by_cases hd : BC.LftDead (Γ.freshBelow γ) a
    · rw [BC.LftCtx.substDead_of_dead hd]
      exact Finset.mem_insert_self _ _
    · rw [BC.LftCtx.substDead_of_not_dead hd]
      rcases a with _ | x
      · exact absurd .empty hd
      · exact ha
  refine ⟨lγ, τs_i, Ω''_bc, rfl, hlγlive, ?_, ?_, ?_, hvalid_i, ?_, fun f_d' hdecl' => ?_,
    ⟨hliveout, hwτout⟩⟩
  · -- BC `Eval-Call` of the instantiated function in `Γ.freshBelow γ`
    have hstmt : statementWithSymbols ν (.call p f lγ τs_i ops) = .call p f lγ τs_i ops := by
      simp only [statementWithSymbols]
      congr 1
      · exact (List.map_congr_left (fun τ hτ =>
          BC.Value.substSymbols_eq_self_of_symbols τ (hsymi τ hτ))).trans (List.map_id _)
      · exact (List.map_congr_left (fun o _ => operandWithSymbols_eq_self ν o)).trans
          (List.map_id _)
    rw [hstmt]
    refine .call (f_d := f_d) (m := m) (τ_out := τ_outγ) (τ_dest := τ_dest)
      (π_dest := π_dest) (Ω' := Ω''_bc) (Ωs := fun k => Ωs (k + 1)) (υs := υs)
      rfl hdecl hlγlen (by simp only [hτs_i, List.length_map]; exact hlenτ) hmops
      (hmτs.trans hinlen.symm) hlγlive ?_ ?_ hcons ?_ ?_ ?_ hstart₁.symm
      (fun k hk op_k hget =>
        (BC.EvalOp.freshBelow (γ := γ) (hops k hk op_k hget) (hvalid k (by omega))).1)
      ?_ rfl (BC.EnvAccess.freshBelow (Or.inl rfl) hacc (hvalid m le_rfl))
      (BC.Forgettable.freshBelow_of_not_mem hγΓ hforget hγdest)
      hcompatγ hwriteγ rfl
    · exact hvalid_i
    · intro τ hτ
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact BC.Value.wellFormed_mapOptLifetimes hD _ (hwτs τ₀ h₀)
    · intro j τ_j hget hmc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, -, hτ'eq, -, hmv, -, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact isMoveable_replaceDead_transfer (hmv hmc)
    · intro j τ_j hget hcc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, -, hτ'eq, -, -, hcp, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact copyable_replaceDead_transfer (hcp hcc)
    · intro j τ_j hget hfc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ τ₀.allLifetimes)
      simp only [Finset.mem_union, not_or] at hγ''
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ''.1 (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, hβ', hτ'eq, -, -, -, hforg⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      obtain ⟨γ₂, hγ₂⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ (BC.Value.fnPtr n₀ C₀ τs_fn τ₀').allLifetimes ∪
          (BC.Value.fnPtr n C τs τ_fnout).allLifetimes ∪ αs.toFinset ∪ βs'.toFinset)
      have hγ₂' := hγ₂
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂'
      have hγ₂s : γ₂ ∉ (Γ.freshBelow γ).lifetimes ∪
          (BC.Value.fnPtr n₀ C₀ (τs_fn.map (BC.Value.substSymbols ν))
            (τ₀'.substSymbols ν)).allLifetimes ∪
          (BC.Value.fnPtr n C τs τ_fnout).allLifetimes ∪ αs.toFinset := by
        rw [show BC.Value.fnPtr n₀ C₀ (τs_fn.map (BC.Value.substSymbols ν))
            (τ₀'.substSymbols ν) = (BC.Value.fnPtr n₀ C₀ τs_fn τ₀').substSymbols ν by
            simp only [BC.Value.substSymbols],
          BC.Value.allLifetimes_substSymbols]
        exact fun hm => hγ₂ (Finset.mem_union_left _ hm)
      have hpin1ν' := hpin1ν
      simp only [BC.Value.substSymbols] at hpin1ν'
      obtain ⟨ζs, hζlen, hζlive, hsat₀⟩ := BC.SharedSubtype.callPtr_satisfies_source hγΓ hpin1ν'
        hwV hαlen hαlive hclosed hsat hCγ (γ₂ := γ₂) hγ₂s
      refine BC.Forgettable.callPtr_inst hζlen hγ₂'.1.1.1.1 hζlive hsat₀ hCv hγ''.1 hγ''.2
        (hβ'.mono ?_) hγ₂'.2 (hwτ0.fnPtr_at hD hβ'.1).1 (hforg hfc)
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inl (Or.inr ?_)
        simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro k hk x τ_k hget
      have hk' : k < τs.length := by omega
      obtain ⟨op_k, hgetop⟩ := hopk k hk
      have hτk := hτs'mem k hk'
      have hsubk₀ := BC.Subtype.freshBelow_of_not_mem hγΓ (hargs k hk _ hτk) (hγυ k hk)
        (hγτ' _ (List.mem_of_getElem? hτk))
      exact .transRule hsubk₀ (hinputs k hk' x τ_k hget)
  · intro f_d' hdecl' σ hσ c hc
    obtain rfl := hdecl.unique hdecl'
    have h := hcons c hc
    have hs : ∀ x ∈ f_d.lifetimes, f_d.lftSubst lγ x = some (σ.applyLft x) := by
      intro x hx
      unfold BC.FunDecl.lftSubst
      cases hidx : f_d.lifetimes.findIdx? (fun β => decide (β = x)) with
      | none => exact absurd (List.findIdx?_eq_none_iff.mp hidx x hx) (by simp)
      | some i =>
          obtain ⟨hi, hix, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
          exact hσ i x (List.getElem?_eq_some_iff.mpr ⟨hi, by simpa using hix⟩)
    have hbound := hwf.validLftCtx c hc
    rw [hs _ hbound.1, hs _ hbound.2] at h
    exact h
  · intro hwΩ
    exact envWrite_subtype_congr
      (fun Α => BC.Subtype.mono_alpha houtput (Finset.empty_subset Α)) hwriteγ hwrite hwΩ
  · exact BC.EnvWrite.allValid hwrite (hvalid m le_rfl) hliveout.allValid
  · obtain rfl := hdecl.unique hdecl'
    exact ⟨hwoutγ, houtput⟩

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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

private theorem image_bindings_wellFormedF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.WellFormed D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBCWF).substSymbols σ

private theorem image_bindings_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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

private theorem image_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
private theorem bcEnv_exists_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (Ξ : LftCtx) (Ω : BC.Env)
    (hl : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes hD Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- Ending the lifetimes of `Ξ` transports an environment widening whose target
    mentions none of them. -/
private theorem envSubtype_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ₀ Ξ : LftCtx} (hD : D.WellFormed) (hctx : BC.EndCtx Γ₀ Ξ Ξ)
    {Ω Ω' Ω_e : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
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
          have hwqF := hp.2.wf_fwd hD (hw p (List.mem_cons_self ..))
          obtain ⟨q', hq⟩ := BC.Value.existsEndLifetimes hD Ξ q.2 hwqF
          have h := BC.Subtype.endLifetimesCtx_imageRec hD hctx hp.2
            (hw p (List.mem_cons_self ..)).toL hr.2 hq
            (hl p (List.mem_cons_self ..)) hcq
          rw [Finset.image_empty] at h
          have hback := BC.Value.EndLifetimes.subtype_of_noLifetime hD hq
            (hnone q (List.mem_cons_self ..)) hwqF Ξ
          exact .cons ⟨hr.1.symm.trans hp.1, BC.SubtypeM.transRule h hback⟩
            (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
              (fun p hp => hl p (List.mem_cons_of_mem _ hp))
              (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) _ hrs)

/-- **The reorganization after `Eval-CallPtr`**: end `γ` (placed below the lifetimes `L`), then widen the
    written output to the visible output type at `Γ`. The widening is given on
    the BC image, at `Γ.freshBelowOn γ S`, under an injective symbol map `ν'`; the
    final image is taken under a permutation agreeing with `ν'` on the symbols
    of `S`. Ending `γ` before widening means that the endability premise
    concerns the environment produced by the call itself. -/
theorem callPtr_return_on {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx} {γ : Lifetime} {L : Finset Lifetime}
    {Ω'' : Env} {ν' : SymbolId → SymbolId} {Ω' : BC.Env} (S : Finset SymbolId)
    (hinj' : Function.Injective ν')
    (hfresh : Γ.fresh γ) (hL : L ⊆ Γ.live) (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hhid : Γ.hidden ⊆ Γ.live) (hseal : Γ.sealed = false)
    (hi : Env.SimInvariant D Δ (Γ.freshBelowOn γ L) [] Ω'')
    (hwiden : BC.EnvSubtype D Δ.toBC (Γ.freshBelowOn γ L) (Ω''.toBCWithSymbols ν') Ω')
    (hvalid : BC.Env.AllValidLifetimes Γ Ω')
    (havoid : ∀ p ∈ Ω'.bindings, ∀ z ∈ Γ.hidden, z ∉ p.2.lifetimes)
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ Γ Ω'') :
    ∃ Ω_fin, Reorg D Δ (Γ.freshBelowOn γ L) Ω'' Γ Ω_fin ∧ Env.SimInvariant D Δ Γ [] Ω_fin ∧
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
  have havoidΓ : ∀ p ∈ (Ω'.substSymbols η.symm).bindings, ∀ z ∈ Γ.hidden,
      z ∉ p.2.lifetimes := by
    intro p hp z hz hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [bcValue_lifetimes_substSymbols] at hm
    exact havoid q hq z hz hm
  have hk := BC.LftCtx.killSet_freshBelowOn hfresh.1 hL
  have hctx : (Γ.freshBelowOn γ L).killSet {γ} = Γ := by
    obtain ⟨Γb, H, sl⟩ := Γ
    simp only at hseal hhid hk ⊢
    subst hseal
    simp only [LftCtx.killSet, LftCtx.freshBelowOn, hk, Finset.inter_eq_left.mpr hhid]
  have hdisj : {γ} ∩ (Γ.freshBelowOn γ L).hidden = ∅ :=
    Finset.singleton_inter_of_notMem (fun h => hfresh.1 (hhid h))
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) hD ((Γ.freshBelowOn γ L).killSet {γ}) Ω''.toBC
      (by simpa only [Env.toBCWithSymbols_id, Env.consAnonList_nil] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id)
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) (Γ := Γ.freshBelowOn γ L) hf hi
      (BC.LftCtx.noOutliveFrozen_freshBelowOn hfresh.1 hL) hdisj (by rw [hctx]; exact hL1) hend hv
  rw [hctx] at hre hie
  have hsubΓ : BC.EnvSubtype D Δ.toBC Γ Ω_e.toBC (Ω'.substSymbols η.symm) := by
    rw [htoe, ← hk]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet _ _) ?_ ?_
      hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_closed hi.core.wellFormedAndLive id
    · intro q hq
      rw [hctx]
      exact BC.Value.AllValidLifetimes.noLifetimeFor (hvalidΓ q hq)
  obtain ⟨bs, -, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ havoidΓ hD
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


private theorem values_noHardPendingIn_iff {Γ : BC.LftCtx} {vs : List Value} :
    Values.NoHardPendingIn Γ vs ↔ ∀ v ∈ vs, v.NoHardPendingIn Γ := by
  induction vs with
  | nil => simp [Values.NoHardPendingIn]
  | cons v vs ih => simp [Values.NoHardPendingIn, ih]

/-- A value without hard pending lifetimes in two contexts has none in a context
    containing their common live lifetimes. -/
private theorem Value.NoHardPendingIn.of_both {Γ₁ Γ₂ Γ₃ : BC.LftCtx}
    (hmap : ∀ x, BC.LftLive Γ₁ x → BC.LftLive Γ₂ x → BC.LftLive Γ₃ x) (v : Value)
    (h₁ : v.NoHardPendingIn Γ₁) (h₂ : v.NoHardPendingIn Γ₂) : v.NoHardPendingIn Γ₃ := by
  cases v with
  | lit q l => trivial
  | ifThenElse s b w τ_i_0 τ => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | var name w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | tuple vs =>
      exact values_noHardPendingIn_iff.mpr (fun w hw => Value.NoHardPendingIn.of_both hmap w
        (values_noHardPendingIn_iff.mp h₁ w hw) (values_noHardPendingIn_iff.mp h₂ w hw))
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨hmap α₀ h₁.1 h₂.1, hmap α h₁.2 h₂.2⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      exact ⟨hmap α₀ h₁.1 h₂.1, Value.NoHardPendingIn.of_both hmap w h₁.2 h₂.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => trivial
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      rcases α with _ | a
      · trivial
      · exact hmap a h₁ h₂
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
      exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | virtualMutLoan α₀ α w τ_f τs =>
      exact ⟨hmap α₀ h₁.1 h₂.1, hmap α h₁.2.1 h₂.2.1,
        Value.NoHardPendingIn.of_both hmap w h₁.2.2 h₂.2.2⟩
  | fakeMutLoan α w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | shrLoan vis ℓ α w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | shrBorrow ℓ α₀ τ₀ α τ => exact hmap α₀ h₁ h₂
  | deadShrBorrow α τ₀ τ => trivial
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      exact ⟨hmap α₀ h₁.1 h₂.1, hmap β₀ h₁.2.1 h₂.2.1, hmap β₀ h₁.2.2.1 h₂.2.2.1,
        Value.NoHardPendingIn.of_both hmap w h₁.2.2.2 h₂.2.2.2⟩
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact ⟨hmap α₀ h₁.1 h₂.1, hmap α h₁.2.1 h₂.2.1, hmap β₀ h₁.2.2 h₂.2.2⟩
  | activatedResLoan α τ_p τ_c β τ_f w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | activatedResBorrow α τ_p β τ_f w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
      exact ⟨hmap β₀ h₁.1 h₂.1, hmap β h₁.2.1 h₂.2.1,
        Value.NoHardPendingIn.of_both hmap w h₁.2.2 h₂.2.2⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => exact hmap β₀ h₁ h₂
  | box w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | adt T n cons αs τs vs ηs τ_h_0? =>
      exact values_noHardPendingIn_iff.mpr (fun w hw => Value.NoHardPendingIn.of_both hmap w
        (values_noHardPendingIn_iff.mp h₁ w hw) (values_noHardPendingIn_iff.mp h₂ w hw))
  | bot w τ =>
      cases w with
      | none => trivial
      | some w => exact Value.NoHardPendingIn.of_both hmap w h₁ h₂
  | fnPtr f τs τ_fn τ_fn_0 => trivial
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

/-- The hard head of a node live in two contexts is live in a context containing their
    common live lifetimes. -/
private theorem Value.HardHeadLive.of_both {Γ₁ Γ₂ Γ₃ : LftCtx}
    (hmap : ∀ x, BC.LftLive Γ₁ x → BC.LftLive Γ₂ x → BC.LftLive Γ₃ x) {v : Value}
    (h₁ : v.HardHeadLive Γ₁) (h₂ : v.HardHeadLive Γ₂) : v.HardHeadLive Γ₃ := by
  cases v with
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨hmap α₀ h₁.1 h₂.1, hmap α h₁.2 h₂.2⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w => exact hmap α₀ h₁ h₂
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      rcases α with _ | a
      · trivial
      · exact hmap a h₁ h₂
  | virtualMutLoan α₀ α w τ_f τs => exact ⟨hmap α₀ h₁.1 h₂.1, hmap α h₁.2 h₂.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ => exact hmap α₀ h₁ h₂
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      exact ⟨hmap α₀ h₁.1 h₂.1, hmap β₀ h₁.2 h₂.2⟩
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact ⟨hmap α₀ h₁.1 h₂.1, hmap α h₁.2.1 h₂.2.1, hmap β₀ h₁.2.2 h₂.2.2⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w => exact ⟨hmap β₀ h₁.1 h₂.1, hmap β h₁.2 h₂.2⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => exact hmap β₀ h₁ h₂
  | lit | var | tuple | deadMutBorrow | cyclicMutBorrow | fakeMutLoan | shrLoan
  | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr
  | ifThenElse =>
      trivial

/-- One step of `Value.HardCovered.of_write_noHard`. -/
private theorem Value.HardCovered.noHard_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₁ Γ₂ Γ : LftCtx} (hmap : ∀ x, BC.LftLive Γ₁ x → BC.LftLive Γ₂ x → BC.LftLive Γ x)
    {n n' c c' : Value} {e : PathElem}
    (hn : n.NoHardPendingIn Γ₁) (hn' : n'.NoHardPendingIn Γ₂)
    (hhead : n.HardHeadLive Γ₁ → n'.HardHeadLive Γ₁)
    (hchild : n.childAt e = some c) (hchild' : n'.childAt e = some c')
    (hother : ∀ e' c'', n'.childAt e' = some c'' → e' ≠ e → n.childAt e' = some c'')
    (hc : c.NoHardPendingIn Γ₁ → c'.NoHardPendingIn Γ₂ → c'.HardCovered D Δ Γ) :
    n'.HardCovered D Δ Γ := by
  refine .node (Value.HardHeadLive.of_both hmap (hhead hn.hardHeadLive) hn'.hardHeadLive)
    fun e' c'' h => ?_
  by_cases he : e' = e
  · subst he
    rw [hchild'] at h
    cases h
    exact hc (hn.childAt hchild) (hn'.childAt hchild')
  · exact (Value.NoHardPendingIn.of_both hmap c'' (hn.childAt (hother e' c'' h he))
      (hn'.childAt h)).hardCovered

/-- Writing a value covered by endable sources into a value without hard head (in `Γ₁`)
    giving a value without hard head (in `Γ₂`) gives a value covered by endable sources in
    every context containing the common live lifetimes of `Γ₁` and `Γ₂`. -/
private theorem Value.HardCovered.of_write_noHard {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₁ Γ₂ Γ : LftCtx} (hmap : ∀ x, BC.LftLive Γ₁ x → BC.LftLive Γ₂ x → BC.LftLive Γ x) :
    ∀ {u w u' : Value} {P : PathElems}, Write u P w u' → w.HardCovered D Δ Γ →
      u.NoHardPendingIn Γ₁ → u'.NoHardPendingIn Γ₂ → u'.HardCovered D Δ Γ := by
  intro u w u' P hwrite
  induction hwrite with
  | base hP hout =>
      intro hw' _ _
      subst hP hout
      exact hw'
  | var hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | var => exact absurd rfl he
          | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | derefBox hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | derefMutBorrow hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | cyclicMutBorrow hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | cycle => exact absurd rfl he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | virtualMutLoan hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | fakeMutLoan hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | bot hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | shrLoan hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | activatedResBorrow hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | resLoan hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | activatedResLoan hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | cyclicResLoan hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | ifThenElse hv hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      exact Value.HardCovered.noHard_step hmap hn hn' id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | ifThenElse => exact absurd rfl he
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hmap hn hn' id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn hn'
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hmap hn hn' id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc hc' => ih hw' hc hc')

private theorem llbcaLftCtx_ext {Γ₁ Γ₂ : LftCtx} (hb : Γ₁.toLftCtx = Γ₂.toLftCtx)
    (hH : Γ₁.hidden = Γ₂.hidden) (hs : Γ₁.sealed = Γ₂.sealed) : Γ₁ = Γ₂ := by
  obtain ⟨Γb₁, H₁, s₁⟩ := Γ₁
  obtain ⟨Γb₂, H₂, s₂⟩ := Γ₂
  simp only at hH hs hb
  subst hH hs hb
  rfl

/-- The context of `Eval-CallPtr`, with `γ` below the visible lifetimes `V` of `Γ`, has
    the BC view `toBC(Γ)` with `γ` below every live lifetime. -/
private theorem freshBelowOn_toBC {Γ : LftCtx} {γ : Lifetime} (hw : Γ.HiddenCtxWf)
    (hw₀ : (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).HiddenCtxWf) (hγ : γ ∉ Γ.live) :
    (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).toBC = Γ.toBC.freshBelow γ := by
  apply bcLftCtx_ext
  · rw [hw₀.toBC_live]
    change insert γ (Γ.live ∪ (Γ.live \ Γ.hidden)) \ Γ.hidden = insert γ Γ.toBC.live
    rw [hw.toBC_live]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hx | hx, hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hn⟩
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact ⟨Or.inl rfl, fun hh => hγ (hw.1 hh)⟩
      · exact ⟨Or.inr (Or.inl hx.1), hx.2⟩
  · rw [hw₀.toBC_frozen]
    change Γ.frozen = Γ.toBC.frozen
    rw [hw.toBC_frozen]
  · rw [hw₀.toBC_constraints]
    change Γ.constraints ∪ (Γ.live \ Γ.hidden).image (fun l => (⟨γ, l⟩ : BC.LftConstraint)) =
      Γ.toBC.constraints ∪ Γ.toBC.live.image (fun l => (⟨γ, l⟩ : BC.LftConstraint))
    rw [hw.toBC_constraints, hw.toBC_live]

/-- The context `Γ₀ ◁ Γ'` after a call made with `γ` below the visible lifetimes `V` of
    the caller is `Γ ◁ Γ'` with `γ` below `V`. -/
private theorem freshBelowOn_retake {Γ : LftCtx} (Γ' : LftCtx) (γ : Lifetime)
    (hw : Γ.HiddenCtxWf) (hw₀ : (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).HiddenCtxWf)
    (hγ : γ ∉ Γ.live) :
    (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).retake Γ' =
      (Γ.retake Γ').freshBelowOn γ (Γ.live \ Γ.hidden) := by
  have h₁ := LftCtx.retake_sets (Γ := Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) Γ' hw₀
  have h₂ := LftCtx.retake_sets (Γ := Γ) Γ' hw
  refine llbcaLftCtx_ext (bcLftCtx_ext ?_ ?_ ?_) rfl rfl
  · rw [h₁.1]
    change _ = insert γ ((Γ.retake Γ').live ∪ (Γ.live \ Γ.hidden))
    rw [h₂.1]
    change (insert γ (Γ.live ∪ (Γ.live \ Γ.hidden)) \ Γ.hidden) ∪ Γ'.hidden = _
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (⟨rfl | hx | hx, hn⟩ | hx)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hx, hn⟩)
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl (Or.inr hx))
    · rintro (rfl | (hx | hx) | hx)
      · exact Or.inl ⟨Or.inl rfl, fun hh => hγ (hw.1 hh)⟩
      · exact Or.inl ⟨Or.inr (Or.inl hx.1), hx.2⟩
      · exact Or.inr hx
      · exact Or.inl ⟨Or.inr (Or.inl hx.1), hx.2⟩
  · rw [h₁.2.1]
    change _ = (Γ.retake Γ').frozen
    rw [h₂.2.1]
    rfl
  · rw [h₁.2.2]
    change _ = (Γ.retake Γ').constraints ∪
      (Γ.live \ Γ.hidden).image (fun l => (⟨γ, l⟩ : BC.LftConstraint))
    rw [h₂.2.2]
    rfl

/-- BC environment subtyping along a weakening except on `Z`, for environments
    avoiding `Z`. -/
private theorem envSubtype_leExcept {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Z : Finset Lifetime} {Γ₁ Γ₂ : BC.LftCtx} (hle : BC.Ctx.LeExcept Z Γ₁ Γ₂)
    (hZ : ∀ z ∈ Z, z ∉ Γ₁.live) {Ω Ω' : BC.Env} (hs : BC.EnvSubtype D Δ Γ₁ Ω Ω')
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed)
    (hΩ : BCEnvAvoids Z Ω) (hΩ' : BCEnvAvoids Z Ω') :
    BC.EnvSubtype D Δ Γ₂ Ω Ω' := by
  unfold BC.EnvSubtype at hs ⊢
  unfold BCEnvAvoids at hΩ hΩ'
  generalize Ω.bindings = ps at hs hΩ hwΩ
  generalize Ω'.bindings = qs at hs hΩ'
  induction hs with
  | nil => exact .nil
  | @cons p q ps qs hpq _ ih =>
      have hwp := hwΩ p (List.mem_cons_self ..)
      exact .cons ⟨hpq.1, (subtypeBlock_leExcept_nl hD hle hZ).2.1 hpq.2 hwp.1 hwp.2
          (hΩ p (List.mem_cons_self ..)) (hΩ' q (List.mem_cons_self ..))
          BC.LftSet.lifetimes_empty⟩
        (ih (fun r hr => hΩ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hwΩ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hΩ' r (List.mem_cons_of_mem _ hr)))

/-- The premises of `Eval-CallPtr` on the lifetime instantiation, in the LLBCα context
    `Γ`, from those of BC's `Eval-Call` in its BC view: the lifetimes live in `toBC(Γ)`
    are live and not hidden. -/
private theorem callPtr_lifetime_premises {D : BC.DeclCtx} {Γ : LftCtx} (hD : D.WellFormed)
    (hw : Γ.HiddenCtxWf) {f : String} {f_d : BC.FunDecl} (hdecl : D.HasFunDecl f f_d)
    {σ : BC.Subst}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ.toBC (σ.applyLft α))
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe Γ.toBC (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) :
    (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ (σ.applyLft α)) ∧
    (∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe Γ (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) := by
  refine ⟨fun i α h => hw.live (hσlft i α h), fun c hc => hw.lftLe (hcons c hc) ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hD.funDecl hdecl).validLftCtx c hc).1
  exact hw.lftAvoids_of_live (hσlft i _ hi)

/-- **BC→LLBCα simulation of `Eval-CallPtr`**, reduced to the simulation of
    `Eval-Call`: the pointer operand is evaluated in `Γ`, a fresh `γ` is put below the
    live lifetimes (`Γ.freshBelow γ`), the call of `f` instantiated with the
    `replace_dead` instances of the stored type arguments is simulated there, and `γ` is
    ended after the call (`callPtr_return_on`), the caller resuming in `Γ ◁ Γ'` when the
    callee returns with hidden lifetimes. -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    (hcall : CallFrozenInductionStep D Δ Γ₀) :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p op αs ops ν protectedSymbols Out hinj hty hf hc hfh hseal hi hv hbc
  have hw : Γ.HiddenCtxWf := hi.hiddenCtxWf
  have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
  cases hbc with
  | callPtr he hstart hop hαlen hαlive hlen' hτs' hτout hclosed hsat hlivek
      hliveout hmops hmτs hops hargs hacc hforget hcompat hwrite hOut =>
      injection he with hp hop' hα' hops'
      subst hp
      subst hop'
      subst hα'
      subst hops'
      rename_i m τ_fnout τ_out τ_dest π_dest Ω' nfn C τs τs' Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
      | succ n' =>
          obtain ⟨γ, hγ⟩ := BC.Lifetime.exists_fresh (Γ.live ∪
            (Finset.range m).biUnion (fun k => (υs k).allLifetimes) ∪
            BC.Values.allLifetimes τs' ∪ τ_dest.allLifetimes)
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or,
            not_exists, not_and] at hγ
          obtain ⟨⟨⟨hγΓ, hγυ⟩, hγτ'⟩, hγdest⟩ := hγ
          have hfresh : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr hγΓ
          have hγB : Γ.toBC.fresh γ := BC.LftCtx.fresh_iff.mpr (fun hl => hγΓ (hw.live hl))
          -- `γ` is placed below the visible lifetimes `V = toBC(Γ).live` only
          obtain ⟨hpre, hiγ⟩ := reorganization_freshBelowOn_sim (S := Γ.live \ Γ.hidden) hfresh
            Finset.sdiff_subset (fun l hl => (Finset.mem_sdiff.mp hl).2) hi
          have hwγ : (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).HiddenCtxWf := hiγ.hiddenCtxWf
          have hΓγBC : (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).toBC = Γ.toBC.freshBelow γ :=
            freshBelowOn_toBC hw hwγ hγΓ
          -- the BC image is valid in `toBC(Γ)`
          have hvalid0 : BC.Env.AllValidLifetimes Γ.toBC (Ωs 0) := by
            intro q hq
            rw [hstart] at hq
            exact hw.allValid_toBC (Env.SimInvariant.image_allValid hi ν q hq)
              (hi.toBC_avoids ν q hq)
          have hopB := (BC.EvalOp.freshBelow (γ := γ) hop hvalid0).1
          rw [← hΓγBC] at hopB
          have hopγ := (hwγ.evalOp hopB (by rw [hstart]; exact hi.toBC_avoids ν)).1
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelowOn γ (Γ.live \ Γ.hidden))
              (ops := [op]) (Ωr := Ωs) (υr := fun _ => BC.Value.fnPtr nfn C τs τ_fnout)
              hinj hf hfh (fun c hc' => .assum (Finset.mem_union_left _ (hc hc'))) hty hstart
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
          have hwfv : (vl 0).WellFormed D Δ (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) ∅ :=
            held_value_wellFormed hinv₁ (List.mem_singleton_self _)
          have hvalidv : (vl 0).AllValidLifetimes (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) :=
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
          /- the pointer's well-formedness at the BC view `K` of the context, where its type
             arguments' dead lifetimes (in particular the hidden lifetimes of `Γ`) and its
             pinned type are ended -/
          let K : LftCtx := { toLftCtx := Γ.toBC.freshBelow γ, hidden := ∅ }
          obtain ⟨-, -, -, -, -, -, -, -, -, hwτfn, -, -, -, -, -, -, -, hwτ0, -⟩ := id hwfv
          have hle₀ : BC.Ctx.Le (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).toLftCtx
              (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).toBC :=
            ⟨fun c hc => .assum (by rw [hwγ.toBC_constraints]; exact hc),
              fun x hx => .mem fun hl => hx (hwγ.live hl)⟩
          rw [hΓγBC] at hle₀
          have hmono : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ K ∅ true :=
            (Value.WellFormed.fnPtr_toPermissive hD hwfv).fnPtr_mono hD hle₀
              (fun h => by simp at h)
          have hended := Value.WellFormed.fnPtr_endDead hD hmono
            (BC.Value.EndLifetimes.endDead hD (Γ.toBC.freshBelow γ) hwτfn)
            (BC.Value.EndLifetimes.endDead hD (Γ.toBC.freshBelow γ) hwτ0)
          have hτfnB : τ_fn.AllValidLifetimes Γ.toBC := by
            have h := evalOp_value_allValid hop hvalid0
            rw [← hτfn] at h
            exact (allValidLifetimes_substSymbols ν _ _).mp h
          have hτfnK : τ_fn.AllValidLifetimes (Γ.toBC.freshBelow γ) :=
            BC.Value.AllValidLifetimes.monoLive (fun _ hα => Finset.mem_insert_of_mem hα) hτfnB
          rw [show τ_fn.endDeadLifetimes K = τ_fn from endDead_self_of_valid hτfnK] at hended
          have hvalE : (Value.fnPtr f (τs_v.map (BC.Value.endDeadLifetimes K)) τ_fn
              (τ_fn_0.endDeadLifetimes K)).AllValidLifetimes K := by
            refine ⟨?_, hτfnK, BC.Value.AllValidLifetimes.endDead (fun _ _ h => h) hvalidv.2.2⟩
            intro τ hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            exact BC.Value.AllValidLifetimes.endDead (fun _ _ h => h) (hvalidv.1 τ₀ h₀)
          obtain ⟨lγ, τs_i, Ω''_bc, hinst, hlγ, hbcCall, hcons, hwidenFn, hvalid_i, hvalΩ', hsig,
              hcwf⟩ :=
            callPtr_bc_reduction (K := K) hD hγB rfl (hended.fnPtr_toStrict hD hvalE) hvalE hτfn
              hvalid0 himg₁ hop hαlen hαlive hτs' hτout hclosed hsat hlivek hliveout hmτs hmops
              hops hargs hacc hforget hcompat hwrite hγυ
              (fun τ hτ hm => hγτ' (BC.Values.mem_foldl_allLifetimes hτ hm)) hγdest
          have hinstγ : τs_i = τs_v.map
              (BC.Value.replaceDead (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).toBC γ) := by
            rw [hinst, List.map_map, hΓγBC]
            exact List.map_congr_left (fun u _ => BC.replaceDead_endDead_of (fun _ h => h) u)
          rw [← hΓγBC] at hlγ hcons
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsymv, -⟩ := hwfv
          have hτsym : ∀ τ ∈ τs_i, τ.symbols = ∅ := by
            intro τ hτ
            rw [hinstγ] at hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Value.replaceDead, BC.Value.symbols_mapOptLifetimes]
            exact hsymv τ₀ h₀
          obtain ⟨out, he_c, ho_c, hn_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ := Γ.freshBelowOn γ (Γ.live \ Γ.hidden))
              (protectedSymbols := protectedSymbols) hinj
              hτsym hty hf (fun c hc' => Finset.mem_union_left _ (hc hc')) hfh rfl hi₁ hv₁
              (by rw [hΓγBC]; exact hbcCall)
          have hγlive : BC.LftLive (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) γ :=
            Finset.mem_insert_self _ _
          cases he_c with
          | callOutOfFuel hs hn ho => exact absurd hn (by omega)
          | callBodyStop hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hstop =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ mC Ω_c Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              obtain ⟨hlenτP, hσlftB, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hinstγ hlγ hlenα hσlft hlenτ hσty
              obtain ⟨hσlftP, hconsP⟩ :=
                callPtr_lifetime_premises hD hwγ hdecl hσlftB (hcons f_d hdecl σ hσlft)
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) Ω op
                  (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) Ω op
                  (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d (Γ.freshBelowOn γ (Γ.live \ Γ.hidden))
                  (f_d.lifetimes.map σ.applyLft) (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out :=
                .callPtrBodyStop (σ := σ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs hlenτP
                  hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  hconsP hfreshP hΓ₁ hentry hΩe hbody hstop
              refine ⟨out, hrule, ?_, ?_, ?_⟩
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
          | callBodyReturn hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hle hplace hwiden hwriteO hover hmove
              hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ'' ho =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out v_dest π_destR Ω'₅ Ωr mC Ω_c
                Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              set Γt := Γ.retake Γ' with hΓt
              have hΓtL := LftCtx.retake_sets (Γ := Γ) Γ' hw
              have hΓr : (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).retake Γ' =
                  Γt.freshBelowOn γ (Γ.live \ Γ.hidden) :=
                freshBelowOn_retake Γ' γ hw hwγ hγΓ
              obtain ⟨hlenτP, hσlftB, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hinstγ hlγ hlenα hσlft hlenτ hσty
              obtain ⟨hσlftP, hconsP⟩ :=
                callPtr_lifetime_premises hD hwγ hdecl hσlftB (hcons f_d hdecl σ hσlft)
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) Ω op
                  (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelowOn γ (Γ.live \ Γ.hidden)) Ω op
                  (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d (Γ.freshBelowOn γ (Γ.live \ Γ.hidden))
                  (f_d.lifetimes.map σ.applyLft) (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              obtain ⟨-, hir, -⟩ := ho_c
              obtain ⟨ν', hinj', hagree', hmem'⟩ := hn_c
              simp only [Set.mem_singleton_iff, BC.Outcome.state.injEq] at hmem'
              have himgr : Ωr.toBCWithSymbols ν' = Ω''_bc := hmem'.2.2
              -- the hidden lifetimes of the callee are not visible in the caller's context
              have hdisj : ∀ z ∈ Γ'.hidden, z ∉ (Γ.toBC.freshBelow γ).live := by
                intro z hz hzl
                have hl : BC.LftLive ((Γ.freshBelowOn γ (Γ.live \ Γ.hidden)).retake Γ').toBC z := by
                  rw [hmem'.2.1]
                  exact hzl
                exact hir.hiddenCtxWf.not_hidden hl hz
              have hdisjB : ∀ z ∈ Γ'.hidden, z ∉ Γ.toBC.live := fun z hz hzl =>
                hdisj z hz (Finset.mem_insert_of_mem hzl)
              have hdisjV : ∀ z ∈ Γ'.hidden, z ∉ Γ.live \ Γ.hidden := fun z hz hzl =>
                hdisjB z hz (by rw [hw.toBC_live]; exact hzl)
              have hΓtBC : Γt.toBC = Γ.toBC := LftCtx.retake_toBC Γ' hw hdisjV
              have hΓtLive : ∀ α, BC.LftLive Γ.toBC α → BC.LftLive Γt α := by
                intro α hα
                change α ∈ Γt.live
                rw [hΓtL.1]
                exact Finset.mem_union_left _ (by rw [← hw.toBC_live]; exact hα)
              have hleT : BC.Ctx.LeExcept Γ'.hidden Γ.toBC Γt.toLftCtx := by
                refine ⟨fun c hc => .assum ?_, fun x hx hn => .mem fun hl => hn ?_⟩
                · change c ∈ Γt.constraints
                  rw [hΓtL.2.2, ← hw.toBC_constraints]
                  exact hc
                · change x ∈ Γt.live at hl
                  change x ∈ Γ.toBC.live
                  rw [hΓtL.1] at hl
                  rw [hw.toBC_live]
                  rcases Finset.mem_union.mp hl with hl | hl
                  · exact hl
                  · exact absurd hl hx
              have hirt : Env.SimInvariant D Δ (Γt.freshBelowOn γ (Γ.live \ Γ.hidden)) [] Ωr :=
                hΓr ▸ hir
              have hsubX : BC.EnvSubtype D Δ.toBC (Γ.toBC.freshBelow γ)
                  (Ωr.toBCWithSymbols ν') Ω' := by
                rw [himgr]
                exact hwidenFn (himgr ▸ image_bindings_wellFormedF hir.core.wellFormedAndLive ν')
              have hsubR : BC.EnvSubtype D Δ.toBC (Γt.freshBelowOn γ (Γ.live \ Γ.hidden))
                  (Ωr.toBCWithSymbols ν') Ω' := by
                refine envSubtype_leExcept hD (Z := Γ'.hidden) ?_ hdisj hsubX
                  (fun q hq => ⟨image_bindings_wellFormed hir.core.wellFormedAndLive ν' q hq,
                    image_bindings_closed hir.core.wellFormedAndLive ν' q hq⟩)
                  (hir.toBC_avoids ν')
                  (fun q hq z hz hm => hdisjB z hz
                    (BC.Value.AllValidLifetimes.live_of_mem _ (hvalΩ' q hq) hm))
                refine ⟨fun c hc => .assum ?_, fun x hx hn => .mem fun hl => hn ?_⟩
                · change c ∈ (Γt.toLftCtx.freshBelowOn γ (Γ.live \ Γ.hidden)).constraints
                  change c ∈ Γ.toBC.constraints ∪
                    Γ.toBC.live.image (fun l => (⟨γ, l⟩ : BC.LftConstraint)) at hc
                  rw [hw.toBC_constraints, hw.toBC_live] at hc
                  simp only [BC.LftCtx.freshBelowOn]
                  rw [hΓtL.2.2]
                  exact hc
                · change x ∈ (Γt.toLftCtx.freshBelowOn γ (Γ.live \ Γ.hidden)).live at hl
                  change x ∈ insert γ Γ.toBC.live
                  rw [hw.toBC_live]
                  have hl' : x = γ ∨ x ∈ Γt.live ∨ x ∈ Γ.live \ Γ.hidden := by
                    simpa only [BC.LftCtx.freshBelowOn, Finset.mem_insert, Finset.mem_union]
                      using hl
                  rw [hΓtL.1, Finset.mem_union] at hl'
                  rcases hl' with rfl | (hl | hl) | hl
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem hl
                  · exact absurd hl hx
                  · exact Finset.mem_insert_of_mem hl
              have hvalΩt : BC.Env.AllValidLifetimes Γt Ω' := fun q hq =>
                BC.Value.AllValidLifetimes.monoLive hΓtLive (hvalΩ' q hq)
              have hγt : Γt.fresh γ := by
                refine BC.LftCtx.fresh_iff.mpr ?_
                rw [hΓtL.1, Finset.mem_union, not_or]
                exact ⟨fun h => hγΓ (Finset.mem_sdiff.mp h).1,
                  fun hz => hdisj γ hz (Finset.mem_insert_self _ _)⟩
              -- the lifetimes live after the call (`γ` still below the visible ones) that are
              -- live in `Γ` are live in `Γ ◁ Γ'`
              have hliveT : ∀ x, BC.LftLive (Γt.freshBelowOn γ (Γ.live \ Γ.hidden)) x →
                  x = γ ∨ x ∈ Γ.live \ Γ.hidden ∨ x ∈ Γ'.hidden := by
                intro x hl
                change x ∈ (Γt.toLftCtx.freshBelowOn γ (Γ.live \ Γ.hidden)).live at hl
                have hl' : x = γ ∨ x ∈ Γt.live ∨ x ∈ Γ.live \ Γ.hidden := by
                  simpa only [BC.LftCtx.freshBelowOn, Finset.mem_insert, Finset.mem_union]
                    using hl
                rw [hΓtL.1, Finset.mem_union] at hl'
                rcases hl' with rfl | (hl' | hl') | hl'
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hl')
                · exact Or.inr (Or.inr hl')
                · exact Or.inr (Or.inl hl')
              have hmapT : ∀ x, BC.LftLive Γ x →
                  BC.LftLive (Γt.freshBelowOn γ (Γ.live \ Γ.hidden)) x → BC.LftLive Γt x := by
                intro x hx hl
                change x ∈ Γt.live
                rw [hΓtL.1]
                rcases hliveT x hl with rfl | hl | hl
                · exact absurd hx hγΓ
                · exact Finset.mem_union_left _ hl
                · exact Finset.mem_union_right _ hl
              /- the frozen provenance of the opaque payloads, restricted to the hidden
                 lifetimes of `Γ₀` that the callee did not reveal: a payload is valid after
                 the call, where a revealed hidden lifetime of `Γ` is no longer live -/
              let Γ₀s : LftCtx :=
                { toLftCtx := Γ₀.toLftCtx, hidden := Γ₀.hidden ∩ (Γ.frozen ∪ Γ'.hidden) }
              have hft : Γ₀s.hiddenFrozen.frozen ⊆ Γt.hiddenFrozen.frozen := by
                intro x hx
                change x ∈ Γ₀.frozen ∪ Γ₀.hidden ∩ (Γ.frozen ∪ Γ'.hidden) at hx
                change x ∈ Γt.frozen ∪ Γ'.hidden
                rw [hΓtL.2.1]
                rcases Finset.mem_union.mp hx with h | h
                · exact Finset.mem_union_left _ (hf h)
                · exact (Finset.mem_inter.mp h).2
              obtain ⟨hframeR, hvarsR⟩ := hframe_c
              have hvarsS : ∀ q ∈ Ωr.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
                  w.Frozen Γ₀s := by
                intro q hq P name w hr
                have hvq := hirt.core.wellFormedAndLive.allLive q
                  (by simpa only [Env.consAnonList_nil] using hq)
                have hvw : (Value.var name w).AllValidLifetimes
                    (Γt.freshBelowOn γ (Γ.live \ Γ.hidden)) := hvq.read hr
                refine Value.FrozenIn.of_valid ?_ w (hvarsR q hq hr) hvw
                intro x hx hl
                change x ∈ Γ₀.frozen ∪ Γ₀.hidden at hx
                change x ∈ Γ₀.frozen ∪ Γ₀.hidden ∩ (Γ.frozen ∪ Γ'.hidden)
                rcases Finset.mem_union.mp hx with h | h
                · exact Finset.mem_union_left _ h
                · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, ?_⟩)
                  have h' := hfh (Finset.mem_union_right _ h)
                  change x ∈ Γ.frozen ∪ Γ.hidden at h'
                  rcases Finset.mem_union.mp h' with h' | h'
                  · exact Finset.mem_union_left _ h'
                  · rcases hliveT x hl with rfl | hl | hl
                    · exact absurd (hw.1 h') hγΓ
                    · exact absurd h' (Finset.mem_sdiff.mp hl).2
                    · exact Finset.mem_union_right _ hl
              have hhidt : Γt.hidden ⊆ Γt.live := by
                change Γ'.hidden ⊆ Γt.live
                rw [hΓtL.1]
                exact Finset.subset_union_right
              -- the instantiated output type is valid in the caller's BC view
              have hwfd := hD.funDecl hdecl
              have hmemOut' : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
                List.mem_append_right _ (List.mem_singleton_self _)
              have hOvalid : (BC.Value.substFunDecl f_d lγ τs_i f_d.output).AllValidLifetimes
                  (Γ.toBC.freshBelow γ) := by
                rw [← subst_eq_substFunDecl_of_signature hwfd hσlft hσty hmemOut']
                exact signature_subst_allValid hwfd hσlft hσty (hΓγBC ▸ hlγ)
                  (fun τ hτ => (hvalid_i τ hτ).allValid) (fun τ hτ => (hwargs τ hτ).closed)
                  hmemOut'
              obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin⟩ :=
                callPtr_return_on protectedSymbols hinj' hγt
                  (fun α hα => by rw [hΓtL.1]; exact Finset.mem_union_left _ hα) hft hhidt
                  rfl hirt hsubR hvalΩt
                  (fun q hq z hz hm => hdisjB z hz
                    (BC.Value.AllValidLifetimes.live_of_mem _ (hvalΩ' q hq) hm)) hvarsS
                  (by
                    /- every named binding of the caller's frame keeps erased validity at
                       `Γ ◁ Γ'` (`OutcomeCallerFrame`), so it has no hard head, except for the
                       binding receiving the output, which is covered by the output's BC
                       supertype, the visible output type (all its lifetimes live) -/
                    intro x u' hmem
                    have hcallerΩ : CallerTransport Ω (Ωl 1) := EvalOp.callerTransport heop
                    have hvalidCaller : ∀ {y : String} {u : Value},
                        (.named y, u) ∈ (Ωl 1).curFrame.bindings →
                          u.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ := by
                      intro y u hu
                      obtain ⟨u₀, hu₀, ht₀⟩ := hcallerΩ hu
                      apply ht₀ Γ
                      apply Value.AllValidLifetimes.eraseHidden_ecs
                      apply Value.AllValidLifetimes.eraseCyclicSets
                      exact hi.core.wellFormedAndLive.allLive _
                        (by simpa only [Env.consAnonList_nil] using
                          Env.mem_bindings_of_mem_curFrame hu₀)
                    -- after the call, the binding is valid where the call left the caller
                    have hvalidAfter : u'.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
                        (Γt.freshBelowOn γ (Γ.live \ Γ.hidden)) := by
                      apply Value.AllValidLifetimes.eraseHidden_ecs
                      apply Value.AllValidLifetimes.eraseCyclicSets
                      exact hirt.core.wellFormedAndLive.allLive _
                        (by simpa only [Env.consAnonList_nil] using
                          Env.mem_bindings_of_mem_curFrame hmem)
                    have hnoAfter : u'.NoHardPendingIn (Γt.freshBelowOn γ (Γ.live \ Γ.hidden)) :=
                      Value.NoHardPendingIn.of_eraseHidden (Value.NoHardPendingIn.of_eraseCyclicSets
                        (Value.AllValidLifetimes.noHardPendingIn hvalidAfter))
                    obtain ⟨u, hu, hcase⟩ := hcaller_c hmem
                    rcases hcase with ht | ⟨u_mid, P, w, ht, hPv, hwr⟩
                    · exact Or.inr (Or.inl (Value.NoHardPendingIn.of_both hmapT u' (Value.NoHardPendingIn.of_eraseHidden
                        (Value.NoHardPendingIn.of_eraseCyclicSets
                          (Value.AllValidLifetimes.noHardPendingIn (ht Γ (hvalidCaller hu)))))
                        hnoAfter))
                    · refine Or.inr (Or.inr (Value.HardCovered.of_write_noHard hmapT hwr ?_
                        (Value.NoHardPendingIn.of_eraseHidden
                          (Value.NoHardPendingIn.of_eraseCyclicSets
                            (Value.AllValidLifetimes.noHardPendingIn
                              (ht Γ (hvalidCaller hu))))) hnoAfter))
                      obtain ⟨hwS, hsubS⟩ := hsig f_d hdecl
                      obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
                      have hid : χ ∘ ν = id := funext hχ
                      have hτsγ : τs_i.map (BC.Value.substSymbols ν) = τs_i :=
                        (List.map_congr_left (fun τ hτ =>
                          BC.Value.substSymbols_eq_self_of_symbols τ (hτsym τ hτ))).trans
                          (List.map_id _)
                      have heq := hPv.2 f_d hdecl
                      rw [hτsγ, Value.toBCWithSymbols] at heq
                      have hsubχ := hsubS.substSymbols_of_compatRec hD
                        (fun hw hl => hw.compat_substSymbols hl χ) hwS.toL hwS.closed
                        hcwf.2.closed
                      have hvW : w.toBC.AllValidLifetimes (Γ.toBC.freshBelow γ) := by
                        rw [← heq] at hOvalid
                        exact (allValidLifetimes_substSymbols ν _ _).mp hOvalid
                      rw [← heq, BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id]
                        at hsubχ
                      have hlT := BC.Value.allLive_substSymbols χ _ hcwf.1
                      have hsubΓ : BC.Subtype D Δ.toBC Γ.toBC ∅ w.toBC (τ_out.substSymbols χ) := by
                        have h := BC.Subtype.mono
                          (BC.Ctx.Le.killSet_self (Γ.toBC.freshBelow γ) {γ}) hsubχ
                        rwa [BC.LftCtx.killSet_freshBelow hγB.1] at h
                      -- the output's BC view and the visible output type avoid `Γ'.hidden`
                      have hwW := hPv.1.choose_spec.1.weak hD
                      have hsubΓt : BC.Subtype D Δ.toBC Γt ∅ w.toBC (τ_out.substSymbols χ) :=
                        (subtypeBlock_leExcept_nl hD hleT hdisjB).2.1 hsubΓ hwW.toBC
                          hwW.toBC_closed
                          (fun z hz hm => hdisj z hz
                            (BC.Value.AllValidLifetimes.live_of_mem _ hvW hm))
                          (fun z hz hm => hdisjB z hz
                            (BC.Value.AllValidLifetimes.live_of_mem _ hlT.allValid hm))
                          BC.LftSet.lifetimes_empty
                      have hlTt := BC.Value.AllLiveLifetimes.mono hΓtLive hlT
                      exact .source hsubΓt
                        (BC.Value.AllLiveLifetimes.endable _ (hcwf.2.substSymbols χ) hlTt)
                        hlTt.allValid)
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops)
                  (.state .unit Γt Ω_fin) :=
                .callPtrBodyReturn (σ := σ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs hlenτP
                  hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  hconsP hfreshP hΓ₁ hentry hΩe hbody hle hplace hwiden
                  hwriteO hover hmove hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ''
                  (by rw [hΓr]; exact hpost) hΓtBC rfl
              have hmemOut : BC.Outcome.state .unit Γt.toBC (Ω_fin.toBCWithSymbols η) ∈ Out := by
                rw [hΓtBC, hOut, himgfin]
                exact Set.mem_singleton _
              refine ⟨.state .unit Γt Ω_fin, hrule, ⟨rfl, hifin, η, η.injective, hmemOut⟩,
                ⟨η, η.injective, fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
                ⟨?_, fun q hq P name w hr => Value.Frozen.mono (Γ := Γ₀s) subset_rfl
                  Finset.inter_subset_left (hvarsfin q hq hr)⟩⟩
              rw [← hframes₁]
              exact hframeR.trans hframefin
          | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | free hs
          | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs | loopContinue hs
          | loopExit hs | callPtrOutOfFuel hs | callPtrBodyReturn hs | callPtrBodyStop hs
          | switchSymbolic hs | assignAbort hs => cases hs
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
      cases he

end BorrowCheck.LLBCA.Call

end

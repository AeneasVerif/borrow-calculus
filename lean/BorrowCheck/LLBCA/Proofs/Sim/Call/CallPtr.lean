module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.TrivEq
public import BorrowCheck.BC.Proofs.HR.CallPtrInst
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand} {ν : SymbolicId → SymbolicId}
      {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (.callPtr p op αs ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op αs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Ω out

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : Env.SimInvariant D Δ Γ [.fnPtr f τs τ_fn τ_fn_0] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := h
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_, hacyc.tail_consAnonList⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f τs τ_fn τ_fn_0]) hclosed

/-- The BC image of an environment satisfying the invariant has valid lifetimes. -/
theorem Env.SimInvariant.image_allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolicId → SymbolicId) :
    BC.Env.ValidLifetimes Γ (Ω.toBCWithSymbolicIds ν) := by
  intro x τ hp
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hw := hi.core.wellFormedAndLive.bindingsWf (b, v) hmem
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (allValidLifetimes_substSymbolicIds ν Γ v.toBC).mpr
        (toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl)

/-- The operand evaluation of `Eval-CallPtr` carries over to `Γ.freshBelow γ`. -/
theorem callPtr_bc_op_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {Ω : Env} {op : BC.Operand}
    {Ω_r Ω_r' : BC.Env} {τ : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hstart : Ω_r = Ω.toBCWithSymbolicIds ν)
    (hop : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    BC.EvalOp D Δ.toBC (Γ.freshBelow γ) Ω_r op τ Ω_r' :=
  (BC.EvalOp.freshBelow hop (hstart ▸ Env.SimInvariant.image_allValid hi ν)).1

/-- Renaming symbolic ids does not change the lifetimes of a value, layout annotations
    included. -/
private theorem BC.Ty.fullLifetimes_substSymbolicIds (σ : SymbolicId → SymbolicId) (v : BC.Ty) :
    (v.substSymbolicIds σ).fullLifetimes = v.fullLifetimes := by
  have hlist : ∀ τs : List BC.Ty,
      (∀ τ ∈ τs, (τ.substSymbolicIds σ).fullLifetimes = τ.fullLifetimes) →
      (τs.map (BC.Ty.substSymbolicIds σ)).foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction v using BC.Ty.induct with
  | lit => simp only [BC.Ty.substSymbolicIds]
  | var => simp only [BC.Ty.substSymbolicIds]
  | tuple vs ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist vs ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ihp, ihc]
  | shrBorrow α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | mutLoan α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | shrLoan α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ihp, ihc, ihf]
  | box v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | adt T αs vs ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist vs ih]
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist vs ihv]
  | bot v _ => simp only [BC.Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist τs ihs, ih]
  | symbolic s l => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, iha, ihb]
  | variants T τs V _ ihV =>
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.fullLifetimes_variants,
        BC.Ty.fullLifetimes_variants, BC.Variants.unionMap_map_optMap]
      congr 1
      exact BC.Variants.unionMap_congr (fun υs hυs => hlist υs (ihV υs hυs))

private theorem BC.Ty.substSymbolicIds_eq_fnPtr {ν : SymbolicId → SymbolicId} {X : BC.Ty}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ : BC.Ty}
    (h : X.substSymbolicIds ν = .fnPtr n C τs τ) :
    ∃ n' C' τs' τ', X = .fnPtr n' C' τs' τ' := by
  cases X with
  | fnPtr n' C' τs' τ' => exact ⟨n', C', τs', τ', rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
  | box | adt | cons | bot | symbolic | ifThenElse | variants =>
      simp [BC.Ty.substSymbolicIds] at h

/-- The LLBCα values whose BC view is a function-pointer type: function pointers
    and hidden loans. -/
private theorem Value.toBC_eq_fnPtr :
    ∀ {v : Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty}
      {τ : BC.Ty}, v.toBC = .fnPtr n C τs τ →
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
  | .ifThenElse _ true .., _, _, _, _, h | .ifThenElse _ false .., _, _, _, _, h
  | .variants .., _, _, _, _, h => by
      simp [Value.toBC] at h

/-- A copy is never a loan. -/
private theorem Copy.not_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
  | adtVariants _ hv' => subst hv'; simp
  | shrLoan _ _ ih | variantsSkip _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih
  | ifThenElseSkip _ _ ih => exact ih
  | symbolicElim _ hv' => subst hv'; simp
  | ifThenElse _ ht => subst ht; simp
  | fnPtr _ hv' => subst hv'; simp

/-- The value of the function-pointer operand is a function pointer: copies
    produce no loan, and a moved value is not a hidden loan (a hidden ML or CRL
    has a dead concrete current lifetime, a hidden SL is not well formed at the
    root, RLs are not moveable, and a cyclic mutable loan lies inside its borrow,
    out of reach of a mutable place, `Place.mutable_no_cycle`). -/
theorem callPtr_operand_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ν : SymbolicId → SymbolicId} {Ω Ω₁ : Env} {op : BC.Operand} {v : Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ_out : BC.Ty}
    (heop : EvalOp D Δ Γ Ω op v Ω₁) (hclosed : Ω.ClosedCycles)
    (hwf : v.WellFormed D Δ Γ ∅) (hvalid : v.AllValidLifetimes Γ)
    (hto : v.toBCWithSymbolicIds ν = .fnPtr n C τs τ_out) :
    ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 ∧ τ_fn.substSymbolicIds ν = .fnPtr n C τs τ_out := by
  obtain ⟨n', C', τs', τ', hX⟩ := BC.Ty.substSymbolicIds_eq_fnPtr hto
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
          | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv
          | variants hv => cases hv
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
  obtain ⟨f, τs_v, τ_fn, τ_fn_0, rfl⟩ := hfn
  exact ⟨f, τs_v, τ_fn, τ_fn_0, rfl, by simpa [Value.toBCWithSymbolicIds, Value.toBC] using hto⟩

/-- The instantiation equations of `Eval-Call` for the live lifetimes `lγ` and
    the `replace_dead` instances `τs_i` of the type arguments `τs_v`, in the form of
    `Eval-CallPtr`. -/
theorem callPtr_inst_facts {f_d : BC.FunDecl} {σ : BC.RenSubst} {γ : Lifetime}
    {Γ₀ : BC.LftCtx} {lγ : List Lifetime} {τs_v τs_i : List BC.Ty}
    (hinst : τs_i = τs_v.map (BC.Ty.replaceDead Γ₀ γ))
    (hlive : ∀ α ∈ lγ, BC.LftLive Γ₀ α)
    (hlenα : lγ.length = f_d.lifetimes.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α))
    (hlenτ : τs_i.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs_i[j]? = some (σ.applyTy a)) :
    τs_v.length = f_d.typeVars.length ∧
    (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) ∧
    (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      σ.applyTy a = BC.Ty.replaceDead Γ₀ γ τ) ∧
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
theorem callPtr_bc_reduction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {ν : SymbolicId → SymbolicId} {Ω Ω₁ : Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_fnout τ_dest : BC.Ty} {π_dest : BC.Path} {Ω' : BC.Env}
    {n : Nat} {C : List BC.LftVarConstraint} {αs : List Lifetime}
    {τs τs' : List BC.Ty} {Ωs : Nat → BC.Env} {υs : Nat → BC.Ty}
    {f : String} {τs_v : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : Γ.fresh γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes (Γ.freshBelow γ))
    (hτfn : τ_fn.substSymbolicIds ν = .fnPtr n C τs τ_fnout)
    (hstart : Ωs 0 = Ω.toBCWithSymbolicIds ν)
    (hstart₁ : Ω₁.toBCWithSymbolicIds ν = Ωs 1)
    (hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr n C τs τ_fnout) (Ωs 1))
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs' : ∀ (k : Nat) (τ_k : BC.Ty), τs[k]? = some τ_k →
      τs'[k]? = some (BC.Ty.open (αs.map some) 0 τ_k))
    (hτout : τ_out = τ_fnout.open (αs.map some))
    (hclosed : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ'_k ∈ τs', BC.Ty.LiveLifetimes Γ τ'_k)
    (hliveout : BC.Ty.LiveLifetimes Γ τ_out)
    (hmτs : m = τs.length) (hmops : m = ops.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)))
    (hargs : ∀ k < m, ∀ (τ_k : BC.Ty), τs'[k]? = some τ_k →
      BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k)
    (hacc : BC.Env.PlaceProj Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.Env.Write (Ωs (m + 1)) π_dest τ_out Ω')
    (hγυ : ∀ k < m, γ ∉ (υs k).fullLifetimes) (hγτ' : ∀ τ ∈ τs', γ ∉ τ.fullLifetimes)
    (hγdest : γ ∉ τ_dest.fullLifetimes) :
    ∃ (lγ : List Lifetime) (τs_i : List BC.Ty) (Ω''_bc : BC.Env),
      τs_i = τs_v.map (BC.Ty.replaceDead (Γ.freshBelow γ) γ) ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelow γ) α) ∧
      BC.EvalStmt D Δ.toBC (Γ.freshBelow γ) (Ω₁.toBCWithSymbolicIds ν)
        (statementWithSymbolicIds ν (.call p f lγ τs_i ops))
        {.state .unit (Γ.freshBelow γ) Ω''_bc} ∧
      (∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.RenSubst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
        ∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelow γ) (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) ∧
      ((∀ q ∈ Ω''_bc.bindings, q.2.WellFormed D Δ.toBC) →
        BC.Env.Subtype D Δ.toBC (Γ.freshBelow γ) Ω''_bc Ω') ∧
      BC.Env.ValidLifetimes Γ Ω' ∧
      (∀ f_d, D.HasFunDecl f f_d →
        (BC.Ty.substFunDecl f_d lγ τs_i f_d.output).WellFormed D Δ.toBC ∧
        BC.Subtype D Δ.toBC (Γ.freshBelow γ) ∅
          (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out) ∧
      BC.CallWF D Δ.toBC Γ τ_out := by
  have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
  have hγΓ : γ ∉ Γ.live := hfresh.1
  obtain ⟨f_d, hdecl, hlenτ, n₀, C₀, τs_fn, τ₀', hτ0, -,
    hwτfn, hwτs, hsym, hvτs, hmove, -, hstar, hpin1, hwτ0, -⟩ := id hwfv
  -- the lifetimes bound by the signature, re-chosen fresh for every lifetime of the type
  -- arguments (layout annotations included)
  obtain ⟨n₁, C₁, τs₁, τ₁, heq₁, βs, κs, hβfrF, hκlen, hpin0, -⟩ :=
    FnPtrSig.rechoose hD hdecl hlenτ hwτs ∅ (hwfv.fnPtr_sig0 hdecl)
  rw [hτ0] at heq₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Ty.fnPtr.inj heq₁
  simp only [Bool.false_eq_true, ↓reduceIte] at hvτs hstar
  have hwf := hD.funDecl hdecl
  -- validity of the BC environments, in `Γ`
  have hvalid0 : BC.Env.ValidLifetimes Γ (Ωs 0) :=
    hstart ▸ Env.SimInvariant.image_allValid hi ν
  have hop₀ := BC.EvalOp.freshBelow (γ := γ) hop hvalid0
  have hopk : ∀ k < m, ∃ op_k, ops[k]? = some op_k := by
    intro k hk
    exact ⟨ops[k], List.getElem?_eq_getElem (by omega)⟩
  have hvalid : ∀ k ≤ m, BC.Env.ValidLifetimes Γ (Ωs (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact hop₀.2
    | succ k ih =>
        intro hk
        obtain ⟨op_k, hget⟩ := hopk k (by omega)
        exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) op_k hget) (ih (by omega))).2
  -- the pins, seen through the symbol map `ν` of BC's view; the signature is symbol free
  have hwsig := BC.FunDecl.sig_wellFormed hD hdecl βs κs hlenτ hwτs
  have hsigν : (f_d.sig βs κs τs_v).substSymbolicIds ν = f_d.sig βs κs τs_v :=
    BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _ (BC.FunDecl.sig_symbolicIds_empty hwf hsym)
  have hcompatν : ∀ {Δ' : BC.TyVarCtx} {τ : BC.Ty}, τ.WellFormedL D Δ' → τ.LCv [] →
      BC.Compat D τ (τ.substSymbolicIds ν) := fun hw hl => hw.compat_substSymbolicIds hl ν
  have hpin0ν := hpin0.substSymbolicIds_of_compatRec hD hcompatν hwsig.toL hwsig.closed
    hwτ0.closed
  rw [hsigν] at hpin0ν
  have hpin1ν := hpin1.substSymbolicIds_of_compatRec hD hcompatν hwτ0.toL hwτ0.closed
    hwτfn.closed
  rw [hτfn] at hpin1ν
  have hwV : (BC.Ty.fnPtr n C τs τ_fnout).WellFormed D Δ.toBC :=
    hτfn ▸ hwτfn.substSymbolicIds ν
  subst hτ0
  have hvV : (BC.Ty.fnPtr n C τs τ_fnout).ValidLifetimes Γ :=
    evalOp_value_allValid hop hvalid0
  have hCγ : γ ∉ BC.LftVarConstraint.lifetimes C := fun hm =>
    hγΓ (BC.Ty.lifetimes_allLive hvV γ (by
      simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hm)))
  obtain ⟨-, hwτs', hwτout'⟩ := hwV.fnPtr_at hD hαlen
  have hwτout : τ_out.WellFormed D Δ.toBC := hτout ▸ hwτout'
  have hτs'mem : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some)) :=
    fun k hk => hτs' k τs[k] (List.getElem?_eq_getElem hk)
  have hlivek' : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
    exact hlivek _ (List.mem_of_getElem? (hτs'mem k hk))
  -- the pin `sig ≤ τ_fn,0 ≤ τ_fn`
  have hpin : BC.SharedSubtype D Δ.toBC (Γ.freshBelow γ) (f_d.sig βs κs τs_v)
      (.fnPtr n C τs τ_fnout) := BC.SubtypeM.trans hpin0ν hpin1ν
  have hCv : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ (Γ.freshBelow γ).live := fun x hx =>
    BC.Ty.lifetimes_allLive hvalidv.2.2 x (by
      simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx))
  have hβfrF : BC.Fresh n₀ βs ((Γ.freshBelow γ).lifetimes ∪ BC.Tys.fullLifetimes τs_v) :=
    hβfrF.mono Finset.subset_union_left
  -- the collapse at `α⃗`
  obtain ⟨lγ, hlγlen, hlγlive, hinlen, hcons, hinputs, hwoutγ, houtput⟩ :=
    BC.FunDecl.callPtr_collapse hD hdecl hγΓ hβfrF hκlen hlenτ hwτs hpin hwV hαlen
      hαlive hclosed hsat hlivek' (hτout ▸ hliveout)
  rw [← hτout] at houtput
  set τs_i := τs_v.map (BC.Ty.replaceDead (Γ.freshBelow γ) γ) with hτs_i
  have hτs_iget : ∀ (j : Nat) (τ_j : BC.Ty), τs_i[j]? = some τ_j →
      ∃ τ₀, τs_v[j]? = some τ₀ ∧ BC.Ty.replaceDead (Γ.freshBelow γ) γ τ₀ = τ_j := by
    intro j τ_j h
    simpa only [hτs_i, List.getElem?_map, Option.map_eq_some_iff] using h
  have hsymi : ∀ τ ∈ τs_i, τ.symbolicIds = ∅ := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Ty.replaceDead, BC.Ty.symbolicIds_mapOptLifetimes]
    exact hsym τ₀ h₀
  -- the BC write of the instantiated output
  set τ_outγ := BC.Ty.substFunDecl f_d lγ τs_i f_d.output with hτ_outγ
  obtain ⟨Ω''_bc, hwriteγ⟩ := envWrite_exists τ_outγ hwrite
  have hcompatγ : BC.Compat D τ_outγ τ_dest :=
    .trans (BC.Subtype.toCompat hD houtput hwoutγ) hcompat
  refine ⟨lγ, τs_i, Ω''_bc, rfl, hlγlive, ?_, ?_, ?_, ?_, fun f_d' hdecl' => ?_,
    ⟨hliveout, hwτout⟩⟩
  · -- BC `Eval-Call` of the instantiated function in `Γ.freshBelow γ`
    have hstmt : statementWithSymbolicIds ν (.call p f lγ τs_i ops) = .call p f lγ τs_i ops := by
      simp only [statementWithSymbolicIds]
      congr 1
      · exact (List.map_congr_left (fun τ hτ =>
          BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hsymi τ hτ))).trans (List.map_id _)
      · exact (List.map_congr_left (fun o _ => operandWithSymbolicIds_eq_self ν o)).trans
          (List.map_id _)
    rw [hstmt]
    let ΩL : List BC.Env := List.ofFn fun k : Fin (m + 1) => Ωs (k.val + 1)
    let υL : List BC.Ty := List.ofFn fun k : Fin m => υs k.val
    have hΩL : ∀ k (hk : k < ΩL.length), ΩL[k] = Ωs (k + 1) := by
      intro k hk
      simp only [ΩL, List.getElem_ofFn]
    have hΩLm : ΩL[m]'(by simp [ΩL]) = Ωs (m + 1) := hΩL m _
    refine .call (f_d := f_d) (m := m) (τ_out := τ_outγ) (τ_dest := τ_dest)
      (π_dest := π_dest) (Ω' := Ω''_bc) (Ωs := ΩL) (υs := υL)
      rfl hdecl hlγlen (by simp only [hτs_i, List.length_map]; exact hlenτ) hmops
      (hmops.symm.trans (hmτs.trans hinlen.symm)) rfl
      (fun i hi => hlγlive _ (List.getElem_mem hi)) ?_ ?_
      (fun c hc => by
        rw [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft]
        exact hcons c hc) ?_ ?_ ?_
      (by simp [ΩL]) (by rw [hΩL 0 (by simp [ΩL])]; exact hstart₁.symm) (by simp [υL])
      (fun k hk => by
        rw [hΩL k (by simp [ΩL]; omega), hΩL (k + 1) (by simp [ΩL]; omega)]
        simp only [υL, List.getElem_ofFn]
        exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) ops[k]
          (List.getElem?_eq_getElem hk)) (hvalid k (by omega))).1)
      ?_ (BC.Ty.subst_funSubstParams f_d lγ τs_i f_d.output).symm
      (by rw [hΩLm]; exact BC.Env.PlaceProj.freshBelow (Or.inl rfl) hacc (hvalid m le_rfl))
      (BC.Forgettable.freshBelow_of_not_mem hγΓ hforget hγdest)
      hcompatγ (by rw [hΩLm]; exact hwriteγ) rfl
    · intro j hj
      have hτ := List.getElem_mem hj
      generalize τs_i[j] = τ at hτ ⊢
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      refine BC.Ty.ValidLifetimes.mapOpt_live (fun a ha => ?_) τ₀ (hvτs τ₀ h₀)
      by_cases hd : BC.LftDead (Γ.freshBelow γ) a
      · rw [BC.LftCtx.substDead_of_dead hd]
        exact Finset.mem_insert_self _ _
      · rw [BC.LftCtx.substDead_of_not_dead hd]
        rcases a with _ | x
        · exact absurd (.emptyDead rfl) hd
        · exact ha.resolve_left (by simp)
    · intro j hj
      have hτ := List.getElem_mem hj
      generalize τs_i[j] = τ at hτ ⊢
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact BC.Ty.wellFormed_mapOptLifetimes hD _ (hwτs τ₀ h₀)
    · intro j hj hmc
      obtain ⟨τ₀, h₀, he⟩ := hτs_iget j _ (List.getElem?_eq_getElem hj)
      rw [← he]
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : γ'' ∉ Γ.freshBelow γ := fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
      obtain ⟨βs', τ'_j, -, hτ'eq, -, hmv, -, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact isMoveable_replaceDead_transfer (hmv hmc)
    · intro j hj hcc
      obtain ⟨τ₀, h₀, he⟩ := hτs_iget j _ (List.getElem?_eq_getElem hj)
      rw [← he]
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : γ'' ∉ Γ.freshBelow γ := fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
      obtain ⟨βs', τ'_j, -, hτ'eq, -, -, hcp, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact copyable_replaceDead_transfer (hcp hcc)
    · intro j hj hfc
      obtain ⟨τ₀, h₀, he⟩ := hτs_iget j _ (List.getElem?_eq_getElem hj)
      rw [← he]
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ τ₀.fullLifetimes)
      simp only [Finset.mem_union, not_or] at hγ''
      have hfr'' : γ'' ∉ Γ.freshBelow γ := fun hl =>
        hγ''.1 (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
      obtain ⟨βs₀', τ'_j₀, hβ₀', hτ'eq₀, hw'₀, hmv₀, hcp₀, hforg₀⟩ := hstar γ'' hfr'' j τ₀ h₀
      -- re-choose the opened lifetimes fresh for every lifetime of the type argument
      obtain ⟨βs', τ'_j, hβ', hτ'eq, -, -, -, -, hforg⟩ := gammaClause_rechoose hD
        (Δ := Δ.toBC) (Γ := Γ.freshBelow γ) (γ := γ'')
        (X := (BC.Ty.fnPtr n₀ C₀ τs_fn τ₀').lifetimes ∪ τ'_j₀.lifetimes) τ₀.fullLifetimes
        (P := f_d.varIsForget j = true) (Pm := f_d.varIsMove j = true)
        (Pc := f_d.varIsCopy j = true)
        (fun x hx => Finset.mem_union_right _ hx)
        (fun x hx => Finset.mem_union_left _ (by
          simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)))
        (by rwa [← Finset.union_assoc]) hτ'eq₀ hw'₀ hmv₀ hcp₀ hforg₀
      subst hτ'eq
      obtain ⟨γ₂, hγ₂⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ (BC.Ty.fnPtr n₀ C₀ τs_fn τ₀').fullLifetimes ∪
          (BC.Ty.fnPtr n C τs τ_fnout).fullLifetimes ∪ αs.toFinset ∪ βs'.toFinset)
      have hγ₂' := hγ₂
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂'
      have hγ₂s : γ₂ ∉ (Γ.freshBelow γ).lifetimes ∪
          (BC.Ty.fnPtr n₀ C₀ (τs_fn.map (BC.Ty.substSymbolicIds ν))
            (τ₀'.substSymbolicIds ν)).fullLifetimes ∪
          (BC.Ty.fnPtr n C τs τ_fnout).fullLifetimes ∪ αs.toFinset := by
        rw [show BC.Ty.fnPtr n₀ C₀ (τs_fn.map (BC.Ty.substSymbolicIds ν))
            (τ₀'.substSymbolicIds ν) = (BC.Ty.fnPtr n₀ C₀ τs_fn τ₀').substSymbolicIds ν by
            simp only [BC.Ty.substSymbolicIds],
          BC.Ty.fullLifetimes_substSymbolicIds]
        exact fun hm => hγ₂ (Finset.mem_union_left _ hm)
      have hpin1ν' := hpin1ν
      simp only [BC.Ty.substSymbolicIds] at hpin1ν'
      obtain ⟨ζs, hζlen, hζlive, hsat₀⟩ := BC.SharedSubtype.callPtr_satisfies_source hγΓ hpin1ν'
        hwV hαlen hαlive hclosed hsat hCγ (γ₂ := γ₂) hγ₂s
      refine BC.Forgettable.callPtr_inst hζlen hγ₂'.1.1.1.1 hζlive hsat₀ hCv hγ''.1 hγ''.2
        (hβ'.mono ?_) hγ₂'.2 (hwτ0.fnPtr_at hD hβ'.1).1 (hforg hfc)
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inl (Or.inr (Or.inl ?_))
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl h)
      · rw [BC.Ty.replaceDead] at h
        rcases Finset.mem_insert.mp
          (BC.Ty.fullLifetimes_mapOpt_substDead_subset _ γ'' τ₀ h) with h | h
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_singleton.mpr h)))
        · exact Or.inr h
    · intro k hk'
      have hk : k < m := by omega
      have hk₁ : k < τs.length := by omega
      have hτk := hτs'mem k hk₁
      have hsubk₀ := BC.Subtype.freshBelow_of_not_mem hγΓ (hargs k hk _ hτk) (hγυ k hk)
        (hγτ' _ (List.mem_of_getElem? hτk))
      rw [BC.Ty.subst_funSubstParams]
      simp only [υL, List.getElem_ofFn]
      exact BC.SubtypeM.trans hsubk₀ (hinputs k hk₁ _ _ (List.getElem?_eq_getElem (by omega)))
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
  · exact BC.Env.Write.allValid hwrite (hvalid m le_rfl) hliveout.allValid
  · obtain rfl := hdecl.unique hdecl'
    exact ⟨hwoutγ, houtput⟩

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBC).substSymbolicIds
        (BC.Ty.ClosedIn.toLCv (hv.weak hw.declsWf).toBC_closed) σ

private theorem image_bindings_wellFormedF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.WellFormed D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBCWF).substSymbolicIds σ

private theorem image_bindings_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.LCv [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := BC.Ty.ClosedIn.toLCv (A := []) ((hw.bindingsWf _ hmem).weak hw.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds σ

private theorem image_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.ClosedIn [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (hv.weak hw.declsWf).toBC_closed.substSymbolicIds σ

private theorem envSubtype_substSymbolicIds' {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    BC.Env.Subtype D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.substSymbolicIds at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbolicIds_of_compatRec hD
        (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw p (List.mem_cons_self ..))
        (hc p (List.mem_cons_self ..))
        ((hp.2.closed_iff hD).mp (hc p (List.mem_cons_self ..)))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc p (List.mem_cons_of_mem _ hp)))

/-- Every BC environment has an ending image. -/
private theorem bcEnv_exists_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) (Ω : BC.Env)
    (hl : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          obtain ⟨τ', hτ'⟩ := BC.Ty.existsEndLifetimes hD Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- A closed type whose lifetimes are valid has no lifetime ending in `Γ`:
    `no_lifetime_for` has the rules of the former inductive `valid`, whose
    lifetime metavariables are optional free lifetimes. -/
private theorem allValid_noLifetimeFor :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, τ.ValidLifetimes Γ → τ.ClosedIn [] →
      τ.NoLifetimeFor Γ := by
  have hlft : ∀ {Γ : BC.LftCtx} {α : Option BC.LftVar}, BC.LftVar.ClosedIn [] α →
      BC.LftValidV Γ α → ∃ a : Option Lifetime,
        α = (a >>= fun x => pure (BC.LftVar.free x)) ∧ BC.LftValid Γ a := by
    intro Γ α hc hv
    obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hc
    refine ⟨a, rfl, BC.LftValidV_ofOpt.mp ?_⟩
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using hv
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx},
      τ.ValidLifetimes Γ → τ.ClosedIn [] → τ.NoLifetimeFor Γ) ?lit ?var ?mutBorrow
    ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr
    ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ hv hc
    simp only [BC.Ty.ClosedIn] at hc
    exact .variants rfl fun n υs hn k hk =>
      ihV υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk)
        (BC.Ty.ValidLifetimes_variants.mp hv υs (BC.Variants.lookup_mem hn) _
          (List.getElem_mem hk))
        (BC.Variants.LC_iff.mp hc.2 υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))
  case lit => intro _ _ _ _; exact .lit rfl
  case var => intro _ _ _ _; exact .var rfl
  case bot => intro _ _ _ _ _; exact .bot rfl
  case symbolic => intro _ _ _ _ _; exact .symbolic rfl
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hv hc
    obtain ⟨hα, hp, hcv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .mutBorrow rfl ha (ihp hp hc.2.1) (ihc hcv hc.2.2)
  case mutLoan =>
    intro α τ ih Γ hv hc
    obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_mutLoan.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .mutLoan rfl ha (ih hτ hc.2)
  case shrBorrow =>
    intro α τ ih Γ hv hc
    obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_shrBorrow.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .shrBorrow rfl ha (ih hτ hc.2)
  case shrLoan =>
    intro α τ ih Γ hv hc
    obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_shrLoan.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .shrLoan rfl ha (ih hτ hc.2)
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ hv hc
    obtain ⟨hα, hβ, hp, hf⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    obtain ⟨b, rfl, hb⟩ := hlft hc.2.2.1 hβ
    exact .resBorrow rfl ha hb (ihp hp hc.2.1) (ihf hf hc.2.2.2)
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ hv hc
    obtain ⟨hα, hβ, hp, hcv, hf⟩ := BC.Ty.ValidLifetimes_resLoan.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    obtain ⟨b, rfl, hb⟩ := hlft hc.2.2.2.1 hβ
    exact .resLoan rfl ha hb (ihp hp hc.2.1) (ihc hcv hc.2.2.1) (ihf hf hc.2.2.2.2)
  case box =>
    intro τ ih Γ hv hc
    exact .box rfl (ih (BC.Ty.ValidLifetimes_box.mp hv) hc)
  case tuple =>
    intro τs ih Γ hv hc
    exact .tuple rfl fun i hi => ih _ (List.getElem_mem hi)
      (BC.Ty.ValidLifetimes_tuple.mp hv _ (List.getElem_mem hi))
      (BC.Tys.LC_iff.mp hc _ (List.getElem_mem hi))
  case adt =>
    intro T αs τs ih Γ hv hc
    obtain ⟨hαs, hτs⟩ := BC.Ty.ValidLifetimes_adt.mp hv
    obtain ⟨αs', rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hc.1
    refine .adt rfl (fun i hi => ?_) (fun j hj => ih _ (List.getElem_mem hj)
      (hτs _ (List.getElem_mem hj)) (BC.Tys.LC_iff.mp hc.2 _ (List.getElem_mem hj)))
    exact BC.LftValidV_ofOpt.mp (hαs _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩))
  case cons =>
    intro T n τs υs _ ihυ Γ hv hc
    exact .cons rfl fun k hk => ihυ _ (List.getElem_mem hk)
      (BC.Ty.ValidLifetimes_cons.mp hv _ (List.getElem_mem hk))
      (BC.Tys.LC_iff.mp hc.2 _ (List.getElem_mem hk))
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hv hc
    obtain ⟨h₀, h₁⟩ := BC.Ty.ValidLifetimes_ifThenElse.mp hv
    exact .ifThenElse rfl (ih₀ h₀ hc.1) (ih₁ h₁ hc.2)
  case fnPtr =>
    intro n C τs τ _ _ hopen Γ hv hc
    obtain ⟨hCv, hτsv, hτv⟩ := BC.Ty.ValidLifetimes_fnPtr.mp hv
    obtain ⟨hCc, hτsc, hτc⟩ := hc
    obtain ⟨βs, hβ⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) n
    have hlen : βs.length = n := hβ.1
    have hmono : ∀ α, BC.LftValidV Γ α → BC.LftValidV (Γ.addLives βs) α := by
      intro α h
      rcases α with _ | (a | b)
      · exact BC.LftValidV_none
      · exact BC.LftValidV_free.mpr
          (BC.LftLive.addLives_iff.mpr (Or.inl (BC.LftValidV_free.mp h)))
      · exact BC.LftValidV_bound
    have hβlive : ∀ β ∈ βs.map some, BC.LftValidV (Γ.addLives βs) (BC.LftVar.ofOpt β) := by
      intro β hβm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβm
      exact BC.LftValidV_free.mpr (BC.LftLive.addLives_iff.mpr (Or.inr hb))
    have hopenV : ∀ x : BC.Ty, x.ValidLifetimes Γ →
        (x.open (βs.map some)).ValidLifetimes (Γ.addLives βs) :=
      fun x hx => BC.Ty.allLifetimes_openLft hmono hβlive x hx 0
    have hopenC : ∀ x : Option BC.LftVar, BC.LftVar.ClosedIn [n] x → BC.LftValidV Γ x →
        ∃ a : Option Lifetime, x.bind (BC.LftVar.open (βs.map some) 0) =
          (a >>= fun y => pure (BC.LftVar.free y)) ∧ BC.LftValid (Γ.addLives βs) a := by
      intro x hx hxv
      have hcl : BC.LftVar.ClosedIn [] (x.bind (BC.LftVar.open (βs.map some) 0)) :=
        BC.LftVar.LC_openLft (A := []) (by simpa using hlen) hx
      have hv' : BC.LftValidV (Γ.addLives βs) (x.bind (BC.LftVar.open (βs.map some) 0)) := by
        rcases BC.LftVar.bind_openLft_cases 0 (βs.map some) x with he | ⟨β, hβm, he⟩
        · rw [he]
          exact hmono x hxv
        · rw [he]
          exact hβlive β hβm
      exact hlft hcl hv'
    refine .fnPtr (βs := βs) rfl hβ ?_ (fun k hk => ?_) ?_
    · intro c hc'
      simp only [BC.LftVarConstraint.open, List.mem_map] at hc'
      obtain ⟨c₀, hc₀, rfl⟩ := hc'
      obtain ⟨a, ha, hav⟩ := hopenC _ (hCc c₀ hc₀).1 (hCv c₀ hc₀).1
      obtain ⟨b, hb, hbv⟩ := hopenC _ (hCc c₀ hc₀).2 (hCv c₀ hc₀).2
      exact ⟨a, b, by rw [ha, hb], hav, hbv⟩
    · have hmem := List.getElem_mem hk
      exact (hopen 0 (βs.map some)).1 τs[k] hmem (hopenV _ (hτsv _ hmem))
        ((BC.Ty.closedIn_iff_openBody hlen τs[k]).mp (BC.Tys.LC_iff.mp hτsc _ hmem))
    · exact (hopen 0 (βs.map some)).2 (hopenV τ hτv)
        ((BC.Ty.closedIn_iff_openBody hlen τ).mp hτc)

/-- Ending the lifetimes of `Ξ` transports an environment widening whose target
    mentions none of them. -/
private theorem envSubtype_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ₀ Ξ : BC.LftCtx} (hD : D.WellFormed) (hctx : BC.EndCtx Γ₀ Ξ Ξ)
    {Ω Ω' Ω_e : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hl : ∀ p ∈ Ω.bindings, p.2.ClosedIn [])
    (hsub : BC.Env.Subtype D Δ Γ₀ Ω Ω')
    (hend : BC.Env.EndLifetimes D Ξ Ω Ω_e)
    (hnone : ∀ p ∈ Ω'.bindings, p.2.NoLifetimeFor Ξ) :
    BC.Env.Subtype D Δ Ξ Ω_e Ω' := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.EndLifetimes at *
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
          obtain ⟨q', hq⟩ := BC.Ty.existsEndLifetimes hD Ξ q.2 hwqF
          have h := BC.Subtype.endLifetimesCtx_imageRec hD hctx hp.2
            (hw p (List.mem_cons_self ..)).toL hr.2 hq
            (hl p (List.mem_cons_self ..)) hcq
          rw [Finset.image_empty] at h
          have hback := BC.Ty.EndLifetimes.subtype_of_noLifetime hD hq
            (hnone q (List.mem_cons_self ..)) hwqF Ξ
          exact .cons ⟨hr.1.symm.trans hp.1, BC.SubtypeM.trans h hback⟩
            (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
              (fun p hp => hl p (List.mem_cons_of_mem _ hp))
              (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) _ hrs)

/-- **The reorganization after `Eval-CallPtr`**: end `γ`, then widen the
    written output to the visible output type at `Γ`. The widening is given on
    the BC image, at `Γ.freshBelow γ`, under an injective symbol map `ν'`; the
    final image is taken under a permutation agreeing with `ν'` on the symbolic ids
    of `S`. Ending `γ` before widening means that the endability premise
    concerns the environment produced by the call itself. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {γ : Lifetime}
    {Ω'' : Env} {ν' : SymbolicId → SymbolicId} {Ω' : BC.Env} (S : Finset SymbolicId)
    (hinj' : Function.Injective ν')
    (hfresh : Γ.fresh γ) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hi : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω'')
    (hwiden : BC.Env.Subtype D Δ.toBC (Γ.freshBelow γ) (Ω''.toBCWithSymbolicIds ν') Ω')
    (hvalid : BC.Env.ValidLifetimes Γ Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ Γ Ω'') :
    ∃ Ω_fin, Reorg D Δ (Γ.freshBelow γ) Ω'' Γ Ω_fin ∧ Env.SimInvariant D Δ Γ [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolicId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbolicIds η = Ω') ∧
      FrameTransport Ω''.outFrames Ω_fin.outFrames ∧
      ∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbolicIds ∪ S)
  have hinput : Ω''.toBCWithSymbolicIds η = Ω''.toBCWithSymbolicIds ν' :=
    Ω''.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hwiden₀ := envSubtype_substSymbolicIds' η.symm hD
    (image_bindings_wellFormed hi.core.wellFormedAndLive η)
    (image_bindings_closed hi.core.wellFormedAndLive η) hwiden
  rw [toBCWithSymbolicIds_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.ValidLifetimes Γ (Ω'.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ q.2).mpr (hvalid q.1 q.2 hq)
  have hk := BC.LftCtx.killSet_freshBelow hfresh.1
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) hD ((Γ.freshBelow γ).kill {γ}) Ω''.toBC
      (by simpa only [Env.toBCWithSymbolicIds_id, Env.consAnonList_nil] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id)
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) (Γ := Γ.freshBelow γ) hf hi
      (BC.LftCtx.noOutliveFrozen_freshBelow hfresh.1) (by rw [hk]; exact hL1) hend hv
  have hctx : (Γ.freshBelow γ).endLifetimes {γ} = Γ := hk
  rw [hctx] at hre hie
  have hsubΓ : BC.Env.Subtype D Δ.toBC Γ Ω_e.toBC (Ω'.substSymbolicIds η.symm) := by
    rw [htoe, ← hk]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet _ _) ?_ ?_
      hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbolicIds_id] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id
    · simpa only [Env.toBCWithSymbolicIds_id] using
        image_bindings_closed hi.core.wellFormedAndLive id
    · intro q hq
      rw [hk]
      have hrel := BC.Env.Subtype.iff_forall₂.mp hwiden₀
      have hcl₀ : ∀ q ∈ (Env.consAnonList [] Ω'').toBC.bindings, q.2.ClosedIn [] := by
        simpa only [Env.consAnonList_nil, Env.toBCWithSymbolicIds_id] using
          image_bindings_closed hi.core.wellFormedAndLive id
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hrel
      obtain ⟨k, hkq, rfl⟩ := List.getElem_of_mem hq
      have hkl : k < (Env.consAnonList [] Ω'').toBC.bindings.length := by omega
      exact allValid_noLifetimeFor _ (hvalidΓ _ _ (List.getElem_mem hkq))
        (((hget k hkl hkq).2.closed_iff hD).mp (hcl₀ _ (List.getElem_mem hkl)))
  obtain ⟨bs, -, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ hD
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ Ω_e Γ (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive)
  refine ⟨Ω_e.withCurFrame bs, hre.trans hrw, hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    envSubtype_preserves_var_frozen hs hve⟩
  · simp only [Env.toBCWithSymbolicIds, hb, env_substSymbolicIds_perm_symm]
  · rw [hout]
    exact hfe


/-- One step of `Value.HardCovered.of_write_noHard`. -/
private theorem Value.HardCovered.noHard_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {n n' c c' : Value} {e : PathElem}
    (hn : n.NoHardPendingIn Γ) (hhead : n.HardHeadLive Γ → n'.HardHeadLive Γ)
    (hchild : n.childAt e = some c) (hchild' : n'.childAt e = some c')
    (hother : ∀ e' c'', n'.childAt e' = some c'' → e' ≠ e → n.childAt e' = some c'')
    (hc : c.NoHardPendingIn Γ → c'.HardCovered D Δ Γ) : n'.HardCovered D Δ Γ := by
  refine .node (hhead hn.hardHeadLive) fun e' c'' h => ?_
  by_cases he : e' = e
  · subst he
    rw [hchild'] at h
    cases h
    exact hc (hn.childAt hchild)
  · exact (hn.childAt (hother e' c'' h he)).hardCovered

/-- Writing a value covered by endable sources into a value without hard head gives a
    value covered by endable sources. -/
private theorem Value.HardCovered.of_write_noHard {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} :
    ∀ {u w u' : Value} {P : PathElems}, Write u P w u' → w.HardCovered D Δ Γ →
      u.NoHardPendingIn Γ → u'.HardCovered D Δ Γ := by
  intro u w u' P hwrite
  induction hwrite with
  | base hP hout =>
      intro hw' _
      subst hP hout
      exact hw'
  | var hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | var => exact absurd rfl he
          | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | derefBox hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | derefMutBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | cyclicMutBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | cycle => exact absurd rfl he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | virtualMutLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | fakeMutLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | bot hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | deadMutBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | deadShrBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | shrLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | activatedResBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | resLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | activatedResLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | cyclicResLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | ifThenElse hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | ifThenElse => exact absurd rfl he
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hn id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hn id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | @fieldVariants _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hn id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)

/-- **BC→LLBCα simulation of `Eval-CallPtr`**, reduced to the simulation of
    `Eval-Call`: the pointer operand is evaluated in `Γ`, a fresh `γ` is put below the
    live lifetimes (`Γ.freshBelow γ`), the call of `f` instantiated with the
    `replace_dead` instances of the stored type arguments is simulated there, and `γ` is
    ended after the call (`callPtr_return`). -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hcall : CallFrozenInductionStep D Δ Γ₀) :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p op αs ops ν protectedSymbols Out hinj hty hf hc hi hv hbc
  cases hbc with
  | callPtr he hΩs0 hop0 hαlen hαlive0 hτs'0 hτout hC hsat hlivek0 hliveout hmops hmτs0
      hlenτs' hυs0 hops0 hargs0 hacc0 hforget hcompat hwrite0 hOut =>
      injection he with hp hop' hα' hops'
      subst hp
      subst hop'
      subst hα'
      subst hops'
      rename_i m τ_fnout τ_out τ_dest π_dest Ω' nfn C C_o τs τs' ΩsL υsL
      obtain ⟨hclosed, hCo'⟩ := BC.LftVarConstraint.openFree_of_openBody_eq hC
      subst hCo'
      let Ωs : Nat → BC.Env := fun k =>
        if k = 0 then Ω.toBCWithSymbolicIds ν else (ΩsL[k - 1]?).getD ⟨[]⟩
      let υs : Nat → BC.Ty := fun k => (υsL[k]?).getD (.var "")
      have hΩs : ∀ k (hk : k < ΩsL.length), Ωs (k + 1) = ΩsL[k] := by
        intro k hk
        simp [Ωs, List.getElem?_eq_getElem hk]
      have hυs : ∀ k (hk : k < υsL.length), υs k = υsL[k] := by
        intro k hk
        simp [υs, List.getElem?_eq_getElem hk]
      have hstart : Ωs 0 = Ω.toBCWithSymbolicIds ν := by simp [Ωs]
      have hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr nfn C τs τ_fnout) (Ωs 1) := by
        rw [hstart, hΩs 0 (by omega)]
        exact hop0
      have hαlive : ∀ α ∈ αs, BC.LftLive Γ α := by
        intro α hα
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
        exact hαlive0 i hi
      have hτs' : ∀ (k : Nat) (τ_k : BC.Ty), τs[k]? = some τ_k →
          τs'[k]? = some (τ_k.open (αs.map some)) := by
        intro k τ_k hk
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact hτs'0 k hk'
      have hlivek : ∀ τ'_k ∈ τs', BC.Ty.LiveLifetimes Γ τ'_k := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact hlivek0 k hk
      have hmτs : m = τs.length := hmops.trans hmτs0
      have hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
          BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)) := by
        intro k hk op_k hget
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
        rw [hΩs k (by omega), hΩs (k + 1) (by omega), hυs k (by omega)]
        exact hops0 k hk'
      have hargs : ∀ k < m, ∀ (τ_k : BC.Ty), τs'[k]? = some τ_k →
          BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k := by
        intro k hk τ_k hget
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
        rw [hυs k (by omega)]
        exact hargs0 k (by omega)
      have hacc : BC.Env.PlaceProj Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest := by
        rw [hΩs m (by omega)]
        exact hacc0
      have hwrite : BC.Env.Write (Ωs (m + 1)) π_dest τ_out Ω' := by
        rw [hΩs m (by omega)]
        exact hwrite0
      clear_value Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
      | succ n' =>
          obtain ⟨γ, hγ⟩ := BC.Lifetime.exists_fresh (Γ.live ∪
            (Finset.range m).biUnion (fun k => (υs k).fullLifetimes) ∪
            BC.Tys.fullLifetimes τs' ∪ τ_dest.fullLifetimes)
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or,
            not_exists, not_and] at hγ
          obtain ⟨⟨⟨hγΓ, hγυ⟩, hγτ'⟩, hγdest⟩ := hγ
          have hfresh : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr hγΓ
          obtain ⟨hpre, hiγ⟩ := reorganization_freshBelow_sim hfresh hi
          have hopγ := callPtr_bc_op_transfer (γ := γ) hi hstart hop
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelow γ) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Ty.fnPtr nfn C τs τ_fnout)
              hinj hf (fun c hc' => .assum (Finset.mem_union_left _ (hc hc'))) hty hstart
              (by
                intro k hk op' hget
                have hk0 : k = 0 := by simpa using hk
                subst hk0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                simpa only [operandWithSymbolicIds_eq_self] using hopγ)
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
          obtain ⟨lγ, τs_i, Ω''_bc, hinst, hlγ, hbcCall, hcons, hwidenFn, hvalΩ', hsig, hcwf⟩ :=
            callPtr_bc_reduction hi hfresh hwfv hvalidv hτfn hstart himg₁ hop hαlen hαlive
              hτs' hτout hclosed hsat hlivek hliveout hmτs hmops hops
              hargs hacc hforget hcompat hwrite hγυ
              (fun τ hτ hm => hγτ' (BC.Tys.mem_foldl_fullLifetimes hτ hm)) hγdest
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsymv, -⟩ := hwfv
          have hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅ := by
            intro τ hτ
            rw [hinst] at hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Ty.replaceDead, BC.Ty.symbolicIds_mapOptLifetimes]
            exact hsymv τ₀ h₀
          obtain ⟨out, he_c, ho_c, hn_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ := Γ.freshBelow γ) (protectedSymbols := protectedSymbols) hinj
              hτsym hty hf (fun c hc' => Finset.mem_union_left _ (hc hc')) hi₁ hv₁ hbcCall
          have hγlive : BC.LftLive (Γ.freshBelow γ) γ := Finset.mem_insert_self _ _
          cases he_c with
          | callOutOfFuel hs hn ho => exact absurd hn (by omega)
          | callBodyStop hs hn hdecl hlenα hlenτ hwargs hm hminputs hσ hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hstop =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ₀ Γ₁ mC Ω_c Ω_e ρ θ ΩsC υsC
              subst hσ
              set σ : BC.RenSubst := ⟨ρ, θ⟩ with hσdef
              obtain rfl : n' = n'' := Nat.succ.inj hn
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts (σ := σ) hinst hlγ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Ty.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0)
                  (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ.applyLft f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out :=
                .callPtrBodyStop (σ := (σ : BC.Subst)) (Ωs := ΩsP) (υs := υsC) (m := mC)
                  (Ω_c := Ω_c) (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs
                  hlenτP rfl hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hstop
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
          | callBodyReturn hs hn hdecl hlenα hlenτ hwargs hm hminputs hσ hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hle hplace hwiden hwriteO hover hmove
              hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ'' ho =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ₀ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out v_dest π_destR Ω'₅ Ωr mC Ω_c
                Ω_e ρ θ ΩsC υsC
              subst hσ
              set σ : BC.RenSubst := ⟨ρ, θ⟩ with hσdef
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts (σ := σ) hinst hlγ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Ty.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0)
                  (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ.applyLft f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              obtain ⟨hir, -⟩ := ho_c
              obtain ⟨ν', hinj', hagree', hmem'⟩ := hn_c
              have himgr : Ωr.toBCWithSymbolicIds ν' = Ω''_bc := by
                simpa using hmem'
              have hsubX : BC.Env.Subtype D Δ.toBC (Γ.freshBelow γ) (Ωr.toBCWithSymbolicIds ν') Ω' := by
                rw [himgr]
                exact hwidenFn (himgr ▸ image_bindings_wellFormedF hir.core.wellFormedAndLive ν')
              obtain ⟨hframeR, hvarsR⟩ := hframe_c
              obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin⟩ :=
                callPtr_return protectedSymbols hinj' hfresh hf hir hsubX hvalΩ' hvarsR
                  (by
                    /- every named binding of the caller's frame keeps erased validity at
                       `Γ` (`OutcomeCallerFrame`), so it has no hard head, except for the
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
                    obtain ⟨u, hu, hcase⟩ := hcaller_c hmem
                    rcases hcase with ht | ⟨u_mid, P, w, ht, hPv, hwr⟩
                    · exact Or.inr (Or.inl (Value.NoHardPendingIn.of_eraseHidden
                        (Value.NoHardPendingIn.of_eraseCyclicSets
                          (Value.AllValidLifetimes.noHardPendingIn (ht Γ (hvalidCaller hu))))))
                    · refine Or.inr (Or.inr (Value.HardCovered.of_write_noHard hwr ?_
                        (Value.NoHardPendingIn.of_eraseHidden
                          (Value.NoHardPendingIn.of_eraseCyclicSets
                            (Value.AllValidLifetimes.noHardPendingIn
                              (ht Γ (hvalidCaller hu)))))))
                      have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
                      obtain ⟨hwS, hsubS⟩ := hsig f_d hdecl
                      obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
                      have hid : χ ∘ ν = id := funext hχ
                      have hτsγ : τs_i.map (BC.Ty.substSymbolicIds ν) = τs_i :=
                        (List.map_congr_left (fun τ hτ =>
                          BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hτsym τ hτ))).trans
                          (List.map_id _)
                      have heq := hPv.2.2 f_d hdecl
                      rw [hτsγ, Value.toBCWithSymbolicIds] at heq
                      have hsubχ := hsubS.substSymbolicIds_of_compatRec hD
                        (fun hw hl => hw.compat_substSymbolicIds hl χ) hwS.toL hwS.closed
                        hcwf.2.closed
                      rw [← heq, BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id]
                        at hsubχ
                      have hlT := BC.Ty.allLive_substSymbolicIds χ _ hcwf.1
                      have hsubΓ : BC.Subtype D Δ.toBC Γ ∅ w.toBC (τ_out.substSymbolicIds χ) := by
                        have h := BC.Subtype.mono
                          (BC.Ctx.Le.killSet_self (Γ.freshBelow γ) {γ}) hsubχ
                        rwa [BC.LftCtx.killSet_freshBelow hfresh.1] at h
                      exact .source hsubΓ
                        (BC.Ty.LiveLifetimes.endable _ (hcwf.2.substSymbolicIds χ) hlT)
                        hlT.allValid)
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops)
                  (.state .unit Γ Ω_fin) :=
                .callPtrBodyReturn (σ := (σ : BC.Subst)) (Ωs := ΩsP) (υs := υsC) (m := mC)
                  (Ω_c := Ω_c) (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs
                  hlenτP rfl hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hle hplace hwiden
                  hwriteO hover hmove hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ''
                  hpost rfl
              have hmemOut : BC.Outcome.state .unit Γ (Ω_fin.toBCWithSymbolicIds η) ∈ Out := by
                rw [hOut, himgfin]
                exact Set.mem_singleton _
              refine ⟨.state .unit Γ Ω_fin, hrule, ⟨hifin, η, η.injective, hmemOut⟩,
                ⟨η, η.injective, fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
                ⟨?_, hvarsfin⟩⟩
              rw [← hframes₁]
              exact hframeR.trans hframefin
          | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | free hs
          | switchBranch hs | switchFallback hs | «match» hs | matchVariants hs | loopOutOfFuel hs
          | loopContinue hs
          | loopExit hs | callPtrOutOfFuel hs | callPtrBodyReturn hs | callPtrBodyStop hs
          | switchSymbolic hs | assignAbort hs => cases hs
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
  | call he =>
      cases he

end BorrowCheck.LLBCA.Call

end

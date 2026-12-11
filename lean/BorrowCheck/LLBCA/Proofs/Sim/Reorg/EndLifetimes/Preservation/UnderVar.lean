module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Cleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem frozen_opt_live {Γ : BC.LftCtx} {α : Option Lifetime}
    (hf : BC.LftFrozenOpt Γ α) : BC.LftValid Γ α := by
  cases α with
  | none => exact hf.elim
  | some α => exact BC.LftValid_some.mpr (Γ.frozenLive hf)

private theorem deadShrBorrow_frozen_lft {Γ : BC.LftCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value}
    (hf : (Value.deadShrBorrow α τ₀ τ v?).Frozen Γ) : BC.LftFrozenOpt Γ α := by
  cases v? with
  | none => exact hf.1
  | some _ => exact hf.1

private theorem deadMutBorrow_frozen_lft {Γ : BC.LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).Frozen Γ) : BC.LftFrozenOpt Γ α := by
  cases v? with
  | none => exact hf.1
  | some _ => exact hf.1

private theorem deadMutBorrow_varPayloads {α α' : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value} :
    Call.varPayloads (.deadMutBorrow α' τ_p_0 τ_p τ_c_0 τ_c v?) =
      Call.varPayloads (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?) := by
  cases v? with
  | none => simp only [Call.varPayloads]
  | some _ => simp only [Call.varPayloads]

private theorem deadShrBorrow_varPayloads {α α' : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value} :
    Call.varPayloads (.deadShrBorrow α' τ₀ τ v?) = Call.varPayloads (.deadShrBorrow α τ₀ τ v?) := by
  cases v? with
  | none => simp only [Call.varPayloads]
  | some _ => simp only [Call.varPayloads]

/-- Every simple end step either leaves the variable payloads of each binding unchanged,
    or ends the lifetime of a shared loan (which may be hidden below a variable wrapper). -/
theorem DirectSimpleEnd.lookup_varPayloads_or_shrLoan
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω')
    (hvf : Env.VarPayloadsFrozen Γ Ω) :
    (∀ i, Option.Rel (fun v w => Call.varPayloads v = Call.varPayloads w)
      (Ω.lookup i) (Ω'.lookup i)) ∨
    ∃ π vis ℓ, ∃ α : Option Lifetime, ∃ w, ¬ BC.LftValid Γ ↑α ∧
      EnvRead Ω π (.shrLoan vis ℓ α w) ∧ EnvWrite Ω π (.shrLoan vis ℓ none w) Ω' := by
  have step : ∀ {π old new}, EnvRead Ω π old → EnvWrite Ω π new Ω' →
      (¬ old.Frozen Γ) → Call.varPayloads new = Call.varPayloads old →
      (∀ i, Option.Rel (fun v w => Call.varPayloads v = Call.varPayloads w)
        (Ω.lookup i) (Ω'.lookup i)) ∨
      ∃ π vis ℓ, ∃ α : Option Lifetime, ∃ w, ¬ BC.LftValid Γ ↑α ∧
        EnvRead Ω π (.shrLoan vis ℓ α w) ∧ EnvWrite Ω π (.shrLoan vis ℓ none w) Ω' := by
    intro π old new hr hw hn he
    exact Or.inl (Call.env_varPayloads_eq_of_write hr hw
      (hvf.envRead_no_var hr hn) he)
  cases h with
  | resLoanKeep hr hn hl hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.2.1)) (by simp only [Call.varPayloads])
  | resBorrowKeep hr hn hl hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.2.2.2.1)) (by simp only [Call.varPayloads])
  | cyclicResBorrowKeep hr hn hl hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.2.1)) (by simp only [Call.varPayloads])
  | activatedResLoan hr hn hw | activatedResBorrow hr hn hw =>
      exact step hr hw (fun hf => hn ⟨frozen_opt_live hf.1, frozen_opt_live hf.2.1⟩)
        (by simp only [Call.varPayloads])
  | deadMutBorrow hr hn hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live (deadMutBorrow_frozen_lft hf)))
        deadMutBorrow_varPayloads
  | pinnedMutBorrowReset hr hn hw =>
      exact step hr hw (fun hf => hf.1.elim) (by simp only [Call.varPayloads])
  | deadShrBorrow hr hn hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live (deadShrBorrow_frozen_lft hf)))
        deadShrBorrow_varPayloads
  | shrBorrowKeep hr hn hd hl hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.2.2.1)) (by simp only [Call.varPayloads])
  | shrLoan hr hn hd hw =>
      exact Or.inr ⟨_, _, _, _, _, hn, hr, hw⟩
  | mutBorrowKeep hr hn hd hl hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.2.1)) (by simp only [Call.varPayloads])
  | cyclicMutBorrowKeep hr hn hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.1)) (by simp only [Call.varPayloads])
  | fakeMutLoan hr hn hd hw =>
      exact step hr hw (fun hf => hn (frozen_opt_live hf.1)) (by simp only [Call.varPayloads])
  | cyclicMutLoan hr hn hd hw =>
      exact step hr hw (fun hf => hf) (by simp only [Call.varPayloads])

/-- Payload properties stable under ending the lifetime of a hidden shared loan are
    preserved by simple end steps. -/
theorem DirectSimpleEnd.var_payload_property
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {P : Value → Prop}
    (h : DirectSimpleEnd Γ Ω Ω')
    (hwf : Env.WellFormed D Δ Γ Ω true) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload) :
    ∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload := by
  rcases h.lookup_varPayloads_or_shrLoan hvf with he | ⟨π, vis, ℓ, α, w, hn, hr, hw⟩
  · exact Env.var_payload_property_of_lookup hp he
  · exact hw.var_payload_property_shrLoanEnd_of_varFrozen hwf hvf hp hstable
      (fun hf => hn (frozen_opt_live hf)) hr

/-- Ending the lifetime of a hidden shared loan keeps a value frozen (`Value.Frozen` exempts hidden
    shared loans). -/
theorem Value.Frozen.endHiddenShrLoan {Γ : BC.LftCtx} {v v' : Value} {Q : PathElems}
    {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (hf : v.Frozen Γ) (hr : Read v Q (.shrLoan false ℓ α w))
    (hw : Write v Q (.shrLoan false ℓ none w) v') : v'.Frozen Γ :=
  hf.write hr hw (fun h => ⟨Or.inl rfl, h.2⟩)

/-- `var_frozen` in the phase-start context `Γ₀` across a simple end step (taken in `Γ`). -/
theorem DirectSimpleEnd.varFrozen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω')
    (hwf : Env.WellFormed D Δ Γ Ω true) (hvfΓ : Env.VarPayloadsFrozen Γ Ω)
    (hvf : Env.VarPayloadsFrozen Γ₀ Ω) : Env.VarPayloadsFrozen Γ₀ Ω' :=
  Env.VarPayloadsFrozen.of_envRead
    (h.var_payload_property hwf hvfΓ Value.Frozen.endHiddenShrLoan hvf.envRead)

theorem DirectSimpleEnd.cyclicResPairsUnderVar
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : DirectSimpleEnd Γ Ω Ω') (h : Ω.CyclicResPairsUnderVar)
    (hwf : Env.WellFormed D Δ Γ Ω true) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hwf' : Env.WellFormed D Δ Γ Ω' true) : Ω'.CyclicResPairsUnderVar := by
  rcases hs.lookup_varPayloads_or_shrLoan hvf with he | ⟨π, vis, ℓ, α, w, hn, hr, hw⟩
  · exact h.of_lookup_varPayloads hwf hwf' he
  · exact h.write_sameShape hr hw shrLoan_sameShape.1 shrLoan_sameShape.2

theorem Env.CyclicResPairsUnderVar.reserved_resolution
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b_0 f_b p : BC.Ty} {ts_l ts_b : List BC.Ty} {current out : Value}
    (h : Ω.CyclicResPairsUnderVar)
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hwf₂ : Env.WellFormed D Δ Γ Ω₂ true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hd : π_l.Disjoint π_b)
    (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) Ω₂)
    {Αs : BC.LftSet} (hseq : subtypedValSequence D Δ Γ Αs Ω.loanSet current (p :: ts_b) out)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out) :
    Ω₂.CyclicResPairsUnderVar := by
  by_cases hvar : PathElem.var ∈ π_l.projs
  · have hbvar := (h hl hb).mp hvar
    have origin : ∀ {π v d}, EnvRead Ω₂ π v → v.reservedDescriptor = some d →
        ∃ ρ before d₀, EnvRead Ω ρ before ∧ before.reservedDescriptor = some d₀ ∧
          ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d ∧
          (PathElem.var ∈ ρ.projs ↔ PathElem.var ∈ π.projs) := by
      intro π v d hr hdesc
      obtain ⟨ρ, before, d₀, hs, hdesc₀, hrel, hloc⟩ :=
        Env.resolveReserved_reserved_origin_location hl hb hd hwl hwb hto hlinks hr hdesc
          (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
      refine ⟨ρ, before, d₀, hs, hdesc₀, hrel, ?_⟩
      rcases hloc with rfl | ⟨Q, R, rfl, rfl, hQ, hR⟩
      · exact Iff.rfl
      · constructor
        · intro hm
          exact List.mem_append_left _ hbvar
        · intro hm
          exact List.mem_append_left _ hvar
    apply h.of_origin_status
    · intro π visible k A b₀ b f ts c hr
      obtain ⟨ρ, before, d₀, hs, hdesc, hrel, hloc⟩ := origin hr rfl
      have hk : d₀.stableKey = (2, k, [b₀], f) := hrel.1
      have hcurRel := hrel.2.2.1
      cases hc : d₀.fixedCurrent with
      | none => rw [hc] at hcurRel; cases hcurRel
      | some c₀ =>
          rw [d₀.eq_of_stableKey hk, hc] at hdesc
          obtain ⟨vis₀, β', ts₀, rfl, _⟩ := Value.reservedDescriptor_cyclicResLoan hdesc
          exact ⟨ρ, _, vis₀, β', f, ts₀, c₀, hs, hloc⟩
    · intro π k A b₀ b f₀ f p ts hr
      obtain ⟨ρ, before, d₀, hs, hdesc, hrel, hloc⟩ := origin hr rfl
      have hk : d₀.stableKey = (3, k, [b₀], p) := hrel.1
      have hcurRel := hrel.2.2.1
      cases hc : d₀.fixedCurrent with
      | some c₀ => rw [hc] at hcurRel; cases hcurRel
      | none =>
          rw [d₀.eq_of_stableKey hk, hc] at hdesc
          obtain ⟨β', ts₀, f₀', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hdesc
          exact ⟨ρ, _, β', f₀', d₀.contract, p, ts₀, hs, hloc⟩
  · have hbvar : PathElem.var ∉ π_b.projs := fun hm => hvar ((h hl hb).mpr hm)
    exact h.transfer_two_writes hwf hwf₂ hl hwl
      ((hwl.read_disjoint hd).mpr hb) hwb hvar hbvar
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by simpa only [Call.varPayloads] using Call.sequence_varPayloads hseq)

end BorrowCheck.LLBCA

end

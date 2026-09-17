module

public import BorrowCheck.LLBC.Proofs.Sim.WeakOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBC.Proofs.Sim.ExecutionPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.closed_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hc : Ω.ClosedCycles) :
    (Env.consAnon v Ω').ClosedCycles := by
  cases h with
  | op hrv hop =>
      exact hop.closed_preserves hc
  | mutBorrow hrv hp ht hcompat hvalid hβ hα hfresh hw hv =>
      rename_i p vc tp tc π ℓ α β
      subst hv
      have hv : vc.ClosedCycles := hp.closedCycles hc
      have hn := hp.mutable_no_cycle hc
      have hnew : (Value.mutLoan true ℓ α α tp []).ClosedCycles := Value.ClosedCycles.mutLoan
      have hout : Ω'.ClosedCycles := hc.envWrite hw hnew hn
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hout (Value.ClosedCycles.mutBorrow hv) hr
  | shrBorrowFresh hrv hp hβ hα hs hvalid hfresh hw hv =>
      rename_i p va τ π ℓ α β
      subst hv
      have hn := hp.noShrDeref_no_cycle hc
      have hv : va.ClosedCycles := hc.envRead hp.read_at_output hn
      have hout : Ω'.ClosedCycles := hc.envWrite hw (Value.ClosedCycles.shrLoan hv) hn
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hout Value.ClosedCycles.shrBorrow hr
  | shrBorrowBorrow hrv hp hr hβ hα hproj hs hvalid hv =>
      subst hv
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hc Value.ClosedCycles.shrBorrow hr
  | shrBorrowLoan hrv hp hβ hα hproj hs hvalid hv =>
      subst hv
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hc Value.ClosedCycles.shrBorrow hr
  | boolNeg hrv hop hv =>
      subst hv
      have hheld : (Env.consAnon _ Ω').ClosedCycles := hop.closed_preserves hc
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hheld.tail_consAnon Value.ClosedCycles.lit hr
  | u32Add hrv hop₁ hop₂ hv =>
      subst hv
      have hheld₁ : (Env.consAnon _ _).ClosedCycles := hop₁.closed_preserves hc
      have hheld₂ : (Env.consAnon _ Ω').ClosedCycles := hop₂.closed_preserves hheld₁.tail_consAnon
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hheld₂.tail_consAnon Value.ClosedCycles.lit hr
  | new hrv hop hv =>
      subst hv
      have hheld : (Env.consAnon _ Ω').ClosedCycles := hop.closed_preserves hc
      intro π vis ℓ α τ ts hr
      exact Env.ClosedCycles.consAnon hheld.tail_consAnon
        (Value.ClosedCycles.box hheld.head_consAnon) hr

theorem EvalRv.weak_bindings_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hD : D.WellFormed)
    (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    ∀ p ∈ (Env.consAnon v Ω').bindings, p.2.WeakWellFormed D Δ := by
  cases h with
  | op hrv hop =>
      exact hop.weak_bindings_preserves hD hΔ hb
  | mutBorrow hrv hp ht hcompat hvalid hβ hα hfresh hw hv =>
      rename_i p vc tp tc π ℓ α β
      subst hv
      have hvc := hp.read_at_output.weak_value hb
      have htc : tc.WellFormed D Δ.toBC := by simpa only [ht.toBC_eq] using hvc.toBC
      have htp := (BC.Compat.wellFormed_iff hD hcompat).mpr htc
      have hnew : (Value.mutLoan true ℓ α α tp []).WeakWellFormed D Δ :=
        ⟨htp, by simp⟩
      have hcomp : BC.Compat D vc.toBC (Value.mutLoan true ℓ α α tp []).toBC := by
        simp only [Value.toBC, latestFuture, ht.toBC_eq]
        exact (BC.Compat.mutLoan rfl hcompat).symm
      apply WeakOperands.bindings_cons
        (hw.weak_bindings hD hΔ hb hnew hp.read_at_output hcomp)
      exact ⟨⟨tc, ht, hcompat.symm⟩, hvc, htp⟩
  | shrBorrowFresh hrv hp hβ hα hs hvalid hfresh hw hv =>
      rename_i p va τ π ℓ α β
      subst hv
      have hva := hp.read_at_output.weak_value hb
      have hτ := (BC.Compat.wellFormed_iff hD (hs.toBC_compat_weak hD hva)).mp hva.toBC
      have hcomp : BC.Compat D va.toBC (Value.shrLoan true ℓ (some α) va).toBC := by
        simp only [Value.toBC]
        exact (BC.Compat.shrLoan rfl (.refl rfl)).symm
      exact WeakOperands.bindings_cons
        (hw.weak_bindings hD hΔ hb hva hp.read_at_output hcomp) ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowBorrow hrv hp hr hβ hα hproj hs hvalid hv =>
      subst hv
      have hva := (hproj.read_at_output
        (hr.append (.shrLoan rfl rfl (.base rfl rfl)))).weak_value hb
      have hτ := (BC.Compat.wellFormed_iff hD (hs.toBC_compat_weak hD hva)).mp hva.toBC
      exact WeakOperands.bindings_cons hb ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowLoan hrv hp hβ hα hproj hs hvalid hv =>
      subst hv
      have hva := (hproj.read_at_output
        (hp.read_at_output.append (.shrLoan rfl rfl (.base rfl rfl)))).weak_value hb
      have hτ := (BC.Compat.wellFormed_iff hD (hs.toBC_compat_weak hD hva)).mp hva.toBC
      exact WeakOperands.bindings_cons hb ⟨.refl rfl, hτ, hτ⟩
  | boolNeg hrv hop hv =>
      subst hv
      have hheld := hop.weak_bindings_preserves hD hΔ hb
      exact WeakOperands.bindings_cons (WeakOperands.bindings_tail (vs := [_]) hheld) trivial
  | u32Add hrv hop₁ hop₂ hv =>
      subst hv
      have hheld₁ := hop₁.weak_bindings_preserves hD hΔ hb
      have hheld₂ := hop₂.weak_bindings_preserves hD hΔ
        (WeakOperands.bindings_tail (vs := [_]) hheld₁)
      exact WeakOperands.bindings_cons (WeakOperands.bindings_tail (vs := [_]) hheld₂) trivial
  | new hrv hop hv =>
      subst hv
      have hheld := hop.weak_bindings_preserves hD hΔ hb
      apply WeakOperands.bindings_cons (WeakOperands.bindings_tail (vs := [_]) hheld)
      simpa only [Value.WeakWellFormed] using WeakOperands.bindings_head hheld

theorem EvalRv.mutBorrow_weak_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (h : EvalRv D Δ Γ Ω (.mutBorrow p) v Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ (Env.consAnon v Ω') := by
  have hbindings := h.weak_bindings_preserves hs.1.declsWf hs.1.tyVarsWf hs.1.bindingsWf
  constructor
  · cases h with
    | mutBorrow hrv hp ht hcompat hvalid hβ hα hfresh hw hv =>
        rename_i p' vc tp tc π ℓ α β
        subst hv
        have hnc := hp.mutable_no_cycle hs.2
        have hf : ℓ ∉ Ω.loanSet := by simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfresh
        have loanMem : ∀ {r : Value} {k : LoanId}, r.loanId = some k → k ∈ r.loanSet := by
          intro r k hid
          rcases Value.loanId_eq_some_iff.mp hid with
            ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, v, rfl⟩
          · simp [Value.loanSet, Value.loans]
          · simp [Value.loanSet, Value.loans]
          · simp [Value.loanSet, Value.loans]
        have borrowMem : ∀ {r : Value} {k : LoanId}, r.mutBorrowId = some k → k ∈ r.loanSet := by
          intro r k hid
          rcases Value.mutBorrowId_eq_some_iff.mp hid with
            ⟨α₀, α, τ, v, rfl⟩ | ⟨α, tp, tc, v, rfl⟩
          · simp [Value.loanSet, Value.loans]
          · simp [Value.loanSet, Value.loans]
        cases hp with
        | @base i root hfind hlook hpe =>
            rcases place_mut_read hpe rfl with ⟨Pi, hpath, hread⟩ | hcycle
            · simp only [List.nil_append] at hpath
              subst π
              have loanSplit : ∀ {ρ r k},
                  EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) tp vc) Ω') ρ r →
                  r.loanId = some k →
                  (ρ = ⟨i + 1, Pi⟩ ∧ k = ℓ) ∨
                  ∃ source, MutBorrowRelocated i Pi source ρ ∧ EnvRead Ω source r := by
                intro ρ r k hr hid
                rcases Value.loanId_eq_some_iff.mp hid with
                  ⟨vis, α₀, α', τ, ts, rfl⟩ | ⟨vis, α', τ, ts, rfl⟩ | ⟨vis, α', v, rfl⟩
                · rcases mutBorrowReloc_in_mutLoan hlook hread hw hr with
                    ⟨he, hk, ha, hb, ht, hs⟩ | ⟨source, hrel, hs⟩
                  · exact Or.inl ⟨he, hk⟩
                  · exact Or.inr ⟨source, hrel, hs⟩
                · exact Or.inr (mutBorrowReloc_in_simple hlook hread hw
                    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)
                · exact Or.inr (mutBorrowReloc_in_simple hlook hread hw
                    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr)
              have borrowSplit : ∀ {ρ r k},
                  EnvRead (Env.consAnon (.mutBorrow ℓ α (some β) tp vc) Ω') ρ r →
                  r.mutBorrowId = some k →
                  (ρ = ⟨0, []⟩ ∧ k = ℓ) ∨
                  ∃ source r₀, MutBorrowRelocated i Pi source ρ ∧
                    EnvRead Ω source r₀ ∧ r₀.mutBorrowId = some k := by
                intro ρ r k hr hid
                rcases Value.mutBorrowId_eq_some_iff.mp hid with
                  ⟨α₀, α', τ, v, rfl⟩ | ⟨α', tp', tc', v, rfl⟩
                · rcases mutBorrowReloc_in_mutBorrow hlook hread hw hr with
                    ⟨he, hk, ha, hb, ht, hv⟩ | ⟨source, current, hrel, hs⟩
                  · exact Or.inl ⟨he, hk⟩
                  · exact Or.inr ⟨source, _, hrel, hs, rfl⟩
                · obtain ⟨source, hrel, hs⟩ := mutBorrowReloc_in_simple hlook hread hw
                    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
                  exact Or.inr ⟨source, _, hrel, hs, rfl⟩
              refine ⟨hs.1.declsWf, hs.1.tyVarsWf, hbindings, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro π₀ π₁ k r₀ r₁ hr₀ hr₁ hid₀ hid₁
                rcases loanSplit hr₀ hid₀ with ⟨hp₀, hk₀⟩ | ⟨ρ₀, hrel₀, hsrc₀⟩
                · rcases loanSplit hr₁ hid₁ with ⟨hp₁, hk₁⟩ | ⟨ρ₁, hrel₁, hsrc₁⟩
                  · exact hp₁.trans hp₀.symm
                  · subst k
                    exact (hf (hsrc₁.loanSet_subset_reloc (loanMem hid₁))).elim
                · rcases loanSplit hr₁ hid₁ with ⟨hp₁, hk₁⟩ | ⟨ρ₁, hrel₁, hsrc₁⟩
                  · subst k
                    exact (hf (hsrc₀.loanSet_subset_reloc (loanMem hid₀))).elim
                  · have he := hs.1.loanUnique hsrc₀ hsrc₁ hid₀ hid₁
                    subst ρ₁
                    apply (mutBorrowReloc_old_inj hlook hw hrel₀ hrel₁ hr₀ hr₁ ?_ ?_).symm
                    · intro he
                      apply hf
                      apply hsrc₀.loanSet_subset_reloc
                      rw [he]
                      simp [Value.loanSet, Value.loans]
                    · intro he
                      apply hf
                      apply hsrc₁.loanSet_subset_reloc
                      rw [he]
                      simp [Value.loanSet, Value.loans]
              · intro π₀ π₁ k r₀ r₁ hr₀ hr₁ hid₀ hid₁
                rcases borrowSplit hr₀ hid₀ with ⟨hp₀, hk₀⟩ | ⟨ρ₀, u₀, hrel₀, hsrc₀, hi₀⟩
                · rcases borrowSplit hr₁ hid₁ with ⟨hp₁, hk₁⟩ | ⟨ρ₁, u₁, hrel₁, hsrc₁, hi₁⟩
                  · exact hp₁.trans hp₀.symm
                  · subst k
                    exact (hf (hsrc₁.loanSet_subset_reloc (borrowMem hi₁))).elim
                · rcases borrowSplit hr₁ hid₁ with ⟨hp₁, hk₁⟩ | ⟨ρ₁, u₁, hrel₁, hsrc₁, hi₁⟩
                  · subst k
                    exact (hf (hsrc₀.loanSet_subset_reloc (borrowMem hi₀))).elim
                  · have he := hs.1.borrowUnique hsrc₀ hsrc₁ hi₀ hi₁
                    subst ρ₁
                    apply (mutBorrowReloc_old_inj hlook hw hrel₀ hrel₁ hr₀ hr₁ ?_ ?_).symm
                    · intro he
                      rw [he] at hid₀
                      simp [Value.mutBorrowId] at hid₀
                    · intro he
                      rw [he] at hid₁
                      simp [Value.mutBorrowId] at hid₁
              · intro π_l vis k α₀ α_l tf ts hl
                rcases mutBorrowReloc_in_mutLoan hlook hread hw hl with
                  ⟨he, hk, ha₀, ha, ht, hts⟩ | ⟨ρ_l, hrel_l, hsrc_l⟩
                · subst π_l; subst k; subst α₀; subst α_l; subst tf; subst ts
                  exact ⟨⟨0, []⟩, α, some β, tp, vc, .base rfl (.base rfl rfl), .refl rfl⟩
                · obtain ⟨ρ_b, β₀, β', τ, current, hsrc_b, ht⟩ := hs.1.mlToMb hsrc_l
                  obtain ⟨π_b, current', hrel_b, hb⟩ := mutBorrowReloc_out_mutBorrow hlook hread hw hsrc_b
                  exact ⟨π_b, β₀, β', τ, current', hb, ht⟩
              · intro π_b k β₀ β' τ current hb
                rcases mutBorrowReloc_in_mutBorrow hlook hread hw hb with
                  ⟨he, hk, ha₀, ha, ht, hv⟩ | ⟨ρ_b, current₀, hrel_b, hsrc_b⟩
                · subst π_b; subst k; subst β₀; subst β'; subst τ; subst current
                  refine ⟨⟨i + 1, Pi⟩, true, α, α, tp, [], ?_, .refl rfl⟩
                  exact consAnon_envRead_succ.mpr hw.readback
                · obtain ⟨ρ_l, vis, α₀, α', tf, ts, hsrc_l, ht⟩ := hs.1.mbToMl hsrc_b
                  obtain ⟨π_l, hrel_l, hl⟩ := mutBorrowReloc_out_simple hlook hread hw
                    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hsrc_l
                  exact ⟨π_l, vis, α₀, α', tf, ts, hl, ht⟩
              · intro π_l vis k α' tf ts hl
                obtain ⟨ρ_l, hrel_l, hsrc_l⟩ := mutBorrowReloc_in_simple hlook hread hw
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
                obtain ⟨ρ_b, β', tp', tc', vc', hsrc_b, ht⟩ := hs.1.cmlToCmb hsrc_l
                obtain ⟨π_b, hrel_b, hb⟩ := mutBorrowReloc_out_simple hlook hread hw
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hsrc_b
                exact ⟨π_b, β', tp', tc', vc', hb, ht⟩
              · intro π_b k β' tp' tc' vc' hb
                obtain ⟨ρ_b, hrel_b, hsrc_b⟩ := mutBorrowReloc_in_simple hlook hread hw
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
                obtain ⟨ρ_l, vis, α', tf, ts, hsrc_l, ht⟩ := hs.1.cmbToCml hsrc_b
                obtain ⟨π_l, hrel_l, hl⟩ := mutBorrowReloc_out_simple hlook hread hw
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hsrc_l
                exact ⟨π_l, vis, α', tf, ts, hl, ht⟩
              · intro π_b k P α₀ τ₀ α' τ hb
                obtain ⟨ρ_b, hrel_b, hsrc_b⟩ := mutBorrowReloc_in_simple hlook hread hw
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
                obtain ⟨ρ_l, ρ', vis, γ, vl, va, hsrc_l, hp', ht⟩ := hs.1.sbToSl hsrc_b
                obtain ⟨π_l, hrel_l, hl⟩ := mutBorrowReloc_out_simple hlook hread hw
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hsrc_l
                obtain ⟨π', hrel', hp''⟩ := hp'.mutBorrowReloc_out hlook hread hw (hrel_l.append .loan)
                exact ⟨π_l, π', vis, γ, vl, va, hl, hp'', ht⟩
            · exact (hnc hcycle).elim
    | op he | shrBorrowFresh he | shrBorrowBorrow he | shrBorrowLoan he
    | boolNeg he | u32Add he | new he => cases he
  · intro π vis ℓ α τ ts hr
    exact h.closed_preserves hs.2 hr

end BorrowCheck.LLBCA

end

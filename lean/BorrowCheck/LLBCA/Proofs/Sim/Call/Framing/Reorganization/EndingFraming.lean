module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem payloads_frozen_flatMap {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length),
      (∀ w ∈ varPayloads vs[i], w.Frozen Γ) →
      ∀ w ∈ varPayloads vs'[i], w.Frozen Γ)
    (hf : ∀ w ∈ vs.flatMap varPayloads, w.Frozen Γ) :
    ∀ w ∈ vs'.flatMap varPayloads, w.Frozen Γ := by
  intro w hw
  obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi' : i < vs.length := by omega
  apply h i hi' ?_ w hm
  intro v hv
  exact hf v (List.mem_flatMap.mpr ⟨vs[i], List.getElem_mem hi', hv⟩)

/-- Metadata ending may change layouts inside an opaque payload, but retains
its original frozen provenance when the caller's frozen names remain live. -/
theorem ending_payloads_frozen {D : BC.DeclCtx} {Γ Ξ : BC.LftCtx} {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (h : Value.EndLifetimes D Ξ v v')
    (hf : ∀ w ∈ varPayloads v, w.Frozen Γ) :
    ∀ w ∈ varPayloads v', w.Frozen Γ := by
  induction h with
  | lit hs ht =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | fnPtr hs ht _ hτ =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | ifThenElse hs ht hi hi₀ ho ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | var hs ht hc ih =>
      subst_vars
      simp only [varPayloads, List.mem_cons, or_imp, forall_and, forall_eq] at hf ⊢
      exact ⟨ending_preserves_frozen havoid hc hf.1, ih hf.2⟩
  | tuple hs ht hl hc ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact payloads_frozen_flatMap hl ih hf
  | mutLoan hs ht hf hl hc =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | mutBorrow hs ht hpin hp hc ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | deadMutBorrowNone hs ht hp₀ hp hc₀ hc =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | deadMutBorrowSome hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | cyclicMutLoan hs ht hf hl hc =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | pinnedMutBorrow hs ht hp₀ hp hc hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | virtualMutLoan hs ht hv ht' hl hc ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | fakeMutLoan hs ht hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | shrLoan hs ht hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | shrBorrow hs ht ht₀ ht' =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | deadShrBorrowNone hs ht ht₀ ht' =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | deadShrBorrowSome hs ht ht₀ ht' hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | box hs ht hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | adt hs ht hlα hα hlτ hτ hθ hlυ hυ _ ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact payloads_frozen_flatMap hlυ ih hf
  | cons hs ht hlτ hτ hlv hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact payloads_frozen_flatMap hlv ih hf
  | variants hs ht hlv hv hbc ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact payloads_frozen_flatMap hlv ih hf
  | botNone hs ht hc =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | botSome hs ht hv hc ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | resLoan hs ht hp hc hfuture hn hseq ih
  | cyclicResLoan hs ht hfuture hn hseq hc ih
  | activatedResLoan hs ht hp hc hfuture hi ih
  | activatedResBorrow hs ht hp hfuture hc ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | resBorrow hs ht hp hn hseq hfuture
  | cyclicResBorrow hs ht hp hn hseq hfuture =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]

theorem ending_preserves_var_frozen {D : BC.DeclCtx} {Γ Ξ : BC.LftCtx}
    {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (h : Value.EndLifetimes D Ξ v v')
    (hf : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ) :
    ∀ {P name w}, Read v' P (.var name w) → w.Frozen Γ := by
  intro P name w hr
  apply ending_payloads_frozen havoid h ?_ w (read_var_mem_payloads hr)
  intro v hv
  obtain ⟨a, Q, hq⟩ := mem_payloads_read _ hv
  exact hf hq

theorem envEnding_preserves_var_frozen {D : BC.DeclCtx} {Γ Ξ : BC.LftCtx}
    {Ω Ω' : Env}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (he : Env.EndLifetimes D Ξ Ω Ω')
    (hf : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ) :
    ∀ p ∈ Ω'.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ := by
  have hp := (Env.EndLifetimes.iff_extend.mp he).2.1
  generalize Ω.bindings = bs at hp hf
  generalize Ω'.bindings = bs' at hp ⊢
  induction hp with
  | nil => intro p hp; simp at hp
  | @cons p p' bs bs' hs ht ih =>
      intro q hq P name w hr
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ending_preserves_var_frozen
          (fun α h => (BC.LftCtx.extend_nil_live _ _ _).2 (Or.inl (havoid α h))) hs.2
          (hf p (List.mem_cons_self ..)) hr
      · exact ih (fun r hr => hf r (List.mem_cons_of_mem _ hr)) q hq hr

/-- Original outer-frame validity survives actual metadata ending. It is
separate from the stronger frozen-payload predicate used for type variables. -/
theorem envEnding_preserves_outer_frozen {D : BC.DeclCtx} {Γ Ξ : BC.LftCtx}
    {Ω Ω' : Env}
    (he : Env.EndLifetimes D Ξ Ω Ω') (hnone : Ω.noLifetimeFor Ξ)
    (hf : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω' := by
  have he := Env.EndLifetimes.iff_extend.mp he
  have hp := Env.forall₂_outFrames_bindings Ω.elems Ω'.elems he.1 he.2.1
  have hn : ∀ p ∈ Ω.outFrames.bindings, p.2.noLifetimeFor (Ξ.extend Ω.hidden []) :=
    fun p hp => Value.noLifetimeFor.hctx_iff.mp (hnone p (Env.mem_bindings_of_mem_outFrames hp))
  unfold Env.OuterFramesFrozen at hf ⊢
  generalize Ω.outFrames.bindings = bs at hp hf hn
  generalize Ω'.outFrames.bindings = bs' at hp ⊢
  induction hp with
  | nil => intro b v hp; simp at hp
  | @cons p p' bs bs' hs ht ih =>
      intro b v hq
      rcases List.mem_cons.mp hq with he' | hq
      · obtain ⟨b₀, w⟩ := p
        obtain ⟨hb, hw⟩ := hs
        subst he'
        simp only at hb hw
        subst hb
        exact (hw.outerLifetimes_subset (hn (BC.Binder.named b, w) (List.mem_cons_self ..))).trans
          (hf b w (List.mem_cons_self ..))
      · exact ih (fun b r hr => hf b r (List.mem_cons_of_mem _ hr))
          (fun r hr => hn r (List.mem_cons_of_mem _ hr)) b v hq

end BorrowCheck.LLBCA.Call

end

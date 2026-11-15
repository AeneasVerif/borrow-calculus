module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem payloads_frozen_flatMap {Γ : LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length),
      (∀ w ∈ varPayloads vs[i], w.FrozenValue Γ) →
      ∀ w ∈ varPayloads vs'[i], w.FrozenValue Γ)
    (hf : ∀ w ∈ vs.flatMap varPayloads, w.FrozenValue Γ) :
    ∀ w ∈ vs'.flatMap varPayloads, w.FrozenValue Γ := by
  intro w hw
  obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi' : i < vs.length := by omega
  apply h i hi' ?_ w hm
  intro v hv
  exact hf v (List.mem_flatMap.mpr ⟨vs[i], List.getElem_mem hi', hv⟩)

/-- Metadata ending may change layouts inside an opaque payload, but retains
its original frozen provenance when the caller's frozen names remain live. -/
theorem ending_payloads_frozen {D : BC.DeclCtx} {Γ Ξ : LftCtx} {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (h : Value.EndLifetimes D Ξ v v')
    (hf : ∀ w ∈ varPayloads v, w.FrozenValue Γ) :
    ∀ w ∈ varPayloads v', w.FrozenValue Γ := by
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
      exact ⟨ending_preserves_frozenValue havoid hc hf.1, ih hf.2⟩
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
  | deadMutBorrow hs ht hp₀ hp hc₀ hc =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | cyclicMutLoan hs ht hf hl hc =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hv ih =>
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
  | deadShrBorrow hs ht ht₀ ht' =>
      subst_vars
      simp only [varPayloads, List.not_mem_nil, false_implies, forall_const]
  | box hs ht hv ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact ih hf
  | adt hs ht hlα hα hlτ hτ hlυ hυ hpin ih =>
      subst_vars
      simp only [varPayloads] at hf ⊢
      exact payloads_frozen_flatMap hlυ ih hf
  | cons hs ht hlτ hτ hlv hv ih =>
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

theorem ending_preserves_var_frozen {D : BC.DeclCtx} {Γ Ξ : LftCtx}
    {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (h : Value.EndLifetimes D Ξ v v')
    (hf : ∀ {P name w}, Read v P (.var name w) → w.FrozenValue Γ) :
    ∀ {P name w}, Read v' P (.var name w) → w.FrozenValue Γ := by
  intro P name w hr
  apply ending_payloads_frozen havoid h ?_ w (read_var_mem_payloads hr)
  intro v hv
  obtain ⟨a, Q, hq⟩ := mem_payloads_read _ hv
  exact hf hq

theorem envEnding_preserves_var_frozen {D : BC.DeclCtx} {Γ Ξ : LftCtx}
    {Ω Ω' : Env}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (he : Env.EndLifetimes D Ξ Ω Ω')
    (hf : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.FrozenValue Γ) :
    ∀ p ∈ Ω'.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.FrozenValue Γ := by
  have hp := he.2
  generalize Ω.bindings = bs at hp hf
  generalize Ω'.bindings = bs' at hp ⊢
  induction hp with
  | nil => intro p hp; simp at hp
  | @cons p p' bs bs' hs ht ih =>
      intro q hq P name w hr
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ending_preserves_var_frozen havoid hs.2 (hf p (List.mem_cons_self ..)) hr
      · exact ih (fun r hr => hf r (List.mem_cons_of_mem _ hr)) q hq hr

end BorrowCheck.LLBCA.Call

end

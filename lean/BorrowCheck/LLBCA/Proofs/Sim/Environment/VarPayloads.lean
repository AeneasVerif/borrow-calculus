module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Subtyping
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-only list of the concrete values stored inside variable wrappers. -/
def varPayloads : Value → List Value
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ v
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => varPayloads v
  | .resBorrow .. | .cyclicResBorrow .. => []
  | .lit _ _ => []
  | .ifThenElse _ _ v _ _ => varPayloads v
  | .var _ v => v :: varPayloads v
  | .tuple vs => vs.flatMap varPayloads
  | .mutLoan _ _ _ _ _ _ => []
  | .mutBorrow _ _ _ _ _ v => varPayloads v
  | .deadMutBorrow _ _ _ _ _ none => []
  | .deadMutBorrow _ _ _ _ _ (some v) => varPayloads v
  | .cyclicMutLoan _ _ _ _ _ _ => []
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => varPayloads v
  | .virtualMutLoan _ _ v _ _ => varPayloads v
  | .fakeMutLoan _ v => varPayloads v
  | .shrLoan _ _ _ v => varPayloads v
  | .shrBorrow _ _ _ _ _ => []
  | .deadShrBorrow _ _ _ none => []
  | .deadShrBorrow _ _ _ (some v) => varPayloads v
  | .fnPtr .. => []
  | .box v => varPayloads v
  | .adt _ _ _ _ _ vs => vs.flatMap varPayloads
  | .variants _ _ _ vs _ => vs.flatMap varPayloads
  | .bot none _ => []
  | .bot (some v) _ => varPayloads v

theorem read_var_mem_payloads {v w : Value} {P : PathElems} {name : String}
    (h : Read v P (.var name w)) : w ∈ varPayloads v := by
  generalize hv : Value.var name w = r at h
  induction h with
  | resLoan hs hp hr ih | cyclicResLoan hs hp hr ih
  | activatedResLoan hs hp hr ih | activatedResBorrow hs hp hr ih | ifThenElse hs hp hr ih =>
      subst_vars
      simpa only [varPayloads] using ih rfl
  | base hp he =>
      subst_vars
      simp only [varPayloads]
      exact List.mem_cons_self ..
  | var hs hp hr ih =>
      subst_vars
      simp only [varPayloads]
      exact List.mem_cons_of_mem _ (ih rfl)
  | derefBox hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | derefMutBorrow hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | cyclicMutBorrow hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | virtualMutLoan hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | fakeMutLoan hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | bot hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | deadMutBorrow hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | deadShrBorrow hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | shrLoan hs hp hr ih => subst_vars; simpa only [varPayloads] using ih rfl
  | fieldTuple hs hg hp hr ih =>
      subst_vars
      simp only [varPayloads]
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hg, ih rfl⟩
  | fieldAdt hs hg hp hr ih | fieldVariants hs hg hp hr ih =>
      subst_vars
      simp only [varPayloads]
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hg, ih rfl⟩

private theorem flatMap_payloads_eq {vs vs' : List Value}
    (hl : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length),
      varPayloads vs'[i] = varPayloads vs[i]) :
    vs'.flatMap varPayloads = vs.flatMap varPayloads := by
  have hm : vs'.map varPayloads = vs.map varPayloads := by
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hi'
      simp only [List.getElem_map]
      exact h i (by simpa using hi')
  exact congrArg List.flatten hm

/-- Every operational subtype preserves all opaque payloads literally.
This includes newly introduced ghost wrappers and finite future-view chains. -/
theorem subtype_varPayloads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : varPayloads v' = varPayloads v := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ v v' _ => varPayloads v' = varPayloads v)
    (motive_2 := fun _ _ _ _ => True)
  case refl => intros; subst_vars; rfl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ hs ht ihs iht
    exact iht.trans ihs
  case literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    simp only [varPayloads]
  case ifThenElse =>
    intros
    subst_vars
    simp only [varPayloads]
    assumption
  case resLoan | activatedResLoan | activatedResBorrow | activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    simp only [varPayloads]
    assumption
  case resBorrow | cyclicResBorrow | cyclicResLoan | activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    simp only [varPayloads]
  case mutBorrow => intros; subst_vars; simp only [varPayloads]; assumption
  case cyclicMutBorrow => intros; subst_vars; simp only [varPayloads]
  case deadMutBorrow =>
    intro _ _ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v? hv hv' _ _ _
    subst v
    subst v'
    cases v? with
    | none => simp only [varPayloads]
    | some w => simp only [varPayloads]
  case shrBorrow => intros; subst_vars; simp only [varPayloads]
  case deadShrBorrow =>
    intro _ _ v v' α β τ₀ τ τ' v? hv hv' _ _
    subst v
    subst v'
    cases v? with
    | none => simp only [varPayloads]
    | some w => simp only [varPayloads]
  case mutLoan => intros; subst_vars; simp only [varPayloads]
  case cyclicMutLoan => intros; subst_vars; simp only [varPayloads]
  case virtualMutLoan => intros; subst_vars; simp only [varPayloads]; assumption
  case fakeMutLoan => intros; subst_vars; simp only [varPayloads]; assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' vi α₀ α τ_f τs vl hs hd hlen hstart hlast hsub hto ih
    subst v
    have hall : ∀ i (hi : i < vl.length),
        varPayloads vl[i] = varPayloads vl[0] := by
      intro i
      induction i with
      | zero => intro hi; rfl
      | succ i ihi =>
          intro hi
          have hb : i < (τ_f :: τs).length := by omega
          exact (ih i hb).trans (ihi (by omega))
    have he := hall (τ_f :: τs).length (by omega)
    simpa only [hstart, hlast, varPayloads] using he
  case fakeMutLoanDeadLeft => intros; subst_vars; simp only [varPayloads]; assumption
  case shrLoan => intros; subst_vars; simp only [varPayloads]; assumption
  case shrLoanDeadLeft => intros; subst_vars; simp only [varPayloads]; assumption
  case box => intros; subst_vars; simp only [varPayloads]; assumption
  case tuple =>
    intros
    subst_vars
    simp only [varPayloads]
    apply flatMap_payloads_eq
    · assumption
    · assumption
  case adt =>
    intros
    subst_vars
    simp only [varPayloads]
    apply flatMap_payloads_eq
    · assumption
    · assumption
  case variants =>
    intro _ Λ v v' T T_d n τs τs' vs vs' V V' σ hv hv' _ _ _ _ _ _
      _ _ _ _ _ _ _ hlen _ ih
    subst v v'
    simp only [varPayloads]
    exact flatMap_payloads_eq hlen ih
  case consVariants =>
    intro _ Λ v v' T T_d n τs vs vs' V hv hv' _ _ _ _ hlen _ ih
    subst v v'
    simp only [varPayloads]
    exact flatMap_payloads_eq hlen ih
  case variantsCons =>
    intro _ Λ v v' T T_d n τs vs vs' V hv hv' _ _ _ hlen _ ih
    subst v v'
    simp only [varPayloads]
    exact flatMap_payloads_eq hlen ih
  case variantsAdt =>
    intro _ Λ v v' T T_d n τs τs' αs' σ vs vs' V hv hv' _ _ hlen _ _ _ _ _ _ ih
    subst v v'
    simp only [varPayloads]
    exact flatMap_payloads_eq hlen ih
  case bot => intros; subst_vars; simp only [varPayloads]; assumption
  case mutBorrowDeadRight | shrBorrowDeadRight =>
    intros; subst_vars; simp only [varPayloads]; assumption
  case botBotEmpty => intros; subst_vars; simp only [varPayloads]
  case botBotValue => intros; subst_vars; simp only [varPayloads]; assumption
  case deadMutBorrowValue => intros; subst_vars; simp only [varPayloads]; assumption
  case deadShrBorrowValue => intros; subst_vars; simp only [varPayloads]; assumption
  case virtualMutLoanRight => intros; subst_vars; simp only [varPayloads]; assumption
  case fakeMutLoanRight => intros; subst_vars; simp only [varPayloads]; assumption
  case shrLoanRight => intros; subst_vars; simp only [varPayloads]; assumption
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case shrLoan => intros; trivial
  case fnPtr =>
    intros
    subst_vars
    simp only [varPayloads]
  case fnPtr => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow =>
    intros
    trivial
  case ifThenElse => intros; trivial

theorem mem_payloads_read (v : Value) {w : Value} (h : w ∈ varPayloads v) :
    ∃ name P, Read v P (.var name w) := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .ifThenElse :: P, .ifThenElse rfl rfl hr⟩
  | resBorrow | cyclicResBorrow | fnPtr => simp only [varPayloads, List.not_mem_nil] at h
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read current h
      exact ⟨name, .loan :: P, .resLoan rfl rfl hr⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read current h
      exact ⟨name, .loan :: P, .cyclicResLoan rfl rfl hr⟩
  | activatedResLoan α p c β f current =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read current h
      exact ⟨name, .loan :: P, .activatedResLoan rfl rfl hr⟩
  | activatedResBorrow α p β f current =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read current h
      exact ⟨name, .loan :: P, .activatedResBorrow rfl rfl hr⟩
  | lit q l => simp only [varPayloads, List.not_mem_nil] at h
  | var name v =>
      simp only [varPayloads, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨name, [], .base rfl rfl⟩
      · obtain ⟨a, P, hr⟩ := mem_payloads_read v h
        exact ⟨a, .var :: P, .var rfl rfl hr⟩
  | tuple vs =>
      simp only [varPayloads, List.mem_flatMap] at h
      obtain ⟨v, hv, hw⟩ := h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨name, P, hr⟩ := mem_payloads_read v hw
      have hg : vs[i]? = some v := (List.getElem?_eq_getElem hi).trans (congrArg some he)
      exact ⟨name, .field i :: P, .fieldTuple rfl hg rfl hr⟩
  | mutLoan vis ℓ α₀ α τ_f τs => simp only [varPayloads, List.not_mem_nil] at h
  | mutBorrow ℓ α₀ α τ_p₀ τ_p v =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .deref :: P, .derefMutBorrow rfl rfl hr⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v =>
      cases v with
      | none => simp only [varPayloads, List.not_mem_nil] at h
      | some v =>
          simp only [varPayloads] at h
          obtain ⟨name, P, hr⟩ := mem_payloads_read v h
          exact ⟨name, .bot :: P, .deadMutBorrow rfl rfl hr⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => simp only [varPayloads, List.not_mem_nil] at h
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .cycle :: P, .cyclicMutBorrow rfl rfl hr⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .loan :: P, .virtualMutLoan rfl rfl hr⟩
  | fakeMutLoan α v =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .loan :: P, .fakeMutLoan rfl rfl hr⟩
  | shrLoan vis ℓ α v =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .loan :: P, .shrLoan rfl rfl hr⟩
  | shrBorrow ℓ α₀ τ₀ α τ => simp only [varPayloads, List.not_mem_nil] at h
  | deadShrBorrow α τ₀ τ v =>
      cases v with
      | none => simp only [varPayloads, List.not_mem_nil] at h
      | some v =>
          simp only [varPayloads] at h
          obtain ⟨name, P, hr⟩ := mem_payloads_read v h
          exact ⟨name, .bot :: P, .deadShrBorrow rfl rfl hr⟩
  | box v =>
      simp only [varPayloads] at h
      obtain ⟨name, P, hr⟩ := mem_payloads_read v h
      exact ⟨name, .deref :: P, .derefBox rfl rfl hr⟩
  | adt T n cons αs τs vs =>
      simp only [varPayloads, List.mem_flatMap] at h
      obtain ⟨v, hv, hw⟩ := h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨name, P, hr⟩ := mem_payloads_read v hw
      have hg : vs[i]? = some v := (List.getElem?_eq_getElem hi).trans (congrArg some he)
      exact ⟨name, .field i :: P, .fieldAdt rfl hg rfl hr⟩
  | variants T n τs vs V =>
      simp only [varPayloads, List.mem_flatMap] at h
      obtain ⟨v, hv, hw⟩ := h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨name, P, hr⟩ := mem_payloads_read v hw
      have hg : vs[i]? = some v := (List.getElem?_eq_getElem hi).trans (congrArg some he)
      exact ⟨name, .field i :: P, .fieldVariants rfl hg rfl hr⟩
  | bot v τ =>
      cases v with
      | none => simp only [varPayloads, List.not_mem_nil] at h
      | some v =>
          simp only [varPayloads] at h
          obtain ⟨name, P, hr⟩ := mem_payloads_read v h
          exact ⟨name, .bot :: P, .bot rfl rfl hr⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem read_varPayloads_subset {v w : Value} {P : PathElems}
    (hr : Read v P w) : varPayloads w ⊆ varPayloads v := by
  intro payload hp
  obtain ⟨name, Q, hq⟩ := mem_payloads_read w hp
  exact read_var_mem_payloads (hr.append hq)

theorem sequence_varPayloads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τs : List BC.Ty}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v') :
    varPayloads v' = varPayloads v := by
  induction τs generalizing Λ v with
  | nil => exact congrArg varPayloads h.symm
  | cons τ τs ih =>
      obtain ⟨w, hs, ht, -, hrest⟩ := h
      exact (ih hrest).trans (subtype_varPayloads hs)

/-- Subtyping cannot manufacture opaque-payload frozenness merely by
freezing the caller context: its payloads are the original literal values. -/
theorem subtype_preserves_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hs : Subtype D Δ Ξ Α Λ v v')
    (hf : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ) :
    ∀ {P name w}, Read v' P (.var name w) → w.Frozen Γ := by
  intro P name w hr
  have hm := read_var_mem_payloads hr
  rw [subtype_varPayloads hs] at hm
  obtain ⟨a, Q, hq⟩ := mem_payloads_read v hm
  exact hf hq

/-- Environment subtyping preserves original-context payload provenance in
every frame, independently of its choices for nonvariable bottom metadata. -/
theorem envSubtype_preserves_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hs : EnvSubtype D Δ Ξ Ω Ω')
    (hf : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ) :
    ∀ p ∈ Ω'.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ := by
  have hp := hs.forall₂
  generalize Ω.bindings = bs at hp hf
  generalize Ω'.bindings = bs' at hp ⊢
  induction hp with
  | nil => intro p hp; simp at hp
  | @cons p p' bs bs' hs ht ih =>
      intro q hq P name w hr
      rcases List.mem_cons.mp hq with rfl | hq
      · exact subtype_preserves_var_frozen hs.2 (hf p (List.mem_cons_self ..)) hr
      · exact ih (fun r hr => hf r (List.mem_cons_of_mem _ hr)) q hq hr

end BorrowCheck.LLBCA.Call

end

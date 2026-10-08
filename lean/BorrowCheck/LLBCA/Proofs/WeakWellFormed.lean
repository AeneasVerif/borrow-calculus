module

public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Static context consistency, weak local views, uniqueness, and compatible
    mutable and reserved loan/borrow links. Cycle containment is a separate boundary invariant. -/
structure Env.WeakWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop where
  declsWf : D.WellFormed
  tyVarsWf : TyVarCtx.WellFormed D Δ Γ
  bindingsWf : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ
  loanUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
    EnvRead Ω π v → EnvRead Ω π' v' →
    v.loanId = some ℓ → v'.loanId = some ℓ → π' = π
  borrowUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
    EnvRead Ω π v → EnvRead Ω π' v' →
    v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π
  mlToMb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α_l₀ α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) →
    ∃ (π_b : Path) (α_b₀ : Lifetime) (α_b : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_c) ∧ BC.Compat D τ_f τ_p
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value},
    EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧ BC.Compat D τ_f τ_p
  cmlToCmb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c) ∧ CompatType D v_c τ_f
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_c : Value},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c) →
    ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧ CompatType D v_c τ_f
  rlRbCompat : ∀ {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId}
      {α_l₀ α_b₀ α_b β_l₀ β_b₀ : Lifetime}
      {α_l β_b β_l : Option Lifetime} {τ_p_l τ_p_b τ_f_l τ_f_b_0 τ_f_b : BC.Value}
      {τ_s_l τ_s_b : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.resLoan res ℓ α_l₀ α_l τ_p_l v_c vis β_l₀ β_l τ_f_l τ_s_l) →
    EnvRead Ω π_b (.resBorrow res_b ℓ α_b₀ α_b τ_p_b τ_s_b β_b₀ β_b τ_f_b_0 τ_f_b) →
    BC.Compat D τ_f_l τ_f_b
  crlCrbCompat : ∀ {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β_l₀ β_b₀ β_l : Lifetime} {β_b : Option Lifetime}
      {τ_f_l τ_f_b_0 τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β_l₀ β_l τ_f_l τ_s_l v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β_b₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) →
    BC.Compat D τ_f_l τ_f_b

theorem Values.WeakWellFormed.get {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {i : Nat} {v : Value}
    (h : Values.WeakWellFormed D Δ vs) (hg : vs[i]? = some v) :
    v.WeakWellFormed D Δ := by
  induction vs generalizing i with
  | nil => simp at hg
  | cons w ws ih =>
      simp only [Values.WeakWellFormed] at h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst v
          exact h.1
      | succ i => exact ih h.2 (by simpa using hg)

theorem Values.WeakWellFormed.mem {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {v : Value} (h : Values.WeakWellFormed D Δ vs) (hv : v ∈ vs) :
    v.WeakWellFormed D Δ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact h.get (List.getElem?_eq_getElem hi)

theorem Value.WeakWellFormed.read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v u : Value} {P : PathElems} (h : v.WeakWellFormed D Δ) (hr : Read v P u) :
    u.WeakWellFormed D Δ := by
  induction hr with
  | ifThenElse he hp hr ih =>
      subst he
      exact ih h.1
  | base hp he => subst he; exact h
  | var he hp hr ih =>
      subst he
      obtain ⟨τ, hl, ht, hc, hw⟩ := h
      exact ih hw
  | derefBox he hp hr ih | fakeMutLoan he hp hr ih | shrLoan he hp hr ih =>
      subst he
      exact ih h
  | derefMutBorrow he hp hr ih =>
      subst he
      exact ih h.2.1
  | deadMutBorrow he hp hr ih | cyclicMutBorrow he hp hr ih =>
      subst he
      exact ih h.2.2.1
  | deadShrBorrow he hp hr ih | bot he hp hr ih =>
      subst he
      exact ih h.2.1
  | virtualMutLoan he hp hr ih =>
      subst he
      exact ih h.1
  | resLoan he hp hr ih | cyclicResLoan he hp hr ih =>
      subst he
      exact ih h.1
  | activatedResLoan he hp hr ih | activatedResBorrow he hp hr ih =>
      subst he
      exact ih h.2.1
  | fieldTuple he hg hp hr ih =>
      subst he
      exact ih (Values.WeakWellFormed.get h hg)
  | fieldAdt he hg hp hr ih =>
      subst he
      exact ih (Values.WeakWellFormed.get h.2.1 hg)

theorem EnvRead.weak_value {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    v.WeakWellFormed D Δ := by
  cases h with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (hw _ hb).read hr

theorem Env.WeakWellFormed.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {v : Value} (h : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v) :
    v.WeakWellFormed D Δ := by
  cases hr with
  | base hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (h.bindingsWf _ hb).read hp

theorem weak_latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ : BC.Value} {ts : List BC.Value} (hτ : τ.WellFormed D Δ.toBC)
    (hs : ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) :
    (latestFuture τ ts).WellFormed D Δ.toBC ∧ BC.Compat D τ (latestFuture τ ts) := by
  induction ts generalizing τ with
  | nil => exact ⟨hτ, .refl rfl⟩
  | cons t ts ih =>
      obtain ⟨hw, hc⟩ := hs t (by simp)
      have ht : ∀ u ∈ ts, u.WellFormed D Δ.toBC ∧ BC.Compat D t u := by
        intro u hu
        obtain ⟨hu', hcu⟩ := hs u (List.mem_cons_of_mem _ hu)
        exact ⟨hu', hc.symm.trans hcu⟩
      obtain ⟨hw', hc'⟩ := ih hw ht
      exact ⟨hw', hc.trans hc'⟩

private theorem weak_compat_view {D : BC.DeclCtx} {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h

mutual

theorem Value.WeakWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.toBC.WellFormed D Δ.toBC := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC]
          | true => simp [Value.toBC]
  | ifThenElse s b v τ =>
      have hw := Value.WeakWellFormed.toBC h.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.WellFormed]
          exact ⟨h.2.2.symm, h.2.1, hw⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Value.WellFormed]
          exact ⟨h.2.2, hw, h.2.1⟩
  | var name v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := h
      simp only [Value.toBC, BC.Value.WellFormed, TyVarCtx.toBC, Set.mem_ofPred_eq,
        TyVarCtx.Contains]
      exact ⟨τ, hl⟩
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.WellFormed]
      intro τ ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      exact Values.WeakWellFormed.toBC h v hv
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := (weak_latestFuture ht hs).1
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simpa only [Value.toBC, BC.Value.WellFormed] using hf
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨hc, hv, ht, hpin, hwpin⟩ := h
      simp only [Value.toBC, BC.Value.WellFormed]
      exact ⟨(weak_compat_view hc).symm, ht, Value.WeakWellFormed.toBC hv⟩
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none =>
          obtain ⟨hc, hp, hcur⟩ := h
          simp only [Value.toBC, BC.Value.WellFormed]
          exact ⟨hc, hp, hcur⟩
      | some v =>
          obtain ⟨hc, hv, hw, hp, hcur⟩ := h
          simp only [Value.toBC, BC.Value.WellFormed]
          exact ⟨hc, hp, hcur⟩
  | cyclicMutBorrow ℓ Α_c α tp tc v =>
      obtain ⟨hc, hv, hw, hp, hcur⟩ := h
      simp only [Value.toBC, BC.Value.WellFormed]
      exact ⟨hc, hp, hcur⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨hv, hc, ht, hs⟩ := h
      simpa only [Value.toBC, BC.Value.WellFormed] using (weak_latestFuture ht hs).1
  | fakeMutLoan α v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.toBC, BC.Value.WellFormed] using Value.WeakWellFormed.toBC h
  | shrLoan vis ℓ α v =>
      simp only [Value.WeakWellFormed] at h
      cases vis with
      | false => simpa only [Value.toBC] using Value.WeakWellFormed.toBC h
      | true => simpa only [Value.toBC, BC.Value.WellFormed] using Value.WeakWellFormed.toBC h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨hc, hτ₀, hτ⟩ := h
      simpa only [Value.toBC, BC.Value.WellFormed] using hτ
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simpa only [Value.WeakWellFormed, Value.toBC, BC.Value.WellFormed] using h
      | some v =>
          obtain ⟨hc, hv, hτ⟩ := h
          simpa only [Value.toBC, BC.Value.WellFormed] using hτ
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f ts =>
      obtain ⟨hc, hcp, hpf, hp, hf, hs⟩ := h
      obtain ⟨hfuture, hfc⟩ := weak_latestFuture hf hs
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true => simpa only [Value.toBC, BC.Value.WellFormed] using hfuture
      | true =>
          simp only [Value.toBC, BC.Value.WellFormed]
          exact ⟨(weak_compat_view hcp).symm, hpf.trans hfc, hp,
            Value.WeakWellFormed.toBC hc, hfuture⟩
  | resBorrow res ℓ α₀ α τ_p ts β₀ β τ_f_0 τ_f =>
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := h
      obtain ⟨hcurrent, hpc⟩ := weak_latestFuture hp hs
      cases res with
      | false =>
          simp only [Value.toBC, BC.Value.WellFormed]
          exact ⟨hpf.symm.trans hpc, hf, hcurrent⟩
      | true =>
          simp only [Value.toBC, BC.Value.WellFormed]
          exact ⟨hpc.symm.trans hpf, hcurrent, hf⟩
  | activatedResLoan α τ_p τ_c β τ_f v_l =>
      simpa only [Value.toBC] using h.1
  | activatedResBorrow α τ_p β τ_f v_b =>
      simpa only [Value.toBC] using h.1
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f ts v_c =>
      obtain ⟨hc, hf, hs⟩ := h
      have hfuture := (weak_latestFuture hf hs).1
      cases vis with
      | false => simpa only [Value.toBC] using hfuture
      | true => simpa only [Value.toBC, BC.Value.WellFormed] using hfuture
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p ts =>
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := h
      obtain ⟨hcurrent, hpc⟩ := weak_latestFuture hp hs
      simp only [Value.toBC, BC.Value.WellFormed]
      exact ⟨hfp.trans hpc, hf, hcurrent⟩
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.toBC, BC.Value.WellFormed] using Value.WeakWellFormed.toBC h
  | adt T tag cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hfields⟩, hvs, hargs⟩ := h
      cases cons with
      | false =>
          cases αs with
          | none => simp at hshape
          | some αs =>
              simp only [Value.toBC, BC.Value.WellFormed]
              exact ⟨⟨Td, hd, (hα αs rfl).symm, ht.symm⟩, hargs⟩
      | true =>
          have hnone := hshape.mp rfl
          subst αs
          simp only [Option.getD_none] at hfields
          obtain ⟨hlen, hcompat⟩ := hfields _ rfl
          simp only [Value.toBC, BC.Value.WellFormed]
          refine ⟨hargs, ⟨Td, hd, ht.symm, hn, ?_, ?_⟩, ?_⟩
          · simpa only [List.length_map] using hlen.symm
          · intro k hk hk'
            have hv : k < vs.length := by simpa only [List.length_map] using hk'
            simpa only [List.getElem_map] using (weak_compat_view (hcompat k hv hk)).symm
          · intro τ hτ
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
            exact Values.WeakWellFormed.toBC hvs v hv
  | bot ov τ =>
      cases ov with
      | none => simpa only [Value.WeakWellFormed, Value.toBC, BC.Value.WellFormed] using h
      | some v =>
          obtain ⟨hc, hv, hτ⟩ := h
          simpa only [Value.toBC, BC.Value.WellFormed] using hτ
termination_by sizeOf v

theorem Values.WeakWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.WeakWellFormed D Δ vs) : ∀ v ∈ vs, v.toBC.WellFormed D Δ.toBC := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.WeakWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.WeakWellFormed.toBC h.1
      · exact Values.WeakWellFormed.toBC h.2 u hu
termination_by sizeOf vs

end

theorem Values.WeakWellFormed.of_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : ∀ v ∈ vs, v.WeakWellFormed D Δ) : Values.WeakWellFormed D Δ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h v (by simp), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem Values.WeakWellFormed.set {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    {i : Nat} {v : Value} (h : Values.WeakWellFormed D Δ vs) (hv : v.WeakWellFormed D Δ) :
    Values.WeakWellFormed D Δ (vs.set i v) := by
  apply Values.WeakWellFormed.of_mem
  intro u hu
  rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · exact h.mem hu
  · exact hv

end BorrowCheck.LLBCA

end

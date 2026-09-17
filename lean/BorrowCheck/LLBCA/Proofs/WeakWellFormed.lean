module

public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Static context consistency, weak local views, and compatible structural
    loan/borrow links. Cycle containment is a separate boundary invariant. -/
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
      (τ_p : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p v_c) ∧ BC.Compat D τ_f τ_p
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p : BC.Value} {v_c : Value},
    EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧ BC.Compat D τ_f τ_p
  cmlToCmb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) →
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧ CompatType D v_c τ_f
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_c : Value},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) →
    ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) ∧ CompatType D v_c τ_f
  /-- Shared borrows may be dangling. When their loan is present, the stored
      projection remains valid and compatible with the initial view. -/
  sbToSl : ∀ {π_b π_l : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
      {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
      {vis : Bool} {β : Option Lifetime} {v_l : Value},
    EnvRead Ω π_b (.shrBorrow ℓ P α₀ τ₀ α τ) →
    EnvRead Ω π_l (.shrLoan vis ℓ β v_l) →
    ∃ (π' : Path) (v' : Value),
      PlaceEval Γ Ω (π_l ++ [PathElem.loan]) v_l P .immut v' π' ∧
      CompatType D v' τ₀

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
  | fieldTuple he hg hp hr ih =>
      subst he
      exact ih (Values.WeakWellFormed.get h hg)
  | fieldAdt he hg hp hr ih =>
      subst he
      exact ih (Values.WeakWellFormed.get h.2.1 hg)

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
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := by
  obtain ⟨μ, hm, hc⟩ := h
  simpa only [hm.toBC_eq] using hc

mutual

theorem Value.WeakWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.toBC.WellFormed D Δ.toBC := by
  cases v with
  | lit lv =>
      cases lv with
      | bool b => simp [Value.toBC, BC.Literal.Val.toType]
      | u32 n => simp [Value.toBC, BC.Literal.Val.toType]
      | i32 n => simp [Value.toBC, BC.Literal.Val.toType]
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
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := (weak_latestFuture ht hs).1
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simpa only [Value.toBC, BC.Value.WellFormed] using hf
  | mutBorrow ℓ α₀ α τ v =>
      obtain ⟨hc, hv, ht⟩ := h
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
  | cyclicMutBorrow ℓ α tp tc v =>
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
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      obtain ⟨hc, hτ₀, hτ⟩ := h
      simpa only [Value.toBC, BC.Value.WellFormed] using hτ
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simpa only [Value.WeakWellFormed, Value.toBC, BC.Value.WellFormed] using h
      | some v =>
          obtain ⟨hc, hv, hτ⟩ := h
          simpa only [Value.toBC, BC.Value.WellFormed] using hτ
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.toBC, BC.Value.WellFormed] using Value.WeakWellFormed.toBC h
  | adt T tag cons αs ts vs =>
      obtain ⟨⟨Td, hd, hα, ht, n, htag, hn, hfields⟩, hvs, hheader⟩ := h
      subst tag
      cases cons with
      | false => simpa only [Value.toBC] using hheader
      | true =>
          obtain ⟨hlen, hcompat⟩ := hfields _ rfl
          simp only [BC.Value.WellFormed] at hheader
          simp only [Value.toBC, BC.Value.WellFormed]
          refine ⟨hheader, ⟨Td, hd, hn, ?_, ?_⟩, ?_⟩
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

mutual

theorem Value.WeakWellFormed.consIndexed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.ConsIndexed := by
  cases v with
  | lit lv | var a v | mutLoan vis ℓ α₀ α τ ts | deadMutBorrow α tp tc ov
  | cyclicMutLoan vis ℓ α τ ts | cyclicMutBorrow ℓ α tp tc v
  | virtualMutLoan α₀ α v τ ts | shrBorrow ℓ P α₀ τ₀ α τ
  | deadShrBorrow α τ ov | bot ov τ =>
      simp only [Value.ConsIndexed]
  | tuple vs =>
      exact Values.WeakWellFormed.consIndexed h
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.ConsIndexed]
      exact Value.WeakWellFormed.consIndexed h.2.1
  | fakeMutLoan α v | shrLoan vis ℓ α v | box v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.ConsIndexed]
      exact Value.WeakWellFormed.consIndexed h
  | adt T tag cons αs ts vs =>
      obtain ⟨⟨Td, hd, ha, ht, n, rfl, hn, hf⟩, hvs, hh⟩ := h
      simp only [Value.ConsIndexed]
      intro hcons
      exact ⟨rfl, Values.WeakWellFormed.consIndexed hvs⟩
termination_by sizeOf v

theorem Values.WeakWellFormed.consIndexed {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.WeakWellFormed D Δ vs) : Values.ConsIndexed vs := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.consIndexed h.1, Values.WeakWellFormed.consIndexed h.2⟩
termination_by sizeOf vs

end

theorem Value.WeakWellFormed.toBC_judgement {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : ToBC v v.toBC :=
  ToBC.total h.consIndexed

end BorrowCheck.LLBCA

end

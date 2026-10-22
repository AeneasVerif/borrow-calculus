module

public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.ToBC
public import BorrowCheck.BC.Proofs.WellFormedCS
public import BorrowCheck.BC.Proofs.Binders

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
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧ CompatType D v_c τ_f
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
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
  | cyclicMutBorrow he hp hr ih =>
      subst he
      exact ih h.2.2.1
  | bot he hp hr ih =>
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
    {τ : BC.Value} {ts : List BC.Value} (hτ : τ.WellFormedL D Δ.toBC)
    (hs : ∀ t ∈ ts, t.WellFormedL D Δ.toBC ∧ BC.Compat D τ t) :
    (latestFuture τ ts).WellFormedL D Δ.toBC ∧ BC.Compat D τ (latestFuture τ ts) := by
  induction ts generalizing τ with
  | nil => exact ⟨hτ, .refl rfl⟩
  | cons t ts ih =>
      obtain ⟨hw, hc⟩ := hs t (by simp)
      have ht : ∀ u ∈ ts, u.WellFormedL D Δ.toBC ∧ BC.Compat D t u := by
        intro u hu
        obtain ⟨hu', hcu⟩ := hs u (List.mem_cons_of_mem _ hu)
        exact ⟨hu', hc.symm.trans hcu⟩
      obtain ⟨hw', hc'⟩ := ih hw ht
      exact ⟨hw', hc.trans hc'⟩

private theorem weak_compat_view {D : BC.DeclCtx} {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h

/-- The lifetimes of an LLBCα value are free, hence locally closed. -/
@[simp] theorem lc_coe (α : Option Lifetime) :
    BC.LftVar.ClosedIn [] (do let a ← α; pure (BC.LftVar.free a)) := by
  cases α with
  | none => trivial
  | some a => trivial

theorem length_coe (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)).length = αs.length := by
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def,
        List.singleton_append, List.length_cons] at ih ⊢
      omega

/-- A list given pointwise as the image of another one. -/
theorem list_eq_map_of_getElem {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) (h : ∀ j (hj : j < xs.length), ys[j] = f xs[j]) :
    ys = xs.map f :=
  List.ext_getElem (by simp [hlen]) (fun j hj _ => by simp [h j (by omega)])

/-- A lifetime which is not dead is live and nonempty. -/
theorem liveNonempty_of_not_dead {Ξ : BC.LftCtx} {α : Option Lifetime}
    (hd : ¬ BC.LftDead Ξ α) : BC.LftLiveNonempty Ξ α := by
  rcases α with _ | γ
  · exact absurd .empty hd
  · show γ ∈ Ξ.live
    by_contra h
    exact hd (.mem h)

/-- The coercion of a list of optional free lifetimes is `LftVar.ofOpt`, pointwise. -/
theorem coeLft_eq_map (αs : List (Option Lifetime)) :
    (do let a ← αs; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) =
      αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

theorem replicate_coe (n : Nat) :
    (do let a ← List.replicate n (none : Option Lifetime); pure (BC.LftVar.ofOpt a)) =
      (List.replicate n none : List (Option BC.LftVar)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.bind_eq_flatMap, List.replicate_succ, List.flatMap_cons, List.pure_def,
        List.singleton_append] at ih ⊢
      rw [ih]
      rfl

mutual

theorem Value.WeakWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.toBC.WellFormedL D Δ.toBC := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC]
          | true => simp [Value.toBC]
  | ifThenElse s b v τ_i_0 τ =>
      have hw := Value.WeakWellFormed.toBC h.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.WellFormedL.ifThenElse_iff]
          exact ⟨h.2.2.1.symm, h.2.1.toL, hw⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Value.WellFormedL.ifThenElse_iff]
          exact ⟨h.2.2.1, hw, h.2.1.toL⟩
  | var name v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedL.var_iff, TyVarCtx.toBC, Set.mem_ofPred_eq,
        TyVarCtx.Contains]
      exact ⟨τ, hl⟩
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.WellFormedL.tuple_iff]
      intro τ ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      exact Values.WeakWellFormed.toBC h v hv
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := (weak_latestFuture ht.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).1
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
          exact hf
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨hc, hv, ht, hpin, hwpin⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
      exact ⟨(weak_compat_view hc).symm, ht.toL, Value.WeakWellFormed.toBC hv⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨hc, hp, hcur, _⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
      exact ⟨hc, hp.toL, hcur.toL⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨hc, hv, hw, hp, hcur, _⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
      exact ⟨hc, hp.toL, hcur.toL⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨hv, hc, ht, hs⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
      exact (weak_latestFuture ht.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).1
  | fakeMutLoan α v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
      exact Value.WeakWellFormed.toBC h
  | shrLoan vis ℓ α v =>
      simp only [Value.WeakWellFormed] at h
      cases vis with
      | false => simpa only [Value.toBC] using Value.WeakWellFormed.toBC h
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.shrLoan_iff]
          exact Value.WeakWellFormed.toBC h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨hc, hτ₀, hτ⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedL.shrBorrow_iff]
      exact hτ.toL
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.toBC, BC.Value.WellFormedL.shrBorrow_iff]
      exact h.1.toL
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f ts =>
      obtain ⟨hc, hcp, hpf, hp, hf, hs⟩ := h
      obtain ⟨hfuture, hfc⟩ := weak_latestFuture hf.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
              exact hfuture
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.resLoan_iff]
          exact ⟨(weak_compat_view hcp).symm, hpf.trans hfc, hp.toL,
            Value.WeakWellFormed.toBC hc, hfuture⟩
  | resBorrow res ℓ α₀ α τ_p ts β₀ β τ_f_0 τ_f =>
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := h
      obtain ⟨hcurrent, hpc⟩ := weak_latestFuture hp.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)
      cases res with
      | false =>
          simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
          exact ⟨hpf.symm.trans hpc, hf.toL, hcurrent⟩
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.resBorrow_iff]
          exact ⟨hpc.symm.trans hpf, hcurrent, hf.toL⟩
  | activatedResLoan α τ_p τ_c β τ_f v_l =>
      simpa only [Value.toBC] using h.1.toL
  | activatedResBorrow α τ_p β τ_f v_b =>
      simpa only [Value.toBC] using h.1.toL
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f ts v_c =>
      obtain ⟨hc, hf, hs⟩ := h
      have hfuture := (weak_latestFuture hf.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).1
      cases vis with
      | false => simpa only [Value.toBC] using hfuture
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
          exact hfuture
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p ts =>
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := h
      obtain ⟨hcurrent, hpc⟩ := weak_latestFuture hp.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)
      simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
      exact ⟨hfp.trans hpc, hf.toL, hcurrent⟩
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.toBC, BC.Value.WellFormedL.box_iff] using Value.WeakWellFormed.toBC h
  | adt T tag cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, ht, -, hn, hfields⟩, hvs, hargs⟩ := h
      cases cons with
      | false =>
          cases αs with
          | none => simp at hshape
          | some αs =>
              simp only [Value.toBC, BC.Value.WellFormedL.adt_iff]
              exact ⟨⟨Td, hd, (hα αs rfl).symm.trans (length_coe αs).symm, ht.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
      | true =>
          have hnone := hshape.mp rfl
          subst αs
          simp only [Option.getD_none] at hfields
          obtain ⟨hlen, hcompat⟩ := hfields _ rfl
          simp only [Value.toBC, BC.Value.WellFormedL.cons_iff]
          refine ⟨fun _x _hx => (hargs _x _hx).toL, ⟨Td, hd, ht.symm, hn, ?_, ?_⟩, ?_⟩
          · simpa only [List.length_map] using hlen.symm
          · intro k hk hk'
            have hv : k < vs.length := by simpa only [List.length_map] using hk'
            simpa only [List.getElem_map] using (weak_compat_view (hcompat k hv hk)).symm
          · intro τ hτ
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
            exact Values.WeakWellFormed.toBC hvs v hv
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.WeakWellFormed] at h
          simpa only [Value.toBC, BC.Value.WellFormedL.bot_iff] using h.toL
      | some v =>
          obtain ⟨hc, hv, hτ⟩ := h
          simpa only [Value.toBC, BC.Value.WellFormedL.bot_iff] using hτ.toL
  | fnPtr f τs τ_fn =>
      simpa only [Value.toBC] using h.2.1.toL
termination_by sizeOf v

theorem Values.WeakWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.WeakWellFormed D Δ vs) : ∀ v ∈ vs, v.toBC.WellFormedL D Δ.toBC := by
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

theorem lftClosed_coe (α : Option Lifetime) :
    BC.LftVar.ClosedIn [] (do let a ← α; pure (BC.LftVar.free a)) := by
  cases α with
  | none => trivial
  | some a => trivial

theorem lftClosed_coes (αs : List (Option Lifetime)) :
    ∀ x ∈ (do let a ← αs; pure (BC.LftVar.ofOpt a)), BC.LftVar.ClosedIn [] x := by
  intro x hx
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_singleton] at hx
  obtain ⟨a, -, rfl⟩ := hx
  cases a with
  | none => trivial
  | some a => trivial

theorem latestFuture_closed {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.Closed) (hs : ∀ τ ∈ τs, τ.Closed) : (latestFuture τ_f τs).Closed := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun t ht => hs t (List.mem_cons_of_mem _ ht))

/-- `latestFuture_closed`, with the closedness of the list as `Values.ClosedIn`;
    used by `lcv_close`. -/
theorem latestFuture_closedIn {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.ClosedIn []) (hs : BC.Values.ClosedIn [] τs) :
    (latestFuture τ_f τs).ClosedIn [] :=
  latestFuture_closed hf (BC.Values.LC_iff.mp hs)

theorem weak_latestFuture_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value} (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC ∧ BC.Compat D τ_f τ) :
    (latestFuture τ_f τs).Closed :=
  latestFuture_closed (hf.closed) (fun τ hτ => (hs τ hτ).1.closed)

private theorem latestFuture_mem' (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

/-- `weak_latestFuture` for closed well-formedness. -/
theorem weak_latestFutureWF {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value} (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC ∧ BC.Compat D τ_f τ) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC ∧ BC.Compat D τ_f (latestFuture τ_f τs) := by
  have h := weak_latestFuture hf.toL (fun τ hτ => ⟨(hs τ hτ).1.toL, (hs τ hτ).2⟩)
  refine ⟨?_, h.2⟩
  rcases List.mem_cons.mp (latestFuture_mem' τ_f τs) with he | hm
  · rw [he]
    exact hf
  · exact (hs _ hm).1

theorem values_closedIn_of_mem {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.Closed) : BC.Values.ClosedIn [] τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩

mutual

/-- The BC type of a weakly well-formed value is closed: its stored views are closed and
    its own lifetimes are free. -/
theorem Value.WeakWellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.toBC.Closed := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
          | true => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
  | ifThenElse s b v τ_i_0 τ =>
      have hw := Value.WeakWellFormed.toBC_closed h.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨h.2.1.closed, hw⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨hw, h.2.1.closed⟩
  | var name v => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
      exact values_closedIn_of_mem (fun τ ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact Values.WeakWellFormed.toBC_closed h v hv)
  | mutLoan vis ℓ α₀ α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := weak_latestFuture_closed ht hs
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => 
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, hf⟩
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := weak_latestFuture_closed ht hs
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => 
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, hf⟩
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨hc, hv, ht, hpin, hwpin⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, ht.closed, Value.WeakWellFormed.toBC_closed hv⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨hc, hp, hcur, _⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hp.closed, hcur.closed⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨hc, hv, hw, hp, hcur, _⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hp.closed, hcur.closed⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨hv, hc, ht, hs⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, weak_latestFuture_closed ht hs⟩
  | fakeMutLoan α v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, Value.WeakWellFormed.toBC_closed h⟩
  | shrLoan vis ℓ α v =>
      simp only [Value.WeakWellFormed] at h
      cases vis with
      | false => simpa only [Value.toBC] using Value.WeakWellFormed.toBC_closed h
      | true => 
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, Value.WeakWellFormed.toBC_closed h⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨hc, hτ₀, hτ⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hτ.closed⟩
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, h.1.closed⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f ts =>
      obtain ⟨hc, hcp, hpf, hp, hf, hs⟩ := h
      have hfuture := weak_latestFuture_closed hf hs
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true => 
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨lftClosed_coe β, hfuture⟩
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, hp.closed, Value.WeakWellFormed.toBC_closed hc,
            lftClosed_coe β, hfuture⟩
  | resBorrow res ℓ α₀ α τ_p ts β₀ β τ_f_0 τ_f =>
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := h
      have hcurrent := weak_latestFuture_closed hp hs
      cases res with
      | false => 
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe β, hf.closed, hcurrent⟩
      | true => 
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨trivial, hcurrent, lftClosed_coe β, hf.closed⟩
  | activatedResLoan α τ_p τ_c β τ_f v_l =>
      simpa only [Value.toBC] using h.1.closed
  | activatedResBorrow α τ_p β τ_f v_b =>
      simpa only [Value.toBC] using h.1.closed
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f ts v_c =>
      obtain ⟨hc, hf, hs⟩ := h
      have hfuture := weak_latestFuture_closed hf hs
      cases vis with
      | false => simpa only [Value.toBC] using hfuture
      | true => 
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨trivial, hfuture⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p ts =>
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe β, hf.closed, weak_latestFuture_closed hp hs⟩
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] using
        Value.WeakWellFormed.toBC_closed h
  | adt T tag cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, ht, -, hn, hfields⟩, hvs, hargs⟩ := h
      cases cons with
      | false =>
          cases αs with
          | none =>
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨fun _ h => (List.not_mem_nil h).elim,
                values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed)⟩
          | some αs =>
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨lftClosed_coes αs,
                values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed)⟩
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          refine ⟨values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed),
            values_closedIn_of_mem ?_⟩
          intro τ hτ
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
          exact Values.WeakWellFormed.toBC_closed hvs v hv
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.WeakWellFormed] at h
          simpa only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] using h.closed
      | some v =>
          obtain ⟨hc, hv, hτ⟩ := h
          simpa only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] using hτ.closed
  | fnPtr f τs τ_fn =>
      simpa only [Value.toBC] using h.2.1.closed
termination_by sizeOf v

theorem Values.WeakWellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.WeakWellFormed D Δ vs) : ∀ v ∈ vs, v.toBC.Closed := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.WeakWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.WeakWellFormed.toBC_closed h.1
      · exact Values.WeakWellFormed.toBC_closed h.2 u hu
termination_by sizeOf vs

end

private theorem weak_latestFutureCS {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value} (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC ∧ BC.Compat D τ_f τ) :
    (latestFuture τ_f τs).WellFormedCS D Δ.toBC :=
  (weak_latestFutureWF hf hs).1.toCS

mutual

/-- The BC type of a weakly well-formed value satisfies the `callable` part of
    well-formedness. -/
theorem Value.WeakWellFormed.toBC_CS {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.toBC.WellFormedCS D Δ.toBC := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC]
          | true => simp [Value.toBC]
  | ifThenElse s b v τ_i_0 τ =>
      have hw := Value.WeakWellFormed.toBC_CS h.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte,
            BC.Value.WellFormedCS.ifThenElse_iff]
          exact ⟨h.2.1.toCS, hw⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Value.WellFormedCS.ifThenElse_iff]
          exact ⟨hw, h.2.1.toCS⟩
  | var name v => simp [Value.toBC]
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.WellFormedCS.tuple_iff]
      intro τ ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      exact values_toBC_CS h v hv
  | mutLoan vis ℓ α₀ α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := weak_latestFutureCS ht hs
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.mutLoan_iff]
          exact hf
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := weak_latestFutureCS ht hs
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.mutLoan_iff]
          exact hf
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨-, hv, ht, -, -⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨ht.toCS, Value.WeakWellFormed.toBC_CS hv⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨-, hp, hcur, -⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨hp.toCS, hcur.toCS⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨-, -, -, hp, hcur, -⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨hp.toCS, hcur.toCS⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨-, -, ht, hs⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedCS.mutLoan_iff]
      exact weak_latestFutureCS ht hs
  | fakeMutLoan α v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.WellFormedCS.mutLoan_iff]
      exact Value.WeakWellFormed.toBC_CS h
  | shrLoan vis ℓ α v =>
      simp only [Value.WeakWellFormed] at h
      cases vis with
      | false => simpa only [Value.toBC] using Value.WeakWellFormed.toBC_CS h
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.shrLoan_iff]
          exact Value.WeakWellFormed.toBC_CS h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨-, -, hτ⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedCS.shrBorrow_iff]
      exact hτ.toCS
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.toBC, BC.Value.WellFormedCS.shrBorrow_iff]
      exact h.1.toCS
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f ts =>
      obtain ⟨hc, -, -, hp, hf, hs⟩ := h
      have hfuture := weak_latestFutureCS hf hs
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC, BC.Value.WellFormedCS.mutLoan_iff]
              exact hfuture
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.resLoan_iff]
          exact ⟨hp.toCS, Value.WeakWellFormed.toBC_CS hc, hfuture⟩
  | resBorrow res ℓ α₀ α τ_p ts β₀ β τ_f_0 τ_f =>
      obtain ⟨-, hp, hf, -, -, hs⟩ := h
      have hcurrent := weak_latestFutureCS hp hs
      cases res with
      | false =>
          simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff]
          exact ⟨hf.toCS, hcurrent⟩
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.resBorrow_iff]
          exact ⟨hcurrent, hf.toCS⟩
  | activatedResLoan α τ_p τ_c β τ_f v_l =>
      simpa only [Value.toBC] using h.1.toCS
  | activatedResBorrow α τ_p β τ_f v_b =>
      simpa only [Value.toBC] using h.1.toCS
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f ts v_c =>
      obtain ⟨-, hf, hs⟩ := h
      have hfuture := weak_latestFutureCS hf hs
      cases vis with
      | false => simpa only [Value.toBC] using hfuture
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.mutLoan_iff]
          exact hfuture
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p ts =>
      obtain ⟨-, hf, -, -, hp, hs⟩ := h
      simp only [Value.toBC, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨hf.toCS, weak_latestFutureCS hp hs⟩
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.toBC, BC.Value.WellFormedCS.box_iff]
      exact Value.WeakWellFormed.toBC_CS h
  | adt T tag cons αs ts vs =>
      obtain ⟨⟨Td, hd, -, -, -, hcall, -, -⟩, hvs, hargs⟩ := h
      cases cons with
      | false =>
          have key : ∀ αs', (BC.Value.adt T αs' ts).WellFormedCS D Δ.toBC := by
            intro αs'
            simp only [BC.Value.WellFormedCS.adt_iff]
            refine ⟨fun T_d hd' => ?_, fun τ hτ => (hargs τ hτ).toCS⟩
            obtain rfl := hd.unique hd'
            exact hcall rfl
          cases αs with
          | none =>
              simp only [Value.toBC]
              exact key _
          | some αs =>
              simp only [Value.toBC]
              exact key _
      | true =>
          simp only [Value.toBC, BC.Value.WellFormedCS.cons_iff]
          refine ⟨fun τ hτ => (hargs τ hτ).toCS, ?_⟩
          intro τ hτ
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
          exact values_toBC_CS hvs v hv
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.WeakWellFormed] at h
          simpa only [Value.toBC, BC.Value.WellFormedCS.bot_iff] using h.toCS
      | some v =>
          obtain ⟨-, -, hτ⟩ := h
          simpa only [Value.toBC, BC.Value.WellFormedCS.bot_iff] using hτ.toCS
  | fnPtr f τs τ_fn =>
      simpa only [Value.toBC] using h.2.1.toCS
termination_by sizeOf v

private theorem values_toBC_CS {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.WeakWellFormed D Δ vs) : ∀ v ∈ vs, v.toBC.WellFormedCS D Δ.toBC := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.WeakWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.WeakWellFormed.toBC_CS h.1
      · exact values_toBC_CS h.2 u hu
termination_by sizeOf vs

end

/-- The BC type of a weakly well-formed value is well formed, closedness included. -/
theorem Value.WeakWellFormed.toBCWF {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : v.toBC.WellFormed D Δ.toBC :=
  BC.Value.WellFormed.iff_closed_L.mpr ⟨h.toBC_closed, h.toBC, h.toBC_CS⟩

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

private theorem compat_mutLoan_inner {D : BC.DeclCtx} {α : Option Lifetime} {τ : BC.Value} :
    BC.Compat D τ (.mutLoan α τ) :=
  .symm (.mutLoan rfl (.refl rfl))

mutual

/-- The shared core of a weakly well-formed value is layout-compatible with its
    BC image. This is the weak counterpart of `Value.sharedCore_toBC`, used to
    re-establish the weak pin conjuncts when a pin is created from a shared core. -/
theorem Value.WeakWellFormed.sharedCore_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : BC.Compat D (v.sharedCore D) v.toBC := by
  cases v with
  | lit q lv =>
      obtain ⟨transparent, lit⟩ := lv
      have hlit : BC.Compat D (.lit (.val lit)) (.lit (Literal.toBC ⟨transparent, lit⟩)) := by
        cases transparent with
        | false => exact .literalValue rfl rfl
        | true => exact .refl rfl
      cases q with
      | none => simpa only [Value.sharedCore, Value.toBC] using hlit
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolic rfl hlit
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact .symbolic rfl (hlit.trans (.symm (.symbolic rfl (.refl rfl))))
  | var name v =>
      simp only [Value.sharedCore, Value.toBC]
      exact .refl rfl
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      have hvs := Values.WeakWellFormed.sharedCore_compat h
      simp only [Value.sharedCore, Value.toBC]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using hvs vs[i] (List.getElem_mem hiv)
  | mutLoan vis ℓ α₀ α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hcore : BC.Compat D (.mutLoan (some α₀) τ) (latestFuture τ ts) :=
        .mutLoan (α := some α₀) rfl (weak_latestFuture ht.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2
      cases vis with
      | false => simpa only [Value.sharedCore, Value.toBC] using hcore
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact hcore.trans (compat_mutLoan_inner (α := some α))
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hcore := (weak_latestFuture ht.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2
      cases vis with
      | false => simpa only [Value.sharedCore, Value.toBC] using hcore
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact hcore.trans compat_mutLoan_inner
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨-, hv, -, hpin, -⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow (α := some α₀) rfl rfl hpin.symm (Value.WeakWellFormed.sharedCore_compat hv)
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨-, -, -, hpin, -, hcur, -⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl hpin.symm hcur
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨-, -, -, -, -, hpin, -, hcur, -⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow rfl rfl hpin.symm hcur
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨hv, hc, ht, hs⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact (Value.WeakWellFormed.sharedCore_compat hv).trans
        (hc.trans ((weak_latestFuture ht.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2.trans (compat_mutLoan_inner (α := some α))))
  | fakeMutLoan α v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.sharedCore, Value.toBC]
      exact (Value.WeakWellFormed.sharedCore_compat h).trans compat_mutLoan_inner
  | shrLoan vis ℓ α v =>
      simp only [Value.WeakWellFormed] at h
      have hv := Value.WeakWellFormed.sharedCore_compat h
      cases vis with
      | false => simpa only [Value.sharedCore, Value.toBC] using hv
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact hv.trans (.symm (.shrLoan rfl (.refl rfl)))
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow (α := some α₀) rfl rfl h.1
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.sharedCore, Value.toBC]
      exact .shrBorrow rfl rfl h.2.1
  | resBorrow res ℓ α₀ α τ_p ts β₀ β τ_f_0 τ_f =>
      obtain ⟨-, hp, -, hfpin, -, hs⟩ := h
      have hcore : BC.Compat D (.resBorrow (some α₀) τ_p (some β₀) τ_f_0)
          (.mutBorrow β τ_f (latestFuture τ_p ts)) :=
        .resBorrow (α := some α₀) (β := some β₀) rfl (.mutBorrow rfl rfl hfpin.symm (weak_latestFuture hp.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2)
      cases res with
      | false => simpa only [Value.sharedCore, Value.toBC] using hcore
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact hcore.trans (.symm (.resBorrow (α := some α) rfl (.refl rfl)))
  | activatedResBorrow α τ_p β τ_f v_b =>
      obtain ⟨-, hv, hc⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact (Value.WeakWellFormed.sharedCore_compat hv).trans
        (hc.trans (.symm (.resBorrow rfl (.refl rfl))))
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p ts =>
      obtain ⟨-, -, hfpin, -, hp, hs⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact .mutBorrow (α := some β₀) rfl rfl hfpin.symm (weak_latestFuture hp.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f ts =>
      obtain ⟨hv, hcp, hpf, -, hf, hs⟩ := h
      have hcore := Value.WeakWellFormed.sharedCore_compat hv
      have hfl := (weak_latestFuture hf.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2
      have hsf : BC.Compat D (v_c.sharedCore D) τ_f := hcore.trans (hcp.trans hpf)
      have hres : BC.Compat D (.resLoan (some α₀) τ_p (v_c.sharedCore D) (some β₀) τ_f)
          (v_c.sharedCore D) :=
        .resLoan (α := some α₀) (β := some β₀) rfl (hcp.symm.trans hcore.symm) hsf (.refl rfl)
      cases res with
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          have htarget : BC.Compat D (.resLoan α τ_p v_c.toBC β (latestFuture τ_f ts))
              v_c.toBC :=
            .resLoan rfl hcp.symm (hcp.trans (hpf.trans hfl)) (.refl rfl)
          exact hres.trans (hcore.trans htarget.symm)
      | false =>
          cases vis with
          | false =>
              simp only [Value.sharedCore, Value.toBC]
              exact hres.trans (hsf.trans hfl)
          | true =>
              simp only [Value.sharedCore, Value.toBC]
              exact hres.trans ((hsf.trans hfl).trans compat_mutLoan_inner)
  | activatedResLoan α τ_p τ_c β τ_f v_l =>
      obtain ⟨hwres, hv, hc⟩ := h
      obtain ⟨hpc, hpf, -⟩ := BC.Value.WellFormedL.resLoan_iff.mp hwres.toL
      have hcf : BC.Compat D τ_c τ_f := hpc.symm.trans hpf
      have htarget : BC.Compat D (.resLoan α τ_p τ_c β τ_f) τ_c := .resLoan rfl hpc hcf (.refl rfl)
      simp only [Value.sharedCore, Value.toBC]
      exact (Value.WeakWellFormed.sharedCore_compat hv).trans
        (hc.trans ((BC.Compat.mutLoan rfl (.refl rfl)).trans (hcf.symm.trans htarget.symm)))
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f ts v_c =>
      obtain ⟨-, hf, hs⟩ := h
      have hcore : BC.Compat D (.mutLoan (some β₀) τ_f) (latestFuture τ_f ts) :=
        .mutLoan (α := some β₀) rfl (weak_latestFuture hf.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2
      cases vis with
      | false => simpa only [Value.sharedCore, Value.toBC] using hcore
      | true =>
          simp only [Value.sharedCore, Value.toBC]
          exact hcore.trans (compat_mutLoan_inner (α := some β))
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.sharedCore, Value.toBC]
      exact .box rfl rfl (Value.WeakWellFormed.sharedCore_compat h)
  | adt T n cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, -, -, hn, hfields⟩, hvs, -⟩ := h
      have hfc := Values.WeakWellFormed.sharedCore_compat hvs
      cases cons with
      | false =>
          cases αs with
          | none => simp at hshape
          | some αs =>
              simp only [Option.getD_some] at hfields
              obtain ⟨hlen, hcompat⟩ := hfields _ rfl
              simp only [Value.sharedCore, Value.toBC]
              refine .consAdt (αs' := αs) rfl (by rw [coeLft_eq_map]) hd (hα αs rfl) rfl (fun _ _ => .refl rfl) hn rfl
                (by simpa only [List.length_map] using hlen) ?_
              intro k hk
              have hk' : k < vs.length := by simpa only [List.length_map] using hk
              simpa only [List.getElem_map] using
                (hfc vs[k] (List.getElem_mem hk')).trans (hcompat k hk' (by omega))
      | true =>
          have hnone := hshape.mp rfl
          subst αs
          simp only [Option.getD_none] at hfields
          obtain ⟨hlen, hcompat⟩ := hfields _ rfl
          simp only [Value.sharedCore, Value.toBC]
          have hcore : BC.Compat D (.cons T n ts (vs.map (Value.sharedCore D)))
              (.adt T (List.replicate Td.lifetimes.length none) ts) := by
            refine .consAdt (αs' := List.replicate Td.lifetimes.length none) rfl
              (by simp [List.map_replicate, BC.LftVar.ofOpt]) hd (by simp) rfl (fun _ _ => .refl rfl) hn rfl
              (by simpa only [List.length_map] using hlen) ?_
            intro k hk
            have hk' : k < vs.length := by simpa only [List.length_map] using hk
            simpa only [List.getElem_map] using
              (hfc vs[k] (List.getElem_mem hk')).trans (hcompat k hk' (by omega))
          have himage : BC.Compat D (.cons T n ts (vs.map Value.toBC))
              (.adt T (List.replicate Td.lifetimes.length none) ts) := by
            refine .consAdt (αs' := List.replicate Td.lifetimes.length none) rfl
              (by simp [List.map_replicate, BC.LftVar.ofOpt]) hd (by simp) rfl (fun _ _ => .refl rfl) hn rfl
              (by simpa only [List.length_map] using hlen) ?_
            intro k hk
            have hk' : k < vs.length := by simpa only [List.length_map] using hk
            simpa only [List.getElem_map, CompatType] using hcompat k hk' (by omega)
          exact hcore.trans himage.symm
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.sharedCore, Value.toBC]
          exact .refl rfl
      | some v =>
          obtain ⟨hc, hv, -⟩ := h
          simp only [Value.sharedCore, Value.toBC]
          exact (Value.WeakWellFormed.sharedCore_compat hv).trans
            (hc.trans (.symm (.bot rfl (.refl rfl))))
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨-, -, f_d, -, -, -, hc₀, -⟩ := h
      simp only [Value.sharedCore, Value.toBC]
      exact hc₀
  | ifThenElse s b v τ_i_0 τ =>
      obtain ⟨hv, -, hc, hic, -⟩ := h
      have hcore := (Value.WeakWellFormed.sharedCore_compat hv).trans hc
      cases b with
      | false =>
          simp only [Value.sharedCore, Value.toBC, Bool.false_eq_true, ↓reduceIte]
          exact (BC.Compat.ifThenElse rfl hic hcore).trans
            (.symm (.ifThenElse rfl (.refl rfl) hc))
      | true =>
          simp only [Value.sharedCore, Value.toBC, ↓reduceIte]
          exact (BC.Compat.ifThenElse rfl hcore hic).trans
            (.symm (.ifThenElse rfl hc (.refl rfl)))
termination_by sizeOf v

theorem Values.WeakWellFormed.sharedCore_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} (h : Values.WeakWellFormed D Δ vs) :
    ∀ v ∈ vs, BC.Compat D (v.sharedCore D) v.toBC := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.WeakWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.WeakWellFormed.sharedCore_compat h.1
      · exact Values.WeakWellFormed.sharedCore_compat h.2 u hu
termination_by sizeOf vs

end

mutual

/-- The shared core of a weakly well-formed value satisfies the `callable` part of
    well-formedness: it is built from pinned views and base futures, which the weak
    invariant records as well formed, and from the shared cores of subvalues. -/
theorem Value.WeakWellFormed.sharedCore_CS {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : (v.sharedCore D).WellFormedCS D Δ.toBC := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.sharedCore]
      | some p => obtain ⟨s, vis⟩ := p; simp [Value.sharedCore]
  | var a w => simp [Value.sharedCore]
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.sharedCore, BC.Value.WellFormedCS.tuple_iff, List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      exact Values.WeakWellFormed.sharedCore_CS h u hu
  | mutLoan vis ℓ α₀ α τ ts =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.mutLoan_iff]
      exact h.1.toCS
  | mutBorrow ℓ α₀ α τp0 τp vc =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨h.2.2.2.2.toCS, Value.WeakWellFormed.sharedCore_CS h.2.1⟩
  | deadMutBorrow α τp0 τp τc0 τc =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨h.2.2.2.2.1.toCS, h.2.2.2.2.2.2.toCS⟩
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.sharedCore]
      exact h.1.toCS
  | cyclicMutBorrow ℓ Α_c α τp0 τp τc0 τc vc =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨h.2.2.2.2.2.2.1.toCS, h.2.2.2.2.2.2.2.2.toCS⟩
  | virtualMutLoan α₀ α w τ ts =>
      simp only [Value.sharedCore]
      exact Value.WeakWellFormed.sharedCore_CS h.1
  | fakeMutLoan α w =>
      simp only [Value.sharedCore]
      exact Value.WeakWellFormed.sharedCore_CS h
  | shrLoan vis ℓ α w =>
      simp only [Value.sharedCore]
      exact Value.WeakWellFormed.sharedCore_CS h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.shrBorrow_iff]
      exact h.2.1.toCS
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.shrBorrow_iff]
      exact h.2.2.toCS
  | resBorrow res ℓ α₀ α τp ts β₀ β τf0 τf =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.resBorrow_iff]
      exact ⟨h.2.1.toCS, h.2.2.2.2.1.toCS⟩
  | activatedResBorrow α τp β τf w =>
      simp only [Value.sharedCore]
      exact Value.WeakWellFormed.sharedCore_CS h.2.1
  | cyclicResBorrow ℓ Α_c β₀ β τf0 τf τp ts =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.mutBorrow_iff]
      exact ⟨h.2.2.2.1.toCS, h.2.2.2.2.1.toCS⟩
  | resLoan res ℓ α₀ α τp vc vis β₀ β τf ts =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.resLoan_iff]
      exact ⟨h.2.2.2.1.toCS, Value.WeakWellFormed.sharedCore_CS h.1, h.2.2.2.2.1.toCS⟩
  | activatedResLoan α τp τc β τf w =>
      simp only [Value.sharedCore]
      exact Value.WeakWellFormed.sharedCore_CS h.2.1
  | cyclicResLoan vis ℓ Α_c β₀ β τf ts vc =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.mutLoan_iff]
      exact h.2.1.toCS
  | box w =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.box_iff]
      exact Value.WeakWellFormed.sharedCore_CS h
  | adt T n cons αs τs υs =>
      simp only [Value.sharedCore, BC.Value.WellFormedCS.cons_iff, List.mem_map]
      refine ⟨fun τ hτ => (h.2.2 τ hτ).toCS, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact Values.WeakWellFormed.sharedCore_CS h.2.1 u hu
  | bot o τ =>
      cases o with
      | none =>
          simp only [Value.sharedCore, BC.Value.WellFormedCS.bot_iff]
          exact h.toCS
      | some w =>
          simp only [Value.sharedCore]
          exact Value.WeakWellFormed.sharedCore_CS h.2.1
  | fnPtr f ts τfn τfn0 =>
      obtain ⟨_, _, _, _, _, _, _, hw0⟩ := h
      simp only [Value.sharedCore]
      exact hw0.toCS
  | ifThenElse s b w τi0 τ =>
      have hc := Value.WeakWellFormed.sharedCore_CS h.1
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, ↓reduceIte,
            BC.Value.WellFormedCS.ifThenElse_iff]
          exact ⟨h.2.2.2.2.toCS, hc⟩
      | true =>
          simp only [Value.sharedCore, ↓reduceIte, BC.Value.WellFormedCS.ifThenElse_iff]
          exact ⟨hc, h.2.2.2.2.toCS⟩
termination_by sizeOf v

theorem Values.WeakWellFormed.sharedCore_CS {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} (h : Values.WeakWellFormed D Δ vs) :
    ∀ v ∈ vs, (v.sharedCore D).WellFormedCS D Δ.toBC := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.WeakWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.WeakWellFormed.sharedCore_CS h.1
      · exact Values.WeakWellFormed.sharedCore_CS h.2 u hu
termination_by sizeOf vs

end

mutual

/-- The shared core of a weakly well-formed value is closed: the pinned views it is
    built from are closed and its own lifetimes are free. -/
theorem Value.WeakWellFormed.sharedCore_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) : (v.sharedCore D).Closed := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.sharedCore, BC.Value.Closed, BC.Value.ClosedIn]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          simp [Value.sharedCore, BC.Value.Closed, BC.Value.ClosedIn]
  | var name v => simp [Value.sharedCore, BC.Value.Closed, BC.Value.ClosedIn]
  | tuple vs =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact values_closedIn_of_mem (fun τ ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact Values.WeakWellFormed.sharedCore_closed h v hv)
  | box v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.sharedCore, BC.Value.Closed, BC.Value.ClosedIn] using
        Value.WeakWellFormed.sharedCore_closed h
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨hc, hv, ht, hpin, hwpin⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, hwpin.closed, Value.WeakWellFormed.sharedCore_closed hv⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨hc, hp, hcur, hpp, hwp₀, hcc, hwc₀⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hwp₀.closed, hwc₀.closed⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨hpc, hvc, hwv, hwp, hwc, hpp, hwp₀, hcc, hwc₀⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hwp₀.closed, hwc₀.closed⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨hc, hτ₀, hτ⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, hτ₀.closed⟩
  | deadShrBorrow α τ₀ τ =>
      obtain ⟨hτ, hc, hτ₀⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hτ₀.closed⟩
  | mutLoan vis ℓ α₀ α τ ts =>
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, h.1.closed⟩
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simpa only [Value.sharedCore] using h.1.closed
  | resBorrow res ℓ α₀ α τ_p ts β₀ β τ_f_0 τ_f =>
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, hp.closed, trivial, hwfpin.closed⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p ts =>
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, hwfpin.closed, hp.closed⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f ts =>
      obtain ⟨hc, hcp, hpf, hp, hf, hs⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, hp.closed, Value.WeakWellFormed.sharedCore_closed hc, trivial, hf.closed⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f ts v_c =>
      obtain ⟨hc, hf, hs⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, hf.closed⟩
  | virtualMutLoan α₀ α v τ ts =>
      simpa only [Value.sharedCore] using Value.WeakWellFormed.sharedCore_closed h.1
  | fakeMutLoan α v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.sharedCore] using Value.WeakWellFormed.sharedCore_closed h
  | shrLoan vis ℓ α v =>
      simp only [Value.WeakWellFormed] at h
      simpa only [Value.sharedCore] using Value.WeakWellFormed.sharedCore_closed h
  | activatedResBorrow α τ_p β τ_f v =>
      simpa only [Value.sharedCore] using Value.WeakWellFormed.sharedCore_closed h.2.1
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simpa only [Value.sharedCore] using Value.WeakWellFormed.sharedCore_closed h.2.1
  | adt T tag cons αs ts vs =>
      obtain ⟨-, hvs, hargs⟩ := h
      simp only [Value.sharedCore]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      refine ⟨values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed),
        values_closedIn_of_mem ?_⟩
      intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact Values.WeakWellFormed.sharedCore_closed hvs v hv
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.WeakWellFormed] at h
          simpa only [Value.sharedCore, BC.Value.Closed, BC.Value.ClosedIn] using h.closed
      | some v =>
          simpa only [Value.sharedCore] using Value.WeakWellFormed.sharedCore_closed h.2.1
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨-, -, -, -, -, -, hw₀⟩ := h
      simpa only [Value.sharedCore] using hw₀.2.closed
  | ifThenElse s b v τ_i_0 τ =>
      obtain ⟨hv, hτ, hc, hic, hwi⟩ := h
      have hcore := Value.WeakWellFormed.sharedCore_closed hv
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, ↓reduceIte]
          dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨hwi.closed, hcore⟩
      | true =>
          simp only [Value.sharedCore, ↓reduceIte]
          dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨hcore, hwi.closed⟩
termination_by sizeOf v

theorem Values.WeakWellFormed.sharedCore_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} (h : Values.WeakWellFormed D Δ vs) :
    ∀ v ∈ vs, (v.sharedCore D).Closed := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.WeakWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.WeakWellFormed.sharedCore_closed h.1
      · exact Values.WeakWellFormed.sharedCore_closed h.2 u hu
termination_by sizeOf vs

end

end BorrowCheck.LLBCA

end

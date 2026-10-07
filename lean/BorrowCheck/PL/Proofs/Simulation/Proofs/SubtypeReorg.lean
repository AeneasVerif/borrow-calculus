module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Operand
public import BorrowCheck.PL.Proofs.Simulation.Proofs.ResBorrow
public import BorrowCheck.LLBC.EvalStatement
public import BorrowCheck.LLBC.Proofs.Lemmas.Subtyping

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Subtyping as reorganizations

An LLBC `Subtype` step only adds fresh shared-loan wrappers (`Reorg-SharedLoan-Fresh`)
and removes shared-loan wrappers (`Reorg-SharedLoan`), possibly below fields, borrows
and boxes. A value at a path of an environment whose other loans are reserved (`Λ`)
is therefore turned into its subtype by a reorganization; the pending roots of a call
are handled through their (virtual) tuple. -/

variable {D : BC.DeclCtx}

/-! ## LLBC writes -/

theorem Write.of_read {u x : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Read u P x) :
    LLBC.Write u P x u := by
  induction h with
  | base hP hx =>
      subst hP hx
      exact .base rfl rfl
  | derefBox hv hP _ ih =>
      subst hv hP
      exact .derefBox rfl rfl rfl ih
  | mutBorrow hv hP _ ih =>
      subst hv hP
      exact .mutBorrow rfl rfl rfl ih
  | shrLoan hv hP _ ih =>
      subst hv hP
      exact .shrLoan rfl rfl rfl ih
  | cyclicMutBorrow hv hP _ ih =>
      subst hv hP
      exact .cyclicMutBorrow rfl rfl rfl ih
  | resLoan hv hP _ ih =>
      subst hv hP
      exact .resLoan rfl rfl rfl ih
  | cyclicResLoan hv hP _ ih =>
      subst hv hP
      exact .cyclicResLoan rfl rfl rfl ih
  | fieldTuple hv hf hP _ ih =>
      subst hv hP
      refine .fieldTuple rfl hf rfl ?_ ih
      obtain ⟨_, hfe⟩ := List.getElem?_eq_some_iff.mp hf
      rw [← hfe, List.set_getElem_self]
  | fieldAdt hv hf hP _ ih =>
      subst hv hP
      refine .fieldAdt rfl hf rfl ?_ ih
      obtain ⟨_, hfe⟩ := List.getElem?_eq_some_iff.mp hf
      rw [← hfe, List.set_getElem_self]

theorem update_of_lookup {Ω : LLBC.Env} {i : Nat} {v : LLBC.Value} (hl : Ω.lookup i = some v) :
    Ω.update i v = Ω := by
  obtain ⟨es⟩ := Ω
  unfold LLBC.Env.lookup at hl
  cases hg : es[i]? with
  | none => simp [hg] at hl
  | some e =>
      cases e with
      | frame => simp [hg] at hl
      | binding b u =>
          simp only [hg, Option.bind_some, Option.some.injEq] at hl
          subst hl
          obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
          simp only [LLBC.Env.update, hg]
          rw [← he, List.set_getElem_self hi]

theorem EnvWrite.self {Ω : LLBC.Env} {ρ : LLBC.Path} {v : LLBC.Value} (h : LLBC.EnvRead Ω ρ v) :
    LLBC.EnvWrite Ω ρ v Ω := by
  cases h with
  | base hl hr => exact .base hl (Write.of_read hr) (update_of_lookup hl).symm

theorem EnvWrite.comp {Ω Ω₁ Ω₂ : LLBC.Env} {ρ : LLBC.Path} {a b : LLBC.Value}
    (h₁ : LLBC.EnvWrite Ω ρ a Ω₁) (h₂ : LLBC.EnvWrite Ω₁ ρ b Ω₂) : LLBC.EnvWrite Ω ρ b Ω₂ := by
  cases h₁ with
  | @base r r₁ hl hw₁ he₁ =>
      subst he₁
      cases h₂ with
      | @base r₁' r₂ hl' hw₂ he₂ =>
          rw [lookup_update_self hl] at hl'
          cases hl'
          subst he₂
          refine .base hl (llbcWrite_twice hw₁ hw₂) ?_
          apply Env.ext_elems
          rw [update_elems, update_elems, update_elems, List.modify_modify_eq]
          congr 1
          funext e
          cases e with
          | binding b u => rfl
          | frame => rfl

theorem Write.split {u w u' : LLBC.Value} {Pi : LLBC.PathElems} (hw : LLBC.Write u Pi w u') :
    ∀ {P Q : LLBC.PathElems} {x : LLBC.Value}, Pi = P ++ Q → LLBC.Read u P x →
      ∃ x', LLBC.Write x Q w x' ∧ LLBC.Write u P x' u' := by
  induction hw with
  | base hPi hu' =>
      intro P Q x he hr
      subst hPi hu'
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      cases read_nil_inv hr
      exact ⟨_, .base rfl rfl, .base rfl rfl⟩
  | derefBox hv hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .derefBox rfl rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨x', hx, hw''⟩ := ih hQ (read_box_inv hr)
          exact ⟨x', hx, .derefBox rfl rfl rfl hw''⟩
  | mutBorrow hv hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .mutBorrow rfl rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨x', hx, hw''⟩ := ih hQ (read_mutBorrow_inv hr)
          exact ⟨x', hx, .mutBorrow rfl rfl rfl hw''⟩
  | shrLoan hv hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .shrLoan rfl rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨x', hx, hw''⟩ := ih hQ (read_shrLoan_inv hr)
          exact ⟨x', hx, .shrLoan rfl rfl rfl hw''⟩
  | cyclicMutBorrow hv hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .cyclicMutBorrow rfl rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨x', hx, hw''⟩ := ih hQ (read_cyclicMutBorrow_inv hr)
          exact ⟨x', hx, .cyclicMutBorrow rfl rfl rfl hw''⟩
  | resLoan hv hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .resLoan rfl rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨x', hx, hw''⟩ := ih hQ (read_resLoan_inv hr)
          exact ⟨x', hx, .resLoan rfl rfl rfl hw''⟩
  | cyclicResLoan hv hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .cyclicResLoan rfl rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨x', hx, hw''⟩ := ih hQ (read_cyclicResLoan_inv hr)
          exact ⟨x', hx, .cyclicResLoan rfl rfl rfl hw''⟩
  | fieldTuple hv hf hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .fieldTuple rfl hf rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨v_f, hf', hr'⟩ := read_tuple_inv hr
          rw [hf] at hf'
          cases hf'
          obtain ⟨x', hx, hw''⟩ := ih hQ hr'
          exact ⟨x', hx, .fieldTuple rfl hf rfl rfl hw''⟩
  | fieldAdt hv hf hPi hv' hw' ih =>
      intro P Q x he hr
      subst hv hPi hv'
      cases P with
      | nil =>
          cases read_nil_inv hr
          rw [List.nil_append] at he
          subst he
          exact ⟨_, .fieldAdt rfl hf rfl rfl hw', .base rfl rfl⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, hQ⟩ := he
          obtain ⟨v_f, hf', hr'⟩ := read_adt_inv hr
          rw [hf] at hf'
          cases hf'
          obtain ⟨x', hx, hw''⟩ := ih hQ hr'
          exact ⟨x', hx, .fieldAdt rfl hf rfl rfl hw''⟩

theorem EnvWrite.deep {Ω Ω' : LLBC.Env} {ρ : LLBC.Path} {Q : LLBC.PathElems} {x w : LLBC.Value}
    (hx : LLBC.EnvRead Ω ρ x) (hw : LLBC.EnvWrite Ω (ρ ++ Q) w Ω') :
    ∃ x', LLBC.Write x Q w x' ∧ LLBC.EnvWrite Ω ρ x' Ω' := by
  cases hx with
  | base hl hr =>
      cases hw with
      | base hl' hw' he =>
          have hl'' : Ω.lookup ρ.pos = _ := hl'
          rw [hl] at hl''
          cases hl''
          obtain ⟨x', hq, hp⟩ := Write.split hw' rfl hr
          exact ⟨x', hq, .base hl hp he⟩

theorem EnvWrite.exists {Ω : LLBC.Env} {ρ : LLBC.Path} {x : LLBC.Value}
    (h : LLBC.EnvRead Ω ρ x) (w : LLBC.Value) : ∃ Ω', LLBC.EnvWrite Ω ρ w Ω' := by
  cases h with
  | base hl hr =>
      obtain ⟨v', hv'⟩ := llbcWrite_exists (w := w) hr
      exact ⟨_, .base hl hv' rfl⟩

theorem write_mb_inv {ℓ : LLBC.LoanId} {v₀ w x' : LLBC.Value}
    (h : LLBC.Write (.mutBorrow ℓ v₀) [.deref] w x') : x' = .mutBorrow ℓ w := by
  cases h with
  | base hP => cases hP
  | mutBorrow hv hP hv' hw =>
      cases hv
      cases hP
      subst hv'
      rw [write_nil_inv hw]
  | derefBox hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

theorem write_box_inv {b : LLBC.BoxId} {v₀ w x' : LLBC.Value}
    (h : LLBC.Write (.box b v₀) [.deref] w x') : x' = .box b w := by
  cases h with
  | base hP => cases hP
  | derefBox hv hP hv' hw =>
      cases hv
      cases hP
      subst hv'
      rw [write_nil_inv hw]
  | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

theorem write_sl_inv {ℓ : LLBC.LoanId} {v₀ w x' : LLBC.Value}
    (h : LLBC.Write (.shrLoan ℓ v₀) [.loan] w x') : x' = .shrLoan ℓ w := by
  cases h with
  | base hP => cases hP
  | shrLoan hv hP hv' hw =>
      cases hv
      cases hP
      subst hv'
      rw [write_nil_inv hw]
  | derefBox hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

theorem write_rl_inv {ℓ : LLBC.LoanId} {τ : BC.Value} {v₀ w x' : LLBC.Value}
    (h : LLBC.Write (.resLoan ℓ v₀ τ) [.loan] w x') : x' = .resLoan ℓ w τ := by
  cases h with
  | base hP => cases hP
  | resLoan hv hP hv' hw =>
      cases hv
      cases hP
      subst hv'
      rw [write_nil_inv hw]
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

theorem write_tuple_inv {ws : List LLBC.Value} {k : Nat} {w x' : LLBC.Value}
    (h : LLBC.Write (.tuple ws) [.field k] w x') : x' = .tuple (ws.set k w) := by
  cases h with
  | base hP => cases hP
  | fieldTuple hv _ hP hv' hw =>
      cases hv
      cases hP
      subst hv'
      rw [write_nil_inv hw]
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | cyclicResLoan hv | fieldAdt hv => cases hv

theorem write_adt_inv {T : String} {c : Nat} {τs : List BC.Value} {ws : List LLBC.Value}
    {k : Nat} {w x' : LLBC.Value}
    (h : LLBC.Write (.adt T c τs ws) [.field k] w x') : x' = .adt T c τs (ws.set k w) := by
  cases h with
  | base hP => cases hP
  | fieldAdt hv _ hP hv' hw =>
      cases hv
      cases hP
      subst hv'
      rw [write_nil_inv hw]
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | cyclicResLoan hv | fieldTuple hv => cases hv

/-! ## Loans after a write -/

theorem mem_values_loans {ℓ : LLBC.LoanId} {vs : List LLBC.Value} :
    ℓ ∈ LLBC.Values.loans vs ↔ ∃ v ∈ vs, ℓ ∈ v.loans := by
  induction vs with
  | nil => simp [LLBC.Values.loans]
  | cons v vs ih => simp [LLBC.Values.loans, ih]

theorem Write.loans_sub {u w u' : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Write u P w u') :
    ∀ ℓ ∈ u'.loans, ℓ ∈ u.loans ∨ ℓ ∈ w.loans := by
  induction h with
  | base _ hu' =>
      subst hu'
      exact fun ℓ hℓ => .inr hℓ
  | derefBox hv _ hv' _ ih =>
      subst hv hv'
      exact fun ℓ hℓ => ih ℓ hℓ
  | mutBorrow hv _ hv' _ ih | shrLoan hv _ hv' _ ih | cyclicMutBorrow hv _ hv' _ ih
  | resLoan hv _ hv' _ ih | cyclicResLoan hv _ hv' _ ih =>
      subst hv hv'
      intro ℓ hℓ
      simp only [LLBC.Value.loans, List.mem_cons] at hℓ ⊢
      rcases hℓ with rfl | hℓ
      · exact .inl (.inl rfl)
      · rcases ih ℓ hℓ with h | h
        · exact .inl (.inr h)
        · exact .inr h
  | fieldTuple hv hf _ hv' _ ih | fieldAdt hv hf _ hv' _ ih =>
      subst hv hv'
      intro ℓ hℓ
      simp only [LLBC.Value.loans, mem_values_loans] at hℓ ⊢
      obtain ⟨x, hx, hℓx⟩ := hℓ
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact .inl ⟨x, hx, hℓx⟩
      · rcases ih ℓ hℓx with h | h
        · exact .inl ⟨_, List.mem_of_getElem? hf, h⟩
        · exact .inr h

theorem mem_env_loans {Ω : LLBC.Env} {ℓ : LLBC.LoanId} :
    ℓ ∈ Ω.loans ↔ ∃ b v, (b, v) ∈ Ω.bindings ∧ ℓ ∈ v.loans := by
  simp [LLBC.Env.loans]

theorem update_bindings {Ω : LLBC.Env} {i : Nat} {v : LLBC.Value} {b : LLBC.Binder}
    {u : LLBC.Value} (h : (b, u) ∈ (Ω.update i v).bindings) : (b, u) ∈ Ω.bindings ∨ u = v := by
  obtain ⟨es⟩ := Ω
  cases hg : es[i]? with
  | none =>
      simp only [LLBC.Env.update, hg] at h
      exact .inl h
  | some e =>
      cases e with
      | frame =>
          simp only [LLBC.Env.update, hg] at h
          exact .inl h
      | binding b' w =>
          simp only [LLBC.Env.update, hg] at h
          simp only [LLBC.Env.bindings, List.mem_filterMap] at h ⊢
          obtain ⟨e, he, hfe⟩ := h
          rcases List.mem_or_eq_of_mem_set he with he | rfl
          · exact .inl ⟨e, he, hfe⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hfe
            exact .inr hfe.2.symm

theorem EnvWrite.loans_sub {Ω Ω' : LLBC.Env} {ρ : LLBC.Path} {w : LLBC.Value}
    (h : LLBC.EnvWrite Ω ρ w Ω') : ∀ ℓ ∈ Ω'.loans, ℓ ∈ Ω.loans ∨ ℓ ∈ w.loans := by
  cases h with
  | base hl hw he =>
      subst he
      intro ℓ hℓ
      obtain ⟨b, u, hm, hℓu⟩ := mem_env_loans.mp hℓ
      rcases update_bindings hm with hm | rfl
      · exact .inl (mem_env_loans.mpr ⟨b, u, hm, hℓu⟩)
      · rcases Write.loans_sub hw ℓ hℓu with h | h
        · obtain ⟨b', hb'⟩ := lookup_mem_bindings hl
          exact .inl (mem_env_loans.mpr ⟨b', _, hb', h⟩)
        · exact .inr h

/-! ## Subtyping at a path -/

theorem mem_split {α : Type} {vs : List α} {k : Nat} (hk : k < vs.length) {x : α}
    (hx : x ∈ vs) : x = vs[k] ∨ x ∈ vs.take k ++ vs.drop (k + 1) := by
  rw [← List.take_append_drop k vs, List.drop_eq_getElem_cons hk] at hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | hx | hx
  · exact .inr (List.mem_append_left _ hx)
  · exact .inl hx
  · exact .inr (List.mem_append_right _ hx)

theorem take_drop_getElem {α : Type} {vs vs' : List α} {k : Nat} (hk : k < vs.length)
    (hlen : vs.length = vs'.length) : (vs'.take k ++ vs.drop k)[k]? = some vs[k] := by
  rw [List.getElem?_append_right (by simp)]
  simp [show k - min k vs'.length = 0 by omega]

theorem take_drop_set {α : Type} {vs vs' : List α} {k : Nat} (hk : k < vs.length)
    (hlen : vs.length = vs'.length) :
    (vs'.take k ++ vs.drop k).set k (vs'[k]'(hlen ▸ hk)) =
      vs'.take (k + 1) ++ vs.drop (k + 1) := by
  rw [List.set_append_right _ _ (by simp)]
  have h0 : k - (vs'.take k).length = 0 := by
    simp only [List.length_take]
    omega
  rw [h0, List.drop_eq_getElem_cons hk, List.set_cons_zero]
  rw [List.take_succ_eq_append_getElem (show k < vs'.length by omega), List.append_assoc]
  rfl

theorem tuple_loans_mem {ws : List LLBC.Value} {ℓ : LLBC.LoanId} :
    ℓ ∈ (LLBC.Value.tuple ws).loans ↔ ∃ v ∈ ws, ℓ ∈ v.loans := by
  simp [LLBC.Value.loans, mem_values_loans]

theorem adt_loans_mem {T : String} {c : Nat} {τs : List BC.Value} {ws : List LLBC.Value}
    {ℓ : LLBC.LoanId} : ℓ ∈ (LLBC.Value.adt T c τs ws).loans ↔ ∃ v ∈ ws, ℓ ∈ v.loans := by
  simp [LLBC.Value.loans, mem_values_loans]

/-- The reserve condition of the `k`-th field of a tuple or ADT being subtyped. -/
theorem fieldReserve {Λ : Finset LLBC.LoanId} {Ω Ω_k : LLBC.Env} {vs vs' : List LLBC.Value}
    {k : Nat} (hk : k < vs.length)
    (hΛ : ∀ ℓ ∈ Ω.loans, ℓ ∈ Λ ∨ ∃ v ∈ vs, ℓ ∈ v.loans)
    (hk' : ∀ ℓ ∈ Ω_k.loans, ℓ ∈ Ω.loans ∨ ∃ v ∈ vs'.take k ++ vs.drop k, ℓ ∈ v.loans) :
    ∀ ℓ ∈ Ω_k.loans,
      ℓ ∈ (Λ ∪ (LLBC.Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
        (LLBC.Value.tuple (vs'.take k)).loanSet ∨ ℓ ∈ vs[k].loans := by
  intro ℓ hℓ
  have hin : ∀ x ∈ vs.take k ++ vs.drop (k + 1), ℓ ∈ x.loans →
      ℓ ∈ (Λ ∪ (LLBC.Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
        (LLBC.Value.tuple (vs'.take k)).loanSet := fun x hx h =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (tuple_loans_mem.mpr ⟨x, hx, h⟩)))
  have hvs : ∀ x ∈ vs, ℓ ∈ x.loans →
      ℓ ∈ (Λ ∪ (LLBC.Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
        (LLBC.Value.tuple (vs'.take k)).loanSet ∨ ℓ ∈ vs[k].loans := by
    intro x hx h
    rcases mem_split hk hx with he | hm
    · exact .inr (he ▸ h)
    · exact .inl (hin x hm h)
  rcases hk' ℓ hℓ with h | ⟨x, hx, hxl⟩
  · rcases hΛ ℓ h with h | ⟨x, hx, hxl⟩
    · exact .inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · exact hvs x hx hxl
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inl (Finset.mem_union_right _
        (List.mem_toFinset.mpr (tuple_loans_mem.mpr ⟨x, hx, hxl⟩)))
    · exact hvs x (List.mem_of_mem_drop hx) hxl

theorem Subtype.reorgAt {Λ : Finset LLBC.LoanId} {v v' : LLBC.Value}
    (h : LLBC.Subtype Λ v v') :
    ∀ {Ω : LLBC.Env} {ρ : LLBC.Path}, LLBC.EnvRead Ω ρ v →
      (∀ ℓ ∈ Ω.loans, ℓ ∈ Λ ∨ ℓ ∈ v.loans) →
      ∃ Ω', LLBC.Reorg D Ω Ω' ∧ LLBC.EnvWrite Ω ρ v' Ω' := by
  induction h with
  | refl hv =>
      intro Ω ρ hr _
      subst hv
      exact ⟨Ω, .refl rfl, EnvWrite.self hr⟩
  | transRule _ _ ih₁ ih₂ =>
      intro Ω ρ hr hΛ
      obtain ⟨Ω₁, hro₁, hw₁⟩ := ih₁ hr hΛ
      obtain ⟨Ω₂, hro₂, hw₂⟩ := ih₂ (EnvWrite.read_self hw₁) (fun ℓ hℓ => by
        rcases EnvWrite.loans_sub hw₁ ℓ hℓ with h | h
        · rcases hΛ ℓ h with h | h
          · exact .inl (Finset.mem_union_left _ h)
          · exact .inl (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
        · exact .inr h)
      exact ⟨Ω₂, .trans hro₁ hro₂, EnvWrite.comp hw₁ hw₂⟩
  | mutBorrow hv hv' _ ih =>
      intro Ω ρ hr hΛ
      subst hv hv'
      obtain ⟨Ω', hro, hw⟩ := ih (hr.append (.mutBorrow rfl rfl (.base rfl rfl))) (fun ℓ hℓ => by
        rcases hΛ ℓ hℓ with h | h
        · exact .inl (Finset.mem_insert_of_mem h)
        · simp only [LLBC.Value.loans, List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl (Finset.mem_insert_self _ _)
          · exact .inr h)
      obtain ⟨x', hx, hw'⟩ := EnvWrite.deep hr hw
      rw [write_mb_inv hx] at hw'
      exact ⟨Ω', hro, hw'⟩
  | box hv hv' _ ih =>
      intro Ω ρ hr hΛ
      subst hv hv'
      obtain ⟨Ω', hro, hw⟩ := ih (hr.append (.derefBox rfl rfl (.base rfl rfl))) hΛ
      obtain ⟨x', hx, hw'⟩ := EnvWrite.deep hr hw
      rw [write_box_inv hx] at hw'
      exact ⟨Ω', hro, hw'⟩
  | shrLoan hv hv' _ ih =>
      intro Ω ρ hr hΛ
      subst hv hv'
      obtain ⟨Ω', hro, hw⟩ := ih (hr.append (.shrLoan rfl rfl (.base rfl rfl))) (fun ℓ hℓ => by
        rcases hΛ ℓ hℓ with h | h
        · exact .inl (Finset.mem_insert_of_mem h)
        · simp only [LLBC.Value.loans, List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl (Finset.mem_insert_self _ _)
          · exact .inr h)
      obtain ⟨x', hx, hw'⟩ := EnvWrite.deep hr hw
      rw [write_sl_inv hx] at hw'
      exact ⟨Ω', hro, hw'⟩
  | resLoan hv hv' _ ih =>
      intro Ω ρ hr hΛ
      subst hv hv'
      obtain ⟨Ω', hro, hw⟩ := ih (hr.append (.resLoan rfl rfl (.base rfl rfl))) (fun ℓ hℓ => by
        rcases hΛ ℓ hℓ with h | h
        · exact .inl (Finset.mem_insert_of_mem h)
        · simp only [LLBC.Value.loans, List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl (Finset.mem_insert_self _ _)
          · exact .inr h)
      obtain ⟨x', hx, hw'⟩ := EnvWrite.deep hr hw
      rw [write_rl_inv hx] at hw'
      exact ⟨Ω', hro, hw'⟩
  | shrLoanLeft hv _ ih =>
      intro Ω ρ hr hΛ
      subst hv
      obtain ⟨Ω₁, hw₁⟩ := EnvWrite.exists hr _
      obtain ⟨Ω₂, hro, hw₂⟩ := ih (EnvWrite.read_self hw₁) (fun ℓ hℓ => by
        rcases EnvWrite.loans_sub hw₁ ℓ hℓ with h | h
        · rcases hΛ ℓ h with h | h
          · exact .inl (Finset.mem_insert_of_mem h)
          · simp only [LLBC.Value.loans, List.mem_cons] at h
            rcases h with rfl | h
            · exact .inl (Finset.mem_insert_self _ _)
            · exact .inr h
        · exact .inr h)
      exact ⟨Ω₂, .trans (.shrLoan hr hw₁) hro, EnvWrite.comp hw₁ hw₂⟩
  | @shrLoanRight Λ₀ v₀ v₁ v'₀ ℓ hv' hnew hsrc hs ih =>
      intro Ω ρ hr hΛ
      subst hv'
      obtain ⟨Ω₁, hro₁, hw₁⟩ := ih hr (fun ℓ' h => (hΛ ℓ' h).imp_left Finset.mem_insert_of_mem)
      have hr₁ := EnvWrite.read_self hw₁
      have hfresh : Ω₁.FreshLoan ℓ := by
        intro hm
        rcases EnvWrite.loans_sub hw₁ ℓ hm with h | h
        · rcases hΛ ℓ h with h | h
          · exact hnew h
          · exact hsrc (List.mem_toFinset.mpr h)
        · exact hsrc (hs.reserved_loan (Finset.mem_insert_self _ _) (List.mem_toFinset.mpr h))
      obtain ⟨Ω₂, hw₂⟩ := EnvWrite.exists hr₁ (.shrLoan ℓ v'₀)
      exact ⟨Ω₂, .trans hro₁ (.shrLoanFresh hr₁ hfresh hw₂), EnvWrite.comp hw₁ hw₂⟩
  | @tuple Λ v v' vs vs' hv hv' hlen _ ih =>
      intro Ω ρ hr hΛ
      subst hv hv'
      have hΛ' : ∀ ℓ ∈ Ω.loans, ℓ ∈ Λ ∨ ∃ x ∈ vs, ℓ ∈ x.loans :=
        fun ℓ hℓ => (hΛ ℓ hℓ).imp_right tuple_loans_mem.mp
      have key : ∀ k (hk : k ≤ vs.length), ∃ Ω_k, LLBC.Reorg D Ω Ω_k ∧
          LLBC.EnvWrite Ω ρ (.tuple (vs'.take k ++ vs.drop k)) Ω_k := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨Ω, .refl rfl, ?_⟩
            simpa using EnvWrite.self hr
        | succ k ihk =>
            intro hk
            obtain ⟨Ω_k, hro, hwk⟩ := ihk (by omega)
            have hrk := EnvWrite.read_self hwk
            have hk' : k < vs.length := by omega
            have hrf : LLBC.EnvRead Ω_k (ρ ++ [LLBC.PathElem.field k]) vs[k] :=
              hrk.append (.fieldTuple rfl (take_drop_getElem hk' hlen) rfl (.base rfl rfl))
            obtain ⟨Ω', hro', hw'⟩ := ih k hk' hrf (fieldReserve hk' hΛ' (fun ℓ hℓ =>
              (EnvWrite.loans_sub hwk ℓ hℓ).imp_right tuple_loans_mem.mp))
            obtain ⟨x', hx, hwx⟩ := EnvWrite.deep hrk hw'
            rw [write_tuple_inv hx, take_drop_set hk' hlen] at hwx
            exact ⟨Ω', .trans hro hro', EnvWrite.comp hwk hwx⟩
      obtain ⟨Ω', hro, hw⟩ := key vs.length le_rfl
      refine ⟨Ω', hro, ?_⟩
      rwa [List.drop_length, List.append_nil, hlen, List.take_length] at hw
  | @adt Λ v v' T c τs vs vs' hv hv' hlen _ ih =>
      intro Ω ρ hr hΛ
      subst hv hv'
      have hΛ' : ∀ ℓ ∈ Ω.loans, ℓ ∈ Λ ∨ ∃ x ∈ vs, ℓ ∈ x.loans :=
        fun ℓ hℓ => (hΛ ℓ hℓ).imp_right adt_loans_mem.mp
      have key : ∀ k (hk : k ≤ vs.length), ∃ Ω_k, LLBC.Reorg D Ω Ω_k ∧
          LLBC.EnvWrite Ω ρ (.adt T c τs (vs'.take k ++ vs.drop k)) Ω_k := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨Ω, .refl rfl, ?_⟩
            simpa using EnvWrite.self hr
        | succ k ihk =>
            intro hk
            obtain ⟨Ω_k, hro, hwk⟩ := ihk (by omega)
            have hrk := EnvWrite.read_self hwk
            have hk' : k < vs.length := by omega
            have hrf : LLBC.EnvRead Ω_k (ρ ++ [LLBC.PathElem.field k]) vs[k] :=
              hrk.append (.fieldAdt rfl (take_drop_getElem hk' hlen) rfl (.base rfl rfl))
            obtain ⟨Ω', hro', hw'⟩ := ih k hk' hrf (fieldReserve hk' hΛ' (fun ℓ hℓ =>
              (EnvWrite.loans_sub hwk ℓ hℓ).imp_right adt_loans_mem.mp))
            obtain ⟨x', hx, hwx⟩ := EnvWrite.deep hrk hw'
            rw [write_adt_inv hx, take_drop_set hk' hlen] at hwx
            exact ⟨Ω', .trans hro hro', EnvWrite.comp hwk hwx⟩
      obtain ⟨Ω', hro, hw⟩ := key vs.length le_rfl
      refine ⟨Ω', hro, ?_⟩
      rwa [List.drop_length, List.append_nil, hlen, List.take_length] at hw

/-! ## Subtyping the pending roots of a call -/

/-- `SL ℓ₁ (… (SL ℓ_n t))`. -/
def wrapSL : List LLBC.LoanId → LLBC.Value → LLBC.Value
  | [], t => t
  | ℓ :: ℓs, t => .shrLoan ℓ (wrapSL ℓs t)

theorem wrapSL_loans {ℓs : List LLBC.LoanId} {t : LLBC.Value} {ℓ : LLBC.LoanId}
    (h : ℓ ∈ t.loans) : ℓ ∈ (wrapSL ℓs t).loans := by
  induction ℓs with
  | nil => exact h
  | cons ℓ' ℓs ih =>
      simp only [wrapSL, LLBC.Value.loans, List.mem_cons]
      exact .inr ih

theorem reverse_set {α : Type} {L : List α} {k : Nat} (hk : k < L.length) (x : α) :
    (L.set k x).reverse = L.reverse.set (L.length - 1 - k) x := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.length_reverse, List.length_set] at hj
  rw [List.getElem_reverse, List.getElem_set, List.getElem_set, List.getElem_reverse]
  simp only [List.length_set]
  by_cases h : k = L.length - 1 - j
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem cons_update_zero {Ω : LLBC.Env} {b : LLBC.Binder} {v w : LLBC.Value} :
    (Ω.cons b v).update 0 w = Ω.cons b w := rfl

theorem cons_update_succ {Ω : LLBC.Env} {b : LLBC.Binder} {v w : LLBC.Value} {i : Nat} :
    (Ω.cons b v).update (i + 1) w = (Ω.update i w).cons b v := by
  obtain ⟨es⟩ := Ω
  cases hg : es[i]? with
  | none => simp [LLBC.Env.update, LLBC.Env.cons, hg]
  | some e =>
      cases e with
      | frame => simp [LLBC.Env.update, LLBC.Env.cons, hg]
      | binding b' u => simp [LLBC.Env.update, LLBC.Env.cons, hg]

theorem consNamedList_update {tmp : String} {Ω : LLBC.Env} :
    ∀ {L : List LLBC.Value} {i : Nat}, i < L.length → ∀ w : LLBC.Value,
      (consNamedList tmp L Ω).update i w = consNamedList tmp (L.set i w) Ω
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | v :: L, 0, _, w => cons_update_zero
  | v :: L, i + 1, hi, w => by
      change ((consNamedList tmp L Ω).cons (.named tmp) v).update (i + 1) w = _
      rw [cons_update_succ, consNamedList_update (Nat.lt_of_succ_lt_succ hi)]
      rfl

theorem consNamedList_loans {tmp : String} {Ω : LLBC.Env} {ℓ : LLBC.LoanId} :
    ∀ {L : List LLBC.Value}, ℓ ∈ (consNamedList tmp L Ω).loans →
      (∃ v ∈ L, ℓ ∈ v.loans) ∨ ℓ ∈ Ω.loans
  | [], h => .inr h
  | v :: L, h => by
      obtain ⟨b, u, hm, hℓu⟩ := mem_env_loans.mp h
      change (b, u) ∈ (LLBC.Env.mk (.binding (.named tmp) v ::
        (consNamedList tmp L Ω).elems)).bindings at hm
      simp only [LLBC.Env.bindings, List.filterMap_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | hm
      · exact .inl ⟨u, List.mem_cons_self .., hℓu⟩
      · rcases consNamedList_loans (L := L) (mem_env_loans.mpr ⟨b, u, hm, hℓu⟩) with
          ⟨x, hx, hxl⟩ | h
        · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hxl⟩
        · exact .inr h

theorem consNamedList_loans_of {tmp : String} {Ω : LLBC.Env} {ℓ : LLBC.LoanId}
    {L : List LLBC.Value} (h : ℓ ∈ Ω.loans) : ℓ ∈ (consNamedList tmp L Ω).loans := by
  obtain ⟨b, u, hm, hℓu⟩ := mem_env_loans.mp h
  exact mem_env_loans.mpr ⟨b, u, consNamedList_bindings L hm, hℓu⟩

theorem consNamedList_read {tmp : String} {Ω : LLBC.Env} {L : List LLBC.Value} {k : Nat}
    (hk : k < L.length) :
    LLBC.EnvRead (consNamedList tmp L.reverse Ω) ⟨L.length - 1 - k, []⟩ L[k] := by
  have hj : L.length - 1 - k < L.reverse.length := by simp; omega
  refine .base ?_ (.base rfl rfl)
  simp only [LLBC.Env.lookup]
  rw [consNamedList_get hj]
  simp only [Option.bind_some, Option.some.injEq]
  rw [List.getElem_reverse]
  congr 1
  omega

variable {tmp : String} {Ω_m : LLBC.Env}

theorem Subtype.reorgPend {Λ : Finset LLBC.LoanId} {v v' : LLBC.Value}
    (h : LLBC.Subtype Λ v v') :
    ∀ {ℓs : List LLBC.LoanId} {ws : List LLBC.Value}, v = wrapSL ℓs (.tuple ws) →
      (∀ ℓ ∈ (consNamedList tmp ws.reverse Ω_m).loans, ℓ ∈ Λ ∨ ℓ ∈ v.loans) →
      ∃ ℓs' ws', v' = wrapSL ℓs' (.tuple ws') ∧ ws'.length = ws.length ∧
        LLBC.Reorg D (consNamedList tmp ws.reverse Ω_m) (consNamedList tmp ws'.reverse Ω_m) := by
  induction h with
  | refl hv =>
      intro ℓs ws hw _
      subst hv
      exact ⟨ℓs, ws, hw, rfl, .refl rfl⟩
  | @transRule Λ₀ v₀ v₁ v₂ _ _ ih₁ ih₂ =>
      intro ℓs ws hw hΛ
      obtain ⟨ℓs₁, ws₁, hw₁, hl₁, hro₁⟩ := ih₁ hw hΛ
      obtain ⟨ℓs₂, ws₂, hw₂, hl₂, hro₂⟩ := ih₂ hw₁ (fun ℓ hℓ => by
        rcases consNamedList_loans hℓ with ⟨x, hx, hxl⟩ | h
        · refine .inr ?_
          rw [hw₁]
          exact wrapSL_loans (tuple_loans_mem.mpr ⟨x, List.mem_reverse.mp hx, hxl⟩)
        · rcases hΛ ℓ (consNamedList_loans_of h) with h | h
          · exact .inl (Finset.mem_union_left _ h)
          · exact .inl (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))
      exact ⟨ℓs₂, ws₂, hw₂, hl₂.trans hl₁, .trans hro₁ hro₂⟩
  | mutBorrow hv =>
      intro ℓs ws hw _
      subst hv
      cases ℓs with
      | nil => cases hw
      | cons _ _ => cases hw
  | box hv =>
      intro ℓs ws hw _
      subst hv
      cases ℓs with
      | nil => cases hw
      | cons _ _ => cases hw
  | resLoan hv =>
      intro ℓs ws hw _
      subst hv
      cases ℓs with
      | nil => cases hw
      | cons _ _ => cases hw
  | adt hv =>
      intro ℓs ws hw _
      subst hv
      cases ℓs with
      | nil => cases hw
      | cons _ _ => cases hw
  | @shrLoan Λ₀ v₀ v₁ x x' ℓ hv hv' _ ih =>
      intro ℓs ws hw hΛ
      subst hv hv'
      cases ℓs with
      | nil => cases hw
      | cons ℓ₀ ℓs =>
          simp only [wrapSL, LLBC.Value.shrLoan.injEq] at hw
          obtain ⟨hℓ, hx⟩ := hw
          subst hℓ
          obtain ⟨ℓs', ws', hw', hl, hro⟩ := ih hx (fun ℓ' hℓ' => by
            rcases hΛ ℓ' hℓ' with h | h
            · exact .inl (Finset.mem_insert_of_mem h)
            · simp only [LLBC.Value.loans, List.mem_cons] at h
              rcases h with rfl | h
              · exact .inl (Finset.mem_insert_self _ _)
              · exact .inr h)
          exact ⟨ℓ :: ℓs', ws', by rw [hw']; rfl, hl, hro⟩
  | @shrLoanLeft Λ₀ v₀ v₁ x ℓ hv _ ih =>
      intro ℓs ws hw hΛ
      subst hv
      cases ℓs with
      | nil => cases hw
      | cons ℓ₀ ℓs =>
          simp only [wrapSL, LLBC.Value.shrLoan.injEq] at hw
          obtain ⟨hℓ, hx⟩ := hw
          subst hℓ
          exact ih hx (fun ℓ' hℓ' => by
            rcases hΛ ℓ' hℓ' with h | h
            · exact .inl (Finset.mem_insert_of_mem h)
            · simp only [LLBC.Value.loans, List.mem_cons] at h
              rcases h with rfl | h
              · exact .inl (Finset.mem_insert_self _ _)
              · exact .inr h)
  | @shrLoanRight Λ₀ v₀ v₁ x' ℓ hv' _ _ _ ih =>
      intro ℓs ws hw hΛ
      subst hv'
      obtain ⟨ℓs', ws', hw', hl, hro⟩ :=
        ih hw (fun ℓ' h => (hΛ ℓ' h).imp_left Finset.mem_insert_of_mem)
      exact ⟨ℓ :: ℓs', ws', by rw [hw']; rfl, hl, hro⟩
  | @tuple Λ₀ v₀ v₁ vs vs' hv hv' hlen hs _ =>
      intro ℓs ws hw hΛ
      subst hv hv'
      cases ℓs with
      | cons _ _ => cases hw
      | nil =>
          simp only [wrapSL, LLBC.Value.tuple.injEq] at hw
          subst hw
          have hΛ' : ∀ ℓ ∈ (consNamedList tmp vs.reverse Ω_m).loans, ℓ ∈ Λ₀ ∨
              ∃ x ∈ vs, ℓ ∈ x.loans :=
            fun ℓ hℓ => (hΛ ℓ hℓ).imp_right tuple_loans_mem.mp
          have key : ∀ k (hk : k ≤ vs.length), LLBC.Reorg D (consNamedList tmp vs.reverse Ω_m)
              (consNamedList tmp (vs'.take k ++ vs.drop k).reverse Ω_m) := by
            intro k
            induction k with
            | zero =>
                intro _
                exact .refl (by simp)
            | succ k ihk =>
                intro hk
                have hro := ihk (by omega)
                have hk' : k < vs.length := by omega
                have hLlen : (vs'.take k ++ vs.drop k).length = vs.length := by
                  simp only [List.length_append, List.length_take, List.length_drop]
                  omega
                have hkL : k < (vs'.take k ++ vs.drop k).length := by omega
                have hget : (vs'.take k ++ vs.drop k)[k] = vs[k] := by
                  have := take_drop_getElem (vs' := vs') hk' hlen
                  rw [List.getElem?_eq_getElem hkL] at this
                  exact Option.some.inj this
                have hrd := consNamedList_read (tmp := tmp) (Ω := Ω_m) hkL
                rw [hget] at hrd
                obtain ⟨Ω', hro', hw'⟩ := Subtype.reorgAt (D := D) (hs k hk') hrd (fieldReserve hk' hΛ' (fun ℓ hℓ => by
                  rcases consNamedList_loans hℓ with ⟨x, hx, hxl⟩ | h
                  · exact .inr ⟨x, List.mem_reverse.mp hx, hxl⟩
                  · exact .inl (consNamedList_loans_of h)))
                cases hw' with
                | base hl hwr he =>
                    have hr' := write_nil_inv hwr
                    subst hr' he
                    rw [consNamedList_update (by simp; omega)] at hro'
                    rw [← reverse_set hkL, take_drop_set hk' hlen] at hro'
                    exact .trans hro hro'
          have := key vs.length le_rfl
          rw [List.drop_length, List.append_nil, hlen, List.take_length] at this
          exact ⟨[], vs', rfl, hlen.symm, this⟩

end BorrowCheck.PL.Sim

end

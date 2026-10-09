module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Skel

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Reading after an LLBC write

A read of the written value is either below the written path (a read of the
new value), above it (the old value with the write applied below), or
disjoint from it (an unchanged read). -/

/-- Neither path is a prefix of the other. -/
def PDisj (P Q : LLBC.PathElems) : Prop := ¬ P <+: Q ∧ ¬ Q <+: P

theorem childPath_inj {v : LLBC.Value} {i j : Nat} {e : LLBC.PathElem}
    (hi : childPath v i = some e) (hj : childPath v j = some e) : i = j := by
  cases v with
  | tuple vs | adt T c τs vs =>
      by_cases hi' : i < vs.length
      · by_cases hj' : j < vs.length
        · simp only [childPath, hi', hj', if_true, Option.some.injEq] at hi hj
          subst hi
          injection hj with h
          exact h.symm
        · simp [childPath, hj'] at hj
      · simp [childPath, hi'] at hi
  | mutBorrow | cyclicMutBorrow | shrLoan | resLoan | cyclicResLoan | box =>
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j => simp [childPath] at hj
      | succ i => simp [childPath] at hi
  | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrBorrow | bot | fnPtr =>
      simp [childPath] at hi

theorem write_nil_inv {v w v' : LLBC.Value} (h : LLBC.Write v [] w v') : v' = w := by
  cases h with
  | base _ hv' => exact hv'
  | derefBox _ hP | mutBorrow _ hP | shrLoan _ hP | cyclicMutBorrow _ hP
  | resLoan _ hP | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP =>
      cases hP

theorem write_cons_inv {v w v' : LLBC.Value} {e : LLBC.PathElem} {R : LLBC.PathElems}
    (h : LLBC.Write v (e :: R) w v') :
    ∃ i, ∃ hi : i < (children v).length, childPath v i = some e ∧
      ∃ c', LLBC.Write ((children v)[i]) R w c' ∧
        children v' = (children v).set i c' ∧ ∀ j, childPath v' j = childPath v j := by
  cases h with
  | base hP => cases hP
  | derefBox hv hP hv' hw =>
      subst hv hv'
      cases hP
      refine ⟨0, by simp [children], rfl, _, hw, rfl, fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  | mutBorrow hv hP hv' hw =>
      subst hv hv'
      cases hP
      refine ⟨0, by simp [children], rfl, _, hw, rfl, fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  | shrLoan hv hP hv' hw =>
      subst hv hv'
      cases hP
      refine ⟨0, by simp [children], rfl, _, hw, rfl, fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  | cyclicMutBorrow hv hP hv' hw =>
      subst hv hv'
      cases hP
      refine ⟨0, by simp [children], rfl, _, hw, rfl, fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  | resLoan hv hP hv' hw =>
      subst hv hv'
      cases hP
      refine ⟨0, by simp [children], rfl, _, hw, rfl, fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  | cyclicResLoan hv hP hv' hw =>
      subst hv hv'
      cases hP
      refine ⟨0, by simp [children], rfl, _, hw, rfl, fun j => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  | fieldTuple hv hf hP hv' hw =>
      subst hv hv'
      cases hP
      obtain ⟨hfl, hvf⟩ := List.getElem?_eq_some_iff.mp hf
      refine ⟨_, hfl, by simp [childPath, hfl], _, ?_, rfl, fun j => ?_⟩
      · simp only [children]
        rw [hvf]
        exact hw
      · simp [childPath]
  | fieldAdt hv hf hP hv' hw =>
      subst hv hv'
      cases hP
      obtain ⟨hfl, hvf⟩ := List.getElem?_eq_some_iff.mp hf
      refine ⟨_, hfl, by simp [childPath, hfl], _, ?_, rfl, fun j => ?_⟩
      · simp only [children]
        rw [hvf]
        exact hw
      · simp [childPath]

theorem getElem_children_eq {v v' : LLBC.Value} {i j : Nat} {c' : LLBC.Value}
    (hch : children v' = (children v).set i c') (hj : j < (children v').length) :
    (children v')[j] = if j = i then c' else (children v)[j]'(by
      simpa [hch] using hj) := by
  have hj' : j < ((children v).set i c').length := hch ▸ hj
  have : (children v')[j] = ((children v).set i c')[j]'hj' := by
    simp only [hch]
  rw [this, List.getElem_set]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- Reading the written value: below the write, above it, or disjoint. -/
theorem Write.read_new {v w v' : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write v P w v') {Q : LLBC.PathElems} {u : LLBC.Value}
    (hr : LLBC.Read v' Q u) :
    (∃ R, Q = P ++ R ∧ LLBC.Read w R u) ∨
      ∃ u₀, LLBC.Read v Q u₀ ∧
        ((∃ R, P = Q ++ R ∧ R ≠ [] ∧ LLBC.Write u₀ R w u) ∨ (u = u₀ ∧ PDisj P Q)) := by
  induction Q generalizing v v' u P with
  | nil =>
      have hu := read_nil_inv hr
      subst hu
      cases P with
      | nil =>
          have hv' := write_nil_inv hw
          subst hv'
          exact Or.inl ⟨[], rfl, .base rfl rfl⟩
      | cons e R =>
          exact Or.inr ⟨v, .base rfl rfl, Or.inl ⟨e :: R, rfl, by simp, hw⟩⟩
  | cons e' Q ih =>
      obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
      cases P with
      | nil =>
          have hv' := write_nil_inv hw
          subst hv'
          exact Or.inl ⟨e' :: Q, rfl, hr⟩
      | cons e R =>
          obtain ⟨i, hi, hci, c', hwc, hch, hcp⟩ := write_cons_inv hw
          have hcj' : childPath v j = some e' := (hcp j).symm.trans hcj
          have hj' : j < (children v).length := by
            have := hch ▸ hj
            simpa using this
          rw [getElem_children_eq hch hj] at hr'
          by_cases hij : j = i
          · subst hij
            simp only [if_true] at hr'
            rw [hci] at hcj'
            injection hcj' with he
            subst he
            rcases ih hwc hr' with ⟨R', hQ, hr''⟩ | ⟨u₀, hu₀, hcase⟩
            · exact Or.inl ⟨R', by simp [hQ], hr''⟩
            · refine Or.inr ⟨u₀, read_cons hi hci hu₀, ?_⟩
              rcases hcase with ⟨R'', hR, hne, hw'⟩ | ⟨hu, hd⟩
              · exact Or.inl ⟨R'', by simp [hR], hne, hw'⟩
              · refine Or.inr ⟨hu, ?_, ?_⟩
                · intro hp
                  exact hd.1 (List.cons_prefix_cons.mp hp).2
                · intro hp
                  exact hd.2 (List.cons_prefix_cons.mp hp).2
          · simp only [hij, if_false] at hr'
            refine Or.inr ⟨u, read_cons hj' hcj' hr', Or.inr ⟨rfl, ?_, ?_⟩⟩
            · intro hp
              have he := (List.cons_prefix_cons.mp hp).1
              subst he
              exact hij (childPath_inj hcj' hci)
            · intro hp
              have he := (List.cons_prefix_cons.mp hp).1
              subst he
              exact hij (childPath_inj hcj' hci)

/-- An old read not below the write survives it: above the write it sees the
    write applied below, otherwise it is unchanged. -/
theorem Write.read_old {v w v' : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write v P w v') {Q : LLBC.PathElems} {u₀ : LLBC.Value}
    (hr : LLBC.Read v Q u₀) (hnp : ¬ P <+: Q) :
    ∃ u, LLBC.Read v' Q u ∧
      ((∃ R, P = Q ++ R ∧ R ≠ [] ∧ LLBC.Write u₀ R w u) ∨ (u = u₀ ∧ PDisj P Q)) := by
  induction Q generalizing v v' u₀ P with
  | nil =>
      have hu := read_nil_inv hr
      subst hu
      cases P with
      | nil => exact absurd (List.nil_prefix) hnp
      | cons e R => exact ⟨v', .base rfl rfl, Or.inl ⟨e :: R, rfl, by simp, hw⟩⟩
  | cons e' Q ih =>
      obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
      cases P with
      | nil => exact absurd (List.nil_prefix) hnp
      | cons e R =>
          obtain ⟨i, hi, hci, c', hwc, hch, hcp⟩ := write_cons_inv hw
          have hlen : (children v').length = (children v).length := by simp [hch]
          have hj' : j < (children v').length := hlen ▸ hj
          have hcj' : childPath v' j = some e' := (hcp j).trans hcj
          have hget := getElem_children_eq hch hj'
          by_cases hij : j = i
          · subst hij
            rw [hci] at hcj
            injection hcj with he
            subst he
            have hnp' : ¬ R <+: Q := fun hp => hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
            obtain ⟨u, hu, hcase⟩ := ih hwc hr' hnp'
            simp only [if_true] at hget
            refine ⟨u, read_cons hj' hcj' (hget ▸ hu), ?_⟩
            rcases hcase with ⟨R'', hR, hne, hw'⟩ | ⟨hu', hd⟩
            · exact Or.inl ⟨R'', by simp [hR], hne, hw'⟩
            · refine Or.inr ⟨hu', ?_, ?_⟩
              · intro hp
                exact hd.1 (List.cons_prefix_cons.mp hp).2
              · intro hp
                exact hd.2 (List.cons_prefix_cons.mp hp).2
          · simp only [hij, if_false] at hget
            refine ⟨u₀, read_cons hj' hcj' (hget ▸ hr'), Or.inr ⟨rfl, ?_, ?_⟩⟩
            · intro hp
              have he := (List.cons_prefix_cons.mp hp).1
              subst he
              exact hij (childPath_inj hcj hci)
            · intro hp
              have he := (List.cons_prefix_cons.mp hp).1
              subst he
              exact hij (childPath_inj hcj hci)

/-! ## Environments -/

theorem lookup_update_ne {Ω : LLBC.Env} {i j : Nat} {v : LLBC.Value} (h : j ≠ i) :
    (Ω.update i v).lookup j = Ω.lookup j := by
  unfold LLBC.Env.update
  cases hg : Ω.elems[i]? with
  | none => rfl
  | some e =>
      cases e with
      | frame => rfl
      | binding b w =>
          simp [LLBC.Env.lookup, List.getElem?_set_ne (Ne.symm h)]

theorem Path.disjoint_of_pos {π ρ : LLBC.Path} (h : ρ.pos ≠ π.pos) : π.Disjoint ρ :=
  ⟨fun hp => h hp.1.symm, fun hp => h hp.1⟩

theorem Path.disjoint_of_projs {π ρ : LLBC.Path} (h : PDisj π.projs ρ.projs) :
    π.Disjoint ρ :=
  ⟨fun hp => h.1 hp.2, fun hp => h.2 hp.2⟩

/-- A read of the written environment, classified as in `Write.read_new`. -/
theorem EnvWrite.read_new {Ω Ω' : LLBC.Env} {π : LLBC.Path} {w : LLBC.Value}
    (hw : LLBC.EnvWrite Ω π w Ω') {ρ : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead Ω' ρ u) :
    (∃ R, ρ = π ++ R ∧ LLBC.Read w R u) ∨
      ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧
        ((∃ R, π = ρ ++ R ∧ R ≠ [] ∧ LLBC.Write u₀ R w u) ∨ (u = u₀ ∧ π.Disjoint ρ)) := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  cases hw with
  | @base r r' hl hwr hΩ' =>
      subst hΩ'
      cases hr with
      | @base x hl' hrx =>
          by_cases hji : j = i
          · subst hji
            rw [lookup_update_self hl] at hl'
            cases hl'
            rcases Write.read_new hwr hrx with ⟨R, hQ, hR⟩ | ⟨u₀, hu₀, hcase⟩
            · exact Or.inl ⟨R, by simp only at hQ; subst hQ; rfl, hR⟩
            · refine Or.inr ⟨u₀, .base hl hu₀, ?_⟩
              rcases hcase with ⟨R, hP, hne, hw'⟩ | ⟨hu, hd⟩
              · exact Or.inl ⟨R, by simp only at hP; subst hP; rfl, hne, hw'⟩
              · exact Or.inr ⟨hu, Path.disjoint_of_projs hd⟩
          · rw [lookup_update_ne hji] at hl'
            exact Or.inr ⟨u, .base hl' hrx, Or.inr ⟨rfl, Path.disjoint_of_pos hji⟩⟩

/-- An old read not below the written path survives the write. -/
theorem EnvWrite.read_old {Ω Ω' : LLBC.Env} {π : LLBC.Path} {w : LLBC.Value}
    (hw : LLBC.EnvWrite Ω π w Ω') {ρ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ u₀) (hnp : ¬ π.IsPrefix ρ) :
    ∃ u, LLBC.EnvRead Ω' ρ u ∧
      ((∃ R, π = ρ ++ R ∧ R ≠ [] ∧ LLBC.Write u₀ R w u) ∨ (u = u₀ ∧ π.Disjoint ρ)) := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  cases hw with
  | @base r r' hl hwr hΩ' =>
      subst hΩ'
      cases hr with
      | @base x hl' hrx =>
          by_cases hji : j = i
          · subst hji
            rw [hl] at hl'
            cases hl'
            have hnp' : ¬ P <+: Q := fun hp => hnp ⟨rfl, hp⟩
            obtain ⟨u, hu, hcase⟩ := Write.read_old hwr hrx hnp'
            refine ⟨u, .base (lookup_update_self hl) hu, ?_⟩
            rcases hcase with ⟨R, hP, hne, hw'⟩ | ⟨hu', hd⟩
            · exact Or.inl ⟨R, by simp only at hP; subst hP; rfl, hne, hw'⟩
            · exact Or.inr ⟨hu', Path.disjoint_of_projs hd⟩
          · refine ⟨u₀, .base ?_ hrx, Or.inr ⟨rfl, Path.disjoint_of_pos hji⟩⟩
            rw [lookup_update_ne hji]
            exact hl'

end BorrowCheck.PL.Sim

end

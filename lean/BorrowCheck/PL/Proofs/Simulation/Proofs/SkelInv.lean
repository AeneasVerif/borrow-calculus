module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Skel

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Skeleton-preserving rewrites preserve the LLBC environment invariant -/

variable {D : BC.DeclCtx} {N J : LLBC.Value → LLBC.Value → Prop}

/-! ## Root recognizers -/

theorem Skel.loan_eq (hns : NodeStep D N) {v v' : LLBC.Value} (h : Skel N NoJump v v') :
    loan v' = loan v := by
  cases h with
  | refl hv => rw [hv]
  | jump hJ => exact hJ.elim
  | node hN => exact hns.loan hN
  | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv'
  | shrLoan hv hv' | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
      subst hv hv'
      rfl

theorem Skel.exclusive_eq (hns : NodeStep D N) {v v' : LLBC.Value} (h : Skel N NoJump v v') :
    exclusive v' = exclusive v := by
  cases h with
  | refl hv => rw [hv]
  | jump hJ => exact hJ.elim
  | node hN => exact hns.exclusive hN
  | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv'
  | shrLoan hv hv' | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
      subst hv hv'
      rfl

theorem Skel.exclusiveLoan_eq (hns : NodeStep D N) {v v' : LLBC.Value} (h : Skel N NoJump v v') :
    exclusiveLoan v' = exclusiveLoan v := by
  cases h with
  | refl hv => rw [hv]
  | jump hJ => exact hJ.elim
  | node hN => exact hns.exclusiveLoan hN
  | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv'
  | shrLoan hv hv' | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
      subst hv hv'
      rfl

theorem current_children {v w : LLBC.Value} {ℓ : LLBC.LoanId}
    (h : current v = some (ℓ, w)) : children v = [w] := by
  cases v with
  | mutBorrow ℓ' w' | cyclicMutBorrow ℓ' τ w' | resLoan ℓ' w' τ | cyclicResLoan ℓ' τ w' =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, hw⟩ := h
      subst hw
      rfl
  | lit | tuple | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrLoan | shrBorrow
  | box | adt | bot | fnPtr =>
      cases h

theorem Skel.current_bwd (hns : NodeStep D N) {v v' w' : LLBC.Value} {ℓ : LLBC.LoanId}
    (h : Skel N NoJump v v') (hc : current v' = some (ℓ, w')) :
    ∃ w, current v = some (ℓ, w) ∧ Skel N NoJump w w' := by
  cases h with
  | refl hv =>
      subst hv
      exact ⟨w', hc, .refl rfl⟩
  | jump hJ => exact hJ.elim
  | node hN hlen hch =>
      have hid := hns.currentId hN
      rw [hc] at hid
      obtain ⟨⟨ℓ₁, w⟩, hcv, hℓ⟩ := Option.map_eq_some_iff.mp hid.symm
      simp only at hℓ
      subst hℓ
      have hcv' := current_children hcv
      have hcw' := current_children hc
      have h0 : 0 < (children v).length := by simp [hcv']
      have hs := hch 0 h0
      simp only [hcv', hcw', List.getElem_cons_zero] at hs
      exact ⟨w, hcv, hs⟩
  | tuple hv hv' | adt hv hv' | shrLoan hv hv' | box hv hv' =>
      subst hv'
      cases hc
  | mutBorrow hv hv' hw | cyclicMutBorrow hv hv' hw | resLoan hv hv' hw
  | cyclicResLoan hv hv' hw =>
      subst hv hv'
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨hℓ, hw'⟩ := hc
      subst hℓ hw'
      exact ⟨_, rfl, hw⟩

/-! ## Layout well-formedness -/

theorem mem_of_forall_getElem {vs vs' : List LLBC.Value} (hlen : vs.length = vs'.length)
    {w' : LLBC.Value} (hw' : w' ∈ vs') :
    ∃ i, ∃ hi : i < vs.length, w' = vs'[i]'(hlen ▸ hi) := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hw'
  exact ⟨i, hlen ▸ hi, he.symm⟩

/-- Layout well-formedness is preserved, given that jump steps preserve layouts
    and produce well-formed values. -/
theorem Skel.layoutWf (hns : NodeStep D N)
    (hjl : ∀ {u u' : LLBC.Value}, J u u' → LayRel D u u')
    (hjw : ∀ {u u' : LLBC.Value}, J u u' → LayoutWf D u') {v v' : LLBC.Value}
    (hwf : LayoutWf D v) (he : Skel N J v v') : LayoutWf D v' := by
  induction hwf generalizing v' with
  | @intro v hlay hchildren hlocal ih =>
      have hlay' : ∃ τ, v'.layout D = some τ := by
        obtain ⟨τ, hτ⟩ := hlay
        obtain ⟨τ', hτ', _⟩ := he.layRel hns hjl τ hτ
        exact ⟨τ', hτ'⟩
      cases he with
      | refl hv =>
          subst hv
          exact .intro hlay hchildren hlocal
      | jump hJ => exact hjw hJ
      | node hN hlen hch =>
          refine .intro hlay' ?_
            (hns.localLayout hN ⟨hlen, fun i hi => (hch i hi).layRel hns hjl⟩ hlocal)
          intro w' hw'
          obtain ⟨i, hi, rfl⟩ := mem_of_forall_getElem hlen hw'
          exact ih _ (List.getElem_mem hi) (hch i hi)
      | tuple hv hv' hlen hall =>
          subst hv hv'
          refine .intro hlay' ?_ trivial
          intro w' hw'
          obtain ⟨i, hi, rfl⟩ := mem_of_forall_getElem hlen hw'
          exact ih _ (List.getElem_mem hi) (hall i hi)
      | adt hv hv' hlen hall =>
          subst hv hv'
          refine .intro hlay' ?_ ?_
          · intro w' hw'
            obtain ⟨i, hi, rfl⟩ := mem_of_forall_getElem hlen hw'
            exact ih _ (List.getElem_mem hi) (hall i hi)
          · obtain ⟨T_d, hT, hτs, hc, αs, hαs, hlenυ, hcompat⟩ := hlocal
            refine ⟨T_d, hT, hτs, hc, αs, hαs, hlen ▸ hlenυ, ?_⟩
            intro i hi hi'
            exact ((hall i (hlen ▸ hi)).layRel hns hjl).compatible (hcompat i (hlen ▸ hi) hi')
      | mutBorrow hv hv' hw =>
          subst hv hv'
          refine .intro hlay' ?_ trivial
          intro w' hw'
          simp only [children, List.mem_singleton] at hw'
          subst hw'
          exact ih _ (by simp [children]) hw
      | cyclicMutBorrow hv hv' hw =>
          subst hv hv'
          refine .intro hlay' ?_ ?_
          · intro w' hw'
            simp only [children, List.mem_singleton] at hw'
            subst hw'
            exact ih _ (by simp [children]) hw
          · obtain ⟨α, τ_p, τ_c, h1, h2, h3⟩ := hlocal
            exact ⟨α, τ_p, τ_c, h1, h2, (hw.layRel hns hjl).compatible h3⟩
      | shrLoan hv hv' hw =>
          subst hv hv'
          refine .intro hlay' ?_ trivial
          intro w' hw'
          simp only [children, List.mem_singleton] at hw'
          subst hw'
          exact ih _ (by simp [children]) hw
      | resLoan hv hv' hw =>
          subst hv hv'
          refine .intro hlay' ?_ ((hw.layRel hns hjl).compatible hlocal)
          intro w' hw'
          simp only [children, List.mem_singleton] at hw'
          subst hw'
          exact ih _ (by simp [children]) hw
      | cyclicResLoan hv hv' hw =>
          subst hv hv'
          refine .intro hlay' ?_ ((hw.layRel hns hjl).compatible hlocal)
          intro w' hw'
          simp only [children, List.mem_singleton] at hw'
          subst hw'
          exact ih _ (by simp [children]) hw
      | box hv hv' hw =>
          subst hv hv'
          refine .intro hlay' ?_ trivial
          intro w' hw'
          simp only [children, List.mem_singleton] at hw'
          subst hw'
          exact ih _ (by simp [children]) hw

/-! ## Environment invariant -/

theorem elemsSkel_bindings_bwd {es es' : List LLBC.EnvElem} (h : List.Forall₂ (ElemSkel N J) es es')
    {b : LLBC.Binder} {v' : LLBC.Value} (hm : (b, v') ∈ (LLBC.Env.mk es').bindings) :
    ∃ v, (b, v) ∈ (LLBC.Env.mk es).bindings ∧ Skel N J v v' := by
  induction h with
  | nil => simp [LLBC.Env.bindings] at hm
  | @cons e e' es es' he _ ih =>
      cases he with
      | frame h1 h2 =>
          subst h1 h2
          have hm' : (b, v') ∈ (LLBC.Env.mk es').bindings := by
            simpa [LLBC.Env.bindings] using hm
          obtain ⟨v, hv, hev⟩ := ih hm'
          exact ⟨v, by simpa [LLBC.Env.bindings] using hv, hev⟩
      | @binding b₀ v₀ v₀' h1 h2 hv =>
          subst h1 h2
          simp only [LLBC.Env.bindings, List.filterMap_cons, List.mem_cons,
            Prod.mk.injEq] at hm
          rcases hm with ⟨hb, hv'⟩ | hm
          · subst hb hv'
            exact ⟨v₀, by simp [LLBC.Env.bindings], hv⟩
          · obtain ⟨v, hmem, hev⟩ := ih (by simpa [LLBC.Env.bindings] using hm)
            refine ⟨v, ?_, hev⟩
            simp only [LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
            exact Or.inr (by simpa [LLBC.Env.bindings] using hmem)

theorem BorrowDep.skel_bwd (hns : NodeStep D N) {Ω Ω' : LLBC.Env}
    (hΩ : EnvSkel N NoJump Ω Ω')
    {ℓ ℓ' : LLBC.LoanId} {k : Nat} (h : BorrowDep Ω' ℓ ℓ' k) : BorrowDep Ω ℓ ℓ' k := by
  induction h with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hread', hb⟩ := hΩ.read_bwd hns.childPath hread
      obtain ⟨v, hcur', hv⟩ := hb.current_bwd hns hcur
      obtain ⟨w, hpath', hw⟩ := hv.read_bwd hns.childPath hpath
      exact .borrow hread' hcur' hpath' ((hw.exclusive_eq hns) ▸ hexcl) hk
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hread', hb⟩ := hΩ.read_bwd hns.childPath hread
      obtain ⟨v, hcur', hv⟩ := hb.current_bwd hns hcur
      obtain ⟨w, hpath', hw⟩ := hv.read_bwd hns.childPath hpath
      exact .loan hread' hcur' hpath' ((hw.exclusiveLoan_eq hns) ▸ hexcl) hk
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

/-! ## Backward root agreement -/

/-- One congruence step at the root, with the children related by `R`. -/
inductive SkelRoot (R : LLBC.Value → LLBC.Value → Prop) : LLBC.Value → LLBC.Value → Prop where
  | refl : ∀ {v v' : LLBC.Value}, v' = v → SkelRoot R v v'
  | tuple : ∀ {v v' : LLBC.Value} {vs vs' : List LLBC.Value},
      v = .tuple vs → v' = .tuple vs' → (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length), R vs[i] vs'[i]) → SkelRoot R v v'
  | adt : ∀ {v v' : LLBC.Value} {T : String} {c : Nat} {τs : List BC.Value}
      {vs vs' : List LLBC.Value},
      v = .adt T c τs vs → v' = .adt T c τs vs' → (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length), R vs[i] vs'[i]) → SkelRoot R v v'
  | mutBorrow : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId},
      v = .mutBorrow ℓ w → v' = .mutBorrow ℓ w' → R w w' → SkelRoot R v v'
  | cyclicMutBorrow : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      v = .cyclicMutBorrow ℓ τ w → v' = .cyclicMutBorrow ℓ τ w' → R w w' → SkelRoot R v v'
  | shrLoan : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId},
      v = .shrLoan ℓ w → v' = .shrLoan ℓ w' → R w w' → SkelRoot R v v'
  | resLoan : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      v = .resLoan ℓ w τ → v' = .resLoan ℓ w' τ → R w w' → SkelRoot R v v'
  | cyclicResLoan : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      v = .cyclicResLoan ℓ τ w → v' = .cyclicResLoan ℓ τ w' → R w w' → SkelRoot R v v'
  | box : ∀ {v v' w w' : LLBC.Value} {b : LLBC.BoxId},
      v = .box b w → v' = .box b w' → R w w' → SkelRoot R v v'

/-- Backward root agreement between an old value `w` and the new value `w'` read
    at the corresponding path: a congruence step, a node step, or a bottom
    replacing a concrete cell. -/
def Agree (D : BC.DeclCtx) (N J : LLBC.Value → LLBC.Value → Prop) (w w' : LLBC.Value) :
    Prop :=
  SkelRoot (Skel N J) w w' ∨ (NodeStep D N ∧ NodeCase N J w w') ∨
    (∃ τ, w' = .bot τ ∧ ConcreteCell w)

theorem Skel.agree (hns : NodeStep D N) {w w' : LLBC.Value} (h : Skel N J w w')
    (hJ : ∀ {u u' : LLBC.Value}, J u u' → ¬ J u u') : Agree D N J w w' := by
  cases h with
  | refl hv => exact Or.inl (.refl hv)
  | jump hj => exact (hJ hj hj).elim
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hns, hN, hlen, hch⟩)
  | tuple hv hv' hlen hch => exact Or.inl (.tuple hv hv' hlen hch)
  | adt hv hv' hlen hch => exact Or.inl (.adt hv hv' hlen hch)
  | mutBorrow hv hv' hw => exact Or.inl (.mutBorrow hv hv' hw)
  | cyclicMutBorrow hv hv' hw => exact Or.inl (.cyclicMutBorrow hv hv' hw)
  | shrLoan hv hv' hw => exact Or.inl (.shrLoan hv hv' hw)
  | resLoan hv hv' hw => exact Or.inl (.resLoan hv hv' hw)
  | cyclicResLoan hv hv' hw => exact Or.inl (.cyclicResLoan hv hv' hw)
  | box hv hv' hw => exact Or.inl (.box hv hv' hw)

theorem Agree.loan {w w' : LLBC.Value} {ℓ : LLBC.LoanId} (h : Agree D N J w w')
    (hl : loan w' = some ℓ) : loan w = some ℓ := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ, hw', _⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact hl
    | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv' | shrLoan hv hv'
    | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
        subst hv hv'
        exact hl
  · rw [hns.loan hN] at hl
    exact hl
  · subst hw'
    cases hl

theorem Agree.exclusive {w w' : LLBC.Value} {ℓ : LLBC.LoanId} (h : Agree D N J w w')
    (hl : exclusive w' = some ℓ) : exclusive w = some ℓ := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ, hw', _⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact hl
    | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv' | shrLoan hv hv'
    | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
        subst hv hv'
        exact hl
  · rw [hns.exclusive hN] at hl
    exact hl
  · subst hw'
    cases hl

theorem Agree.exclusiveLoan {w w' : LLBC.Value} {ℓ : LLBC.LoanId} (h : Agree D N J w w')
    (hl : exclusiveLoan w' = some ℓ) : exclusiveLoan w = some ℓ := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ, hw', _⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact hl
    | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv' | shrLoan hv hv'
    | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
        subst hv hv'
        exact hl
  · rw [hns.exclusiveLoan hN] at hl
    exact hl
  · subst hw'
    cases hl

theorem Agree.current {w w' x' : LLBC.Value} {ℓ : LLBC.LoanId} (h : Agree D N J w w')
    (hc : current w' = some (ℓ, x')) : ∃ x, current w = some (ℓ, x) ∧ Skel N J x x' := by
  rcases h with hr | ⟨hns, hN, hlen, hch⟩ | ⟨τ, hw', _⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact ⟨x', hc, .refl rfl⟩
    | tuple hv hv' | adt hv hv' | shrLoan hv hv' | box hv hv' =>
        subst hv'
        cases hc
    | mutBorrow hv hv' hw | cyclicMutBorrow hv hv' hw | resLoan hv hv' hw
    | cyclicResLoan hv hv' hw =>
        subst hv hv'
        simp only [Sim.current, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨hℓ, hx⟩ := hc
        subst hℓ hx
        exact ⟨_, rfl, hw⟩
  · have hid := hns.currentId hN
    rw [hc] at hid
    obtain ⟨⟨ℓ₁, x⟩, hcv, hℓ⟩ := Option.map_eq_some_iff.mp hid.symm
    simp only at hℓ
    subst hℓ
    have hcv' := current_children hcv
    have hcw' := current_children hc
    have h0 : 0 < (children w).length := by simp [hcv']
    have hs := hch 0 h0
    simp only [hcv', hcw', List.getElem_cons_zero] at hs
    exact ⟨x, hcv, hs⟩
  · subst hw'
    cases hc

theorem Agree.shrBorrow {w : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value}
    (h : Agree D N J w (.shrBorrow ℓ τ)) : w = .shrBorrow ℓ τ := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv => exact hv.symm
    | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
    | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' => cases hv'
  · exact absurd rfl (hns.notShrBorrow hN ℓ τ)
  · cases hw'

theorem Agree.box {w x' : LLBC.Value} {b : LLBC.BoxId} (h : Agree D N J w (.box b x')) :
    ∃ x, w = .box b x ∧ Skel N J x x' := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv => exact ⟨x', hv.symm, .refl rfl⟩
    | box hv hv' hw =>
        cases hv'
        exact ⟨_, hv, hw⟩
    | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
    | resLoan _ hv' | cyclicResLoan _ hv' => cases hv'
  · exact absurd trivial (hns.notPinned hN).2
  · cases hw'

theorem Agree.shrLoan {w x' : LLBC.Value} {ℓ : LLBC.LoanId} (h : Agree D N J w (.shrLoan ℓ x')) :
    ∃ x, w = .shrLoan ℓ x ∧ Skel N J x x' := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv => exact ⟨x', hv.symm, .refl rfl⟩
    | shrLoan hv hv' hw =>
        cases hv'
        exact ⟨_, hv, hw⟩
    | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | resLoan _ hv'
    | cyclicResLoan _ hv' | box _ hv' => cases hv'
  · exact absurd trivial (hns.notPinned hN).2
  · cases hw'

theorem Agree.mutBorrow {w x' : LLBC.Value} {ℓ : LLBC.LoanId} (h : Agree D N J w
    (.mutBorrow ℓ x')) :
    ∃ x, w = .mutBorrow ℓ x ∧ Skel N J x x' := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv => exact ⟨x', hv.symm, .refl rfl⟩
    | mutBorrow hv hv' hw =>
        cases hv'
        exact ⟨_, hv, hw⟩
    | tuple _ hv' | adt _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
    | cyclicResLoan _ hv' | box _ hv' => cases hv'
  · exact absurd trivial (hns.notPinned hN).2
  · cases hw'

theorem Agree.cyclicMutBorrow {w x' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value}
    (h : Agree D N J w (.cyclicMutBorrow ℓ τ x')) :
    ∃ x, w = .cyclicMutBorrow ℓ τ x ∧ Skel N J x x' := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv => exact ⟨x', hv.symm, .refl rfl⟩
    | cyclicMutBorrow hv hv' hw =>
        cases hv'
        exact ⟨_, hv, hw⟩
    | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
    | cyclicResLoan _ hv' | box _ hv' => cases hv'
  · exact absurd trivial (hns.notPinned hN).2
  · cases hw'

theorem Agree.hasField {w w' : LLBC.Value} {i : Nat} (h : Agree D N J w w')
    (hf : HasField w' i) : HasField w i := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact hf
    | tuple hv hv' hlen =>
        subst hv hv'
        rcases hf with ⟨vs', hv', hi⟩ | ⟨T, c, τs, vs', hv', hi⟩
        · cases hv'
          exact Or.inl ⟨_, rfl, hlen ▸ hi⟩
        · cases hv'
    | adt hv hv' hlen =>
        subst hv hv'
        rcases hf with ⟨vs', hv', hi⟩ | ⟨T, c, τs, vs', hv', hi⟩
        · cases hv'
        · cases hv'
          exact Or.inr ⟨_, _, _, _, rfl, hlen ▸ hi⟩
    | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
    | cyclicResLoan _ hv' | box _ hv' =>
        subst hv'
        exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
  · exact absurd hf (hns.hasField hN i).2
  · subst hw'
    exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))

theorem Agree.transparentLoan {w w' : LLBC.Value} (h : Agree D N J w w')
    (ht : TransparentLoan w') : TransparentLoan w := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', hw', _⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact ht
    | shrLoan hv => exact Or.inl ⟨_, _, hv⟩
    | resLoan hv => exact Or.inr (Or.inl ⟨_, _, _, hv⟩)
    | cyclicResLoan hv => exact Or.inr (Or.inr ⟨_, _, _, hv⟩)
    | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | box _ hv' =>
        subst hv'
        exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
  · exact (hns.transparentLoan hN).mp ht
  · subst hw'
    exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem Agree.concreteCell {w w' : LLBC.Value} (h : Agree D N J w w')
    (hc : ConcreteCell w') : ConcreteCell w := by
  rcases h with hr | ⟨hns, hN, _⟩ | ⟨τ', _, hcw⟩
  · cases hr with
    | refl hv =>
        subst hv
        exact hc
    | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | box hv =>
        subst hv
        trivial
    | shrLoan _ hv' | resLoan _ hv' | cyclicResLoan _ hv' =>
        subst hv'
        exact hc.elim
  · exact hns.concrete hN hc
  · exact hcw

/-! ## Environment invariant along a read correspondence -/

/-- The properties of a backward root agreement `A w w'` (old `w`, new `w'`)
    used to transport `EnvInv` and `Separated`. -/
structure AgreeOps (D : BC.DeclCtx) (A : LLBC.Value → LLBC.Value → Prop) : Prop where
  loan : ∀ {w w' : LLBC.Value} {ℓ : LLBC.LoanId}, A w w' → Sim.loan w' = some ℓ →
    Sim.loan w = some ℓ
  exclusive : ∀ {w w' : LLBC.Value} {ℓ : LLBC.LoanId}, A w w' →
    Sim.exclusive w' = some ℓ → Sim.exclusive w = some ℓ
  exclusiveLoan : ∀ {w w' : LLBC.Value} {ℓ : LLBC.LoanId}, A w w' →
    Sim.exclusiveLoan w' = some ℓ → Sim.exclusiveLoan w = some ℓ
  shrBorrow : ∀ {w : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
    A w (.shrBorrow ℓ τ) → w = .shrBorrow ℓ τ
  box : ∀ {w x' : LLBC.Value} {b : LLBC.BoxId}, A w (.box b x') → ∃ x, w = .box b x
  shrLoan : ∀ {x w' : LLBC.Value} {ℓ : LLBC.LoanId}, A (.shrLoan ℓ x) w' →
    Sim.loan w' = some ℓ → ∃ x', w' = .shrLoan ℓ x' ∧ ∀ τ, x.Compatible D τ → x'.Compatible D τ
  concreteCell : ∀ {w w' : LLBC.Value}, A w w' → ConcreteCell w' → ConcreteCell w

theorem Agree.ops (hns : NodeStep D N) (hjl : ∀ {u u' : LLBC.Value}, J u u' → LayRel D u u') :
    AgreeOps D (Agree D N J) where
  loan h hl := h.loan hl
  exclusive h hl := h.exclusive hl
  exclusiveLoan h hl := h.exclusiveLoan hl
  shrBorrow h := h.shrBorrow
  box h := by
    obtain ⟨x, hx, _⟩ := h.box
    exact ⟨x, hx⟩
  shrLoan h hloan := by
    rcases h with hr | ⟨_, hN, _⟩ | ⟨τ', hw', _⟩
    · cases hr with
      | refl hv' =>
          subst hv'
          exact ⟨_, rfl, fun _ hc => hc⟩
      | shrLoan hv hv' hw =>
          cases hv
          exact ⟨_, hv', fun _ hc => (hw.layRel hns hjl).compatible hc⟩
      | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
      | box hv => cases hv
    · exact absurd trivial (hns.notPinned hN).1
    · subst hw'
      cases hloan
  concreteCell h hc := h.concreteCell hc

/-- `EnvInv` along a read correspondence, with acyclicity of the new environment
    proved separately (the correspondence may create new dependencies). -/
theorem EnvInv.corrA {A : LLBC.Value → LLBC.Value → Prop} (hops : AgreeOps D A)
    {Ω Ω' : LLBC.Env} (g : LLBC.Path → LLBC.Path) (hinv : EnvInv D Ω)
    (hwf : ∀ b v', (b, v') ∈ Ω'.bindings → LayoutWf D v')
    (hbwd : ∀ ρ' w', LLBC.EnvRead Ω' ρ' w' → ∃ w, LLBC.EnvRead Ω (g ρ') w ∧ A w w')
    (hinj : ∀ ρ₁ ρ₂ w₁ w₂, LLBC.EnvRead Ω' ρ₁ w₁ → LLBC.EnvRead Ω' ρ₂ w₂ → g ρ₁ = g ρ₂ →
      ρ₁ = ρ₂)
    (hlinkL : ∀ ρ v_l v'_l ρ_b v_b ℓ, LLBC.EnvRead Ω' ρ v'_l → exclusiveLoan v'_l = some ℓ →
      LLBC.EnvRead Ω (g ρ) v_l → A v_l v'_l → LLBC.EnvRead Ω ρ_b v_b →
      Linked D v_l v_b → ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b)
    (hlinkB : ∀ ρ v_b v'_b ρ_l v_l ℓ, LLBC.EnvRead Ω' ρ v'_b → exclusive v'_b = some ℓ →
      LLBC.EnvRead Ω (g ρ) v_b → A v_b v'_b → LLBC.EnvRead Ω ρ_l v_l →
      Linked D v_l v_b → ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b)
    (hacyc : ∀ ℓ k, BorrowDep Ω' ℓ ℓ k → 0 < k) : EnvInv D Ω' where
  layoutWf := hwf
  loanUnique ρ ρ' v v' ℓ hr hr' hl hl' := by
    obtain ⟨w, hw, he⟩ := hbwd _ _ hr
    obtain ⟨w', hw', he'⟩ := hbwd _ _ hr'
    exact hinj _ _ _ _ hr hr'
      (hinv.loanUnique _ _ w w' ℓ hw hw' (hops.loan he hl) (hops.loan he' hl'))
  exclusiveUnique ρ ρ' v v' ℓ hr hr' hl hl' := by
    obtain ⟨w, hw, he⟩ := hbwd _ _ hr
    obtain ⟨w', hw', he'⟩ := hbwd _ _ hr'
    exact hinj _ _ _ _ hr hr'
      (hinv.exclusiveUnique _ _ w w' ℓ hw hw' (hops.exclusive he hl) (hops.exclusive he' hl'))
  exclusiveLoanLinked ρ v_l ℓ hr hl := by
    obtain ⟨w, hw, he⟩ := hbwd _ _ hr
    obtain ⟨ρ', v_b, hb, hlink⟩ :=
      hinv.exclusiveLoanLinked _ w ℓ hw (hops.exclusiveLoan he hl)
    exact hlinkL ρ w v_l ρ' v_b ℓ hr hl hw he hb hlink
  exclusiveLinked ρ v_b ℓ hr hl := by
    obtain ⟨w, hw, he⟩ := hbwd _ _ hr
    obtain ⟨ρ', v_l, hl', hlink⟩ := hinv.exclusiveLinked _ w ℓ hw (hops.exclusive he hl)
    exact hlinkB ρ w v_b ρ' v_l ℓ hr hl hw he hl' hlink
  shrBorrowLoan ρ_b ρ_l ℓ τ v_l hb hl hloan := by
    obtain ⟨w_b, hw_b, he_b⟩ := hbwd _ _ hb
    have hsb := hops.shrBorrow he_b
    subst hsb
    obtain ⟨w_l, hw_l, he_l⟩ := hbwd _ _ hl
    obtain ⟨v, hv, hcompat⟩ :=
      hinv.shrBorrowLoan _ _ ℓ τ w_l hw_b hw_l (hops.loan he_l hloan)
    subst hv
    obtain ⟨x', hx', hc⟩ := hops.shrLoan he_l hloan
    exact ⟨x', hx', hc τ hcompat⟩
  boxUnique ρ ρ' b v w hr hr' := by
    obtain ⟨x, hx, he⟩ := hbwd _ _ hr
    obtain ⟨x', hx', he'⟩ := hbwd _ _ hr'
    obtain ⟨v₀, hv₀⟩ := hops.box he
    obtain ⟨w₀, hw₀⟩ := hops.box he'
    subst hv₀ hw₀
    exact hinj _ _ _ _ hr hr' (hinv.boxUnique _ _ b v₀ w₀ hx hx')
  acyclic := hacyc

/-- `EnvInv` transported along a read correspondence: every new read maps back
    along `g` to an old read with root agreement `A` (`hbwd`), `g` is injective on
    new reads (`hinj`), linked partners have new counterparts (`hlinkL`,
    `hlinkB`) and dependencies map back (`hdep`). -/
theorem EnvInv.corr {A : LLBC.Value → LLBC.Value → Prop} (hops : AgreeOps D A)
    {Ω Ω' : LLBC.Env} (g : LLBC.Path → LLBC.Path) (hinv : EnvInv D Ω)
    (hwf : ∀ b v', (b, v') ∈ Ω'.bindings → LayoutWf D v')
    (hbwd : ∀ ρ' w', LLBC.EnvRead Ω' ρ' w' → ∃ w, LLBC.EnvRead Ω (g ρ') w ∧ A w w')
    (hinj : ∀ ρ₁ ρ₂ w₁ w₂, LLBC.EnvRead Ω' ρ₁ w₁ → LLBC.EnvRead Ω' ρ₂ w₂ → g ρ₁ = g ρ₂ →
      ρ₁ = ρ₂)
    (hlinkL : ∀ ρ v_l v'_l ρ_b v_b ℓ, LLBC.EnvRead Ω' ρ v'_l → exclusiveLoan v'_l = some ℓ →
      LLBC.EnvRead Ω (g ρ) v_l → A v_l v'_l → LLBC.EnvRead Ω ρ_b v_b →
      Linked D v_l v_b → ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b)
    (hlinkB : ∀ ρ v_b v'_b ρ_l v_l ℓ, LLBC.EnvRead Ω' ρ v'_b → exclusive v'_b = some ℓ →
      LLBC.EnvRead Ω (g ρ) v_b → A v_b v'_b → LLBC.EnvRead Ω ρ_l v_l →
      Linked D v_l v_b → ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b)
    (hdep : ∀ ℓ ℓ' k, BorrowDep Ω' ℓ ℓ' k → BorrowDep Ω ℓ ℓ' k) : EnvInv D Ω' :=
  EnvInv.corrA hops g hinv hwf hbwd hinj hlinkL hlinkB
    (fun ℓ k h => hinv.acyclic ℓ k (hdep ℓ ℓ k h))

/-- `EnvInv` is preserved by a skeleton-preserving rewrite. `Side` is a property
    of every value read in the new environment, used by the `Linked`
    obligation. -/
theorem EnvInv.skel (hns : NodeStep D N) {Ω Ω' : LLBC.Env} (Side : LLBC.Value → Prop)
    (hinv : EnvInv D Ω) (hΩ : EnvSkel N NoJump Ω Ω')
    (hside : ∀ ρ v, LLBC.EnvRead Ω' ρ v → Side v)
    (hlinked : ∀ {v_l v'_l v_b v'_b : LLBC.Value}, Skel N NoJump v_l v'_l →
      Skel N NoJump v_b v'_b → Side v'_l → Side v'_b → Linked D v_l v_b →
      Linked D v'_l v'_b) :
    EnvInv D Ω' := by
  have hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i :=
    hns.childPath
  have hJ : ∀ {u u' : LLBC.Value}, NoJump u u' → ¬ NoJump u u' := fun h => h.elim
  refine EnvInv.corr (Agree.ops hns (fun h => (h : False).elim)) id hinv ?_ ?_ ?_ ?_ ?_
    (fun _ _ _ h => BorrowDep.skel_bwd hns hΩ h)
  · intro b v' hm
    obtain ⟨v, hv, he⟩ := elemsSkel_bindings_bwd hΩ hm
    exact he.layoutWf hns (fun h => (h : False).elim) (fun h => (h : False).elim)
      (hinv.layoutWf b v hv)
  · intro ρ' w' hr
    obtain ⟨w, hw, he⟩ := hΩ.read_bwd hcp hr
    exact ⟨w, hw, he.agree hns hJ⟩
  · intro ρ₁ ρ₂ _ _ _ _ h
    exact h
  · intro ρ v_l v'_l ρ_b v_b _ hr _ hw _ hb hlink
    obtain ⟨w', hw', he⟩ := hΩ.read_fwd hcp hw
    cases LLBC.EnvRead.deterministic hw' hr
    obtain ⟨v'_b, hb', heb⟩ := hΩ.read_fwd hcp hb
    exact ⟨ρ_b, v'_b, hb', hlinked he heb (hside _ _ hr) (hside _ _ hb') hlink⟩
  · intro ρ v_b v'_b ρ_l v_l _ hr _ hw _ hl hlink
    obtain ⟨w', hw', he⟩ := hΩ.read_fwd hcp hw
    cases LLBC.EnvRead.deterministic hw' hr
    obtain ⟨v'_l, hl', hel⟩ := hΩ.read_fwd hcp hl
    exact ⟨ρ_l, v'_l, hl', hlinked hel he (hside _ _ hl') (hside _ _ hr) hlink⟩

end BorrowCheck.PL.Sim

end

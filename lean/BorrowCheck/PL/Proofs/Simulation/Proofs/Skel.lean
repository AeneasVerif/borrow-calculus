module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Place

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Skeleton-preserving value rewrites

`Skel N J v v'`: `v'` is obtained from `v` by rewriting some nodes with the
node-level step `N`, while every other node is kept. A step `N u u'` keeps the
immediate children positionally (they are again related by `Skel N J`) and the
physical path element leading to each child. Consequently both values have the
same physical paths, and every read of one is matched by a read of the other
at the same path. The obligations that `N` must discharge are collected in
`NodeStep`. -/

/-! ## Children and their path elements -/

/-- The path element leading from `v` to its `i`-th child (see `children`). -/
def childPath : LLBC.Value → Nat → Option LLBC.PathElem
  | .tuple vs, i | .adt _ _ _ vs, i => if i < vs.length then some (.field i) else none
  | .mutBorrow _ _, 0 | .box _ _, 0 => some .deref
  | .cyclicMutBorrow _ _ _, 0 => some .cycle
  | .shrLoan _ _, 0 | .resLoan _ _ _, 0 | .cyclicResLoan _ _ _, 0 => some .loan
  | _, _ => none

theorem read_nil_inv {v x : LLBC.Value} (h : LLBC.Read v [] x) : x = v := by
  cases h with
  | base _ hx => exact hx
  | derefBox _ hP | mutBorrow _ hP | shrLoan _ hP | cyclicMutBorrow _ hP
  | resLoan _ hP | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP =>
      cases hP

theorem read_cons_inv {v x : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems}
    (h : LLBC.Read v (e :: Q) x) :
    ∃ i, ∃ hi : i < (children v).length, childPath v i = some e ∧
      LLBC.Read ((children v)[i]) Q x := by
  cases h with
  | base hP => cases hP
  | derefBox hv hP hr =>
      subst hv
      cases hP
      exact ⟨0, by simp [children], rfl, hr⟩
  | mutBorrow hv hP hr =>
      subst hv
      cases hP
      exact ⟨0, by simp [children], rfl, hr⟩
  | shrLoan hv hP hr =>
      subst hv
      cases hP
      exact ⟨0, by simp [children], rfl, hr⟩
  | cyclicMutBorrow hv hP hr =>
      subst hv
      cases hP
      exact ⟨0, by simp [children], rfl, hr⟩
  | resLoan hv hP hr =>
      subst hv
      cases hP
      exact ⟨0, by simp [children], rfl, hr⟩
  | cyclicResLoan hv hP hr =>
      subst hv
      cases hP
      exact ⟨0, by simp [children], rfl, hr⟩
  | fieldTuple hv hf hP hr =>
      subst hv
      cases hP
      obtain ⟨hfl, hvf⟩ := List.getElem?_eq_some_iff.mp hf
      refine ⟨_, hfl, by simp [childPath, hfl], ?_⟩
      simp only [children]
      rw [hvf]
      exact hr
  | fieldAdt hv hf hP hr =>
      subst hv
      cases hP
      obtain ⟨hfl, hvf⟩ := List.getElem?_eq_some_iff.mp hf
      refine ⟨_, hfl, by simp [childPath, hfl], ?_⟩
      simp only [children]
      rw [hvf]
      exact hr

theorem read_cons {v x : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems} {i : Nat}
    (hi : i < (children v).length) (hc : childPath v i = some e)
    (hr : LLBC.Read ((children v)[i]) Q x) : LLBC.Read v (e :: Q) x := by
  cases v with
  | tuple vs =>
      simp only [children] at hi hr
      simp only [childPath, hi, if_true, Option.some.injEq] at hc
      subst hc
      exact .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr
  | adt T c τs vs =>
      simp only [children] at hi hr
      simp only [childPath, hi, if_true, Option.some.injEq] at hc
      subst hc
      exact .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr
  | mutBorrow ℓ w =>
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact .mutBorrow rfl rfl hr
  | cyclicMutBorrow ℓ τ w =>
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact .cyclicMutBorrow rfl rfl hr
  | shrLoan ℓ w =>
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact .shrLoan rfl rfl hr
  | resLoan ℓ w τ =>
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact .resLoan rfl rfl hr
  | cyclicResLoan ℓ τ w =>
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact .cyclicResLoan rfl rfl hr
  | box b w =>
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact .derefBox rfl rfl hr
  | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrBorrow | bot | fnPtr =>
      simp [children] at hi

/-! ## Refuting fields and transparent loans -/

theorem not_hasField_of {v : LLBC.Value} {i : Nat} (h₁ : ∀ vs, v ≠ .tuple vs)
    (h₂ : ∀ T c τs vs, v ≠ .adt T c τs vs) : ¬ HasField v i := by
  rintro (⟨vs, h, _⟩ | ⟨T, c, τs, vs, h, _⟩)
  · exact h₁ vs h
  · exact h₂ T c τs vs h

theorem not_transparentLoan_of {v : LLBC.Value} (h₁ : ∀ ℓ w, v ≠ .shrLoan ℓ w)
    (h₂ : ∀ ℓ w τ, v ≠ .resLoan ℓ w τ) (h₃ : ∀ ℓ τ w, v ≠ .cyclicResLoan ℓ τ w) :
    ¬ TransparentLoan v := by
  rintro (⟨ℓ, w, h⟩ | ⟨ℓ, w, τ, h⟩ | ⟨ℓ, τ, w, h⟩)
  · exact h₁ ℓ w h
  · exact h₂ ℓ w τ h
  · exact h₃ ℓ τ w h

/-! ## The congruence closure -/

/-- Congruence closure of the node step `N`. Built-in congruences keep every
    constructor; `node` rewrites one node with `N` and relates the children
    positionally. -/
inductive Skel (N J : LLBC.Value → LLBC.Value → Prop) : LLBC.Value → LLBC.Value → Prop where
  | refl : ∀ {v v' : LLBC.Value}, v' = v → Skel N J v v'
  | jump : ∀ {v v' : LLBC.Value}, J v v' → Skel N J v v'
  | node : ∀ {v v' : LLBC.Value}, N v v' →
      (hlen : (children v).length = (children v').length) →
      (∀ i (hi : i < (children v).length),
        Skel N J ((children v)[i]) ((children v')[i]'(hlen ▸ hi))) →
      Skel N J v v'
  | tuple : ∀ {v v' : LLBC.Value} {vs vs' : List LLBC.Value},
      v = .tuple vs → v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length), Skel N J vs[i] vs'[i]) →
      Skel N J v v'
  | adt : ∀ {v v' : LLBC.Value} {T : String} {c : Nat} {τs : List BC.Value}
      {vs vs' : List LLBC.Value},
      v = .adt T c τs vs → v' = .adt T c τs vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length), Skel N J vs[i] vs'[i]) →
      Skel N J v v'
  | mutBorrow : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId},
      v = .mutBorrow ℓ w → v' = .mutBorrow ℓ w' → Skel N J w w' → Skel N J v v'
  | cyclicMutBorrow : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      v = .cyclicMutBorrow ℓ τ w → v' = .cyclicMutBorrow ℓ τ w' → Skel N J w w' →
      Skel N J v v'
  | shrLoan : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId},
      v = .shrLoan ℓ w → v' = .shrLoan ℓ w' → Skel N J w w' → Skel N J v v'
  | resLoan : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      v = .resLoan ℓ w τ → v' = .resLoan ℓ w' τ → Skel N J w w' → Skel N J v v'
  | cyclicResLoan : ∀ {v v' w w' : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      v = .cyclicResLoan ℓ τ w → v' = .cyclicResLoan ℓ τ w' → Skel N J w w' →
      Skel N J v v'
  | box : ∀ {v v' w w' : LLBC.Value} {b : LLBC.BoxId},
      v = .box b w → v' = .box b w' → Skel N J w w' → Skel N J v v'

/-- The children of `v` and `v'` are positionally related. -/
def ChildRel (N J : LLBC.Value → LLBC.Value → Prop) (v v' : LLBC.Value) : Prop :=
  ∃ hlen : (children v).length = (children v').length,
    ∀ i (hi : i < (children v).length),
      Skel N J ((children v)[i]) ((children v')[i]'(hlen ▸ hi))

/-- A value that is never rewritten by a node step: a shared loan, box, mutable
    borrow, cyclic mutable borrow, mutable loan or cyclic mutable loan. -/
def Pinned : LLBC.Value → Prop
  | .shrLoan .. | .box .. | .mutBorrow .. | .cyclicMutBorrow .. | .mutLoan ..
  | .cyclicMutLoan .. => True
  | _ => False

/-- `v'` has a layout compatible with that of `v`, whenever `v` has one. -/
def LayRel (D : BC.DeclCtx) (v v' : LLBC.Value) : Prop :=
  ∀ τ, v.layout D = some τ → ∃ τ', v'.layout D = some τ' ∧ BC.Compat D τ τ'

/-- The children of `v` and `v'` are positionally related by `LayRel`. -/
def ChildLay (D : BC.DeclCtx) (v v' : LLBC.Value) : Prop :=
  ∃ hlen : (children v).length = (children v').length,
    ∀ i (hi : i < (children v).length),
      LayRel D ((children v)[i]) ((children v')[i]'(hlen ▸ hi))

/-- The jump step of a relocation never occurs in a same-path rewrite. -/
def NoJump (_ _ : LLBC.Value) : Prop := False

/-- The obligations of a node step. -/
structure NodeStep (D : BC.DeclCtx) (N : LLBC.Value → LLBC.Value → Prop) : Prop where
  childPath : ∀ {v v' : LLBC.Value}, N v v' → ∀ i, childPath v' i = childPath v i
  layout : ∀ {v v' : LLBC.Value}, N v v' → ChildLay D v v' → LayRel D v v'
  localLayout : ∀ {v v' : LLBC.Value}, N v v' → ChildLay D v v' →
    localLayout D v → localLayout D v'
  loan : ∀ {v v' : LLBC.Value}, N v v' → loan v' = loan v
  exclusive : ∀ {v v' : LLBC.Value}, N v v' → exclusive v' = exclusive v
  exclusiveLoan : ∀ {v v' : LLBC.Value}, N v v' → exclusiveLoan v' = exclusiveLoan v
  currentId : ∀ {v v' : LLBC.Value}, N v v' →
    (current v').map Prod.fst = (current v).map Prod.fst
  hasField : ∀ {v v' : LLBC.Value}, N v v' → ∀ i, ¬ HasField v i ∧ ¬ HasField v' i
  transparentLoan : ∀ {v v' : LLBC.Value}, N v v' → (TransparentLoan v' ↔ TransparentLoan v)
  concrete : ∀ {v v' : LLBC.Value}, N v v' → ConcreteCell v' → ConcreteCell v
  notPinned : ∀ {v v' : LLBC.Value}, N v v' → ¬ Pinned v ∧ ¬ Pinned v'
  notShrBorrow : ∀ {v v' : LLBC.Value}, N v v' → ∀ ℓ τ, v' ≠ .shrBorrow ℓ τ

variable {N J : LLBC.Value → LLBC.Value → Prop}

theorem Skel.rfl' (v : LLBC.Value) : Skel N J v v := .refl rfl

theorem Skel.childRel {v v' : LLBC.Value} (h : Skel N NoJump v v')
    (hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i) :
    ChildRel N NoJump v v' ∧ ∀ i, childPath v' i = childPath v i := by
  cases h with
  | jump hJ => exact hJ.elim
  | refl hv =>
      subst hv
      exact ⟨⟨rfl, fun i hi => .refl rfl⟩, fun _ => rfl⟩
  | node hN hlen hch => exact ⟨⟨hlen, hch⟩, hcp hN⟩
  | tuple hv hv' hlen hch =>
      subst hv hv'
      refine ⟨⟨hlen, hch⟩, fun i => ?_⟩
      simp only [childPath, hlen]
  | adt hv hv' hlen hch =>
      subst hv hv'
      refine ⟨⟨hlen, hch⟩, fun i => ?_⟩
      simp only [childPath, hlen]
  | mutBorrow hv hv' hw | cyclicMutBorrow hv hv' hw | shrLoan hv hv' hw
  | resLoan hv hv' hw | cyclicResLoan hv hv' hw | box hv hv' hw =>
      subst hv hv'
      refine ⟨⟨rfl, fun i hi => ?_⟩, fun i => ?_⟩
      · simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
        subst hi
        exact hw
      · cases i with
        | zero => rfl
        | succ i => rfl

/-! ## Reads -/

theorem Skel.read_fwd {v v' x : LLBC.Value} {Q : LLBC.PathElems}
    (hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i)
    (hr : LLBC.Read v Q x) (he : Skel N NoJump v v') :
    ∃ x', LLBC.Read v' Q x' ∧ Skel N NoJump x x' := by
  induction Q generalizing v v' x with
  | nil =>
      have hx := read_nil_inv hr
      subst hx
      exact ⟨v', .base rfl rfl, he⟩
  | cons e Q ih =>
      obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
      obtain ⟨⟨hlen, hch⟩, hcpv⟩ := he.childRel hcp
      obtain ⟨x', hx', hxx⟩ := ih hr' (hch i hi)
      exact ⟨x', read_cons (hlen ▸ hi) ((hcpv i).trans hc) hx', hxx⟩

theorem Skel.read_bwd {v v' x' : LLBC.Value} {Q : LLBC.PathElems}
    (hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i)
    (hr : LLBC.Read v' Q x') (he : Skel N NoJump v v') :
    ∃ x, LLBC.Read v Q x ∧ Skel N NoJump x x' := by
  induction Q generalizing v v' x' with
  | nil =>
      have hx := read_nil_inv hr
      subst hx
      exact ⟨v, .base rfl rfl, he⟩
  | cons e Q ih =>
      obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
      obtain ⟨⟨hlen, hch⟩, hcpv⟩ := he.childRel hcp
      have hi' : i < (children v).length := hlen ▸ hi
      obtain ⟨x, hx, hxx⟩ := ih hr' (hch i hi')
      exact ⟨x, read_cons hi' ((hcpv i).symm.trans hc) hx, hxx⟩

/-! ## Layouts -/

theorem LayRel.refl {D : BC.DeclCtx} (v : LLBC.Value) : LayRel D v v :=
  fun τ h => ⟨τ, h, .refl rfl⟩

theorem mapM_layRel {D : BC.DeclCtx} :
    ∀ {vs vs' : List LLBC.Value} (hlen : vs.length = vs'.length),
      (∀ i (hi : i < vs.length), LayRel D vs[i] (vs'[i]'(hlen ▸ hi))) →
      ∀ τs, vs.mapM (LLBC.Value.layout D) = some τs →
        ∃ τs', vs'.mapM (LLBC.Value.layout D) = some τs' ∧
          ∃ hτ : τs.length = τs'.length, ∀ i (hi : i < τs.length),
            BC.Compat D τs[i] (τs'[i]'(hτ ▸ hi))
  | [], [], _, _, τs, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | v :: vs, v' :: vs', hlen, h, τs, hm => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hm
      obtain ⟨τ, hτ, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨τs₀, hτs₀, hm⟩ := Option.bind_eq_some_iff.mp hm
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨τ', hτ', hc⟩ := h 0 (Nat.succ_pos _) τ hτ
      obtain ⟨τs', hτs', hlenτ, hall⟩ := mapM_layRel (vs := vs) (vs' := vs')
        (Nat.succ.inj hlen) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) τs₀ hτs₀
      refine ⟨τ' :: τs', ?_, by simp [hlenτ], ?_⟩
      · simp only [List.getElem_cons_zero] at hτ'
        simp [List.mapM_cons, hτ', hτs']
      · intro i hi
        cases i with
        | zero => exact hc
        | succ i => exact hall i (by simpa using hi)

theorem LayRel.compatible {D : BC.DeclCtx} {v v' : LLBC.Value} {τ : BC.Value}
    (h : LayRel D v v') (hc : v.Compatible D τ) : v'.Compatible D τ := by
  obtain ⟨τ_v, hτ, hcomp⟩ := hc
  obtain ⟨τ', hτ', hc'⟩ := h τ_v hτ
  exact ⟨τ', hτ', .trans (.symm hc') hcomp⟩

theorem LayoutCompat.layRel {D : BC.DeclCtx} {v_l : Value} {X X' : LLBC.Value}
    (h : LayoutCompat D v_l X) (he : LayRel D X X') : LayoutCompat D v_l X' := by
  obtain ⟨τ_l, τ_r, hl, hr, hc⟩ := h
  obtain ⟨τ', hτ', hc'⟩ := he τ_r hr
  exact ⟨τ_l, τ', hl, hτ', .trans hc hc'⟩

/-- Layouts are preserved up to compatibility, given that jump steps preserve
    them. -/
theorem Skel.layRel {D : BC.DeclCtx} (hns : NodeStep D N)
    (hjl : ∀ {u u' : LLBC.Value}, J u u' → LayRel D u u') {v v' : LLBC.Value}
    (h : Skel N J v v') : LayRel D v v' := by
  induction h with
  | refl hv =>
      subst hv
      exact LayRel.refl _
  | jump hJ => exact hjl hJ
  | node hN hlen _ ih => exact hns.layout hN ⟨hlen, ih⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro τ hτ
      simp only [LLBC.Value.layout, Option.bind_eq_bind, Option.pure_def] at hτ
      obtain ⟨τs, hτs, he⟩ := Option.bind_eq_some_iff.mp hτ
      simp only [Option.some.injEq] at he
      subst he
      obtain ⟨τs', hτs', hlenτ, hall⟩ := mapM_layRel hlen ih τs hτs
      refine ⟨.tuple τs', ?_, .tuple rfl rfl hlenτ hall⟩
      simp [LLBC.Value.layout, hτs']
  | adt hv hv' =>
      subst hv hv'
      intro τ hτ
      exact ⟨τ, by simpa [LLBC.Value.layout] using hτ, .refl rfl⟩
  | mutBorrow hv hv' _ ih =>
      subst hv hv'
      intro τ hτ
      simp only [LLBC.Value.layout, Option.bind_eq_bind, Option.pure_def] at hτ
      obtain ⟨τ_w, hτ_w, he⟩ := Option.bind_eq_some_iff.mp hτ
      simp only [Option.some.injEq] at he
      subst he
      obtain ⟨τ_w', hτ_w', hc⟩ := ih τ_w hτ_w
      refine ⟨.mutBorrow LLBC.erasedLifetime τ_w' τ_w', ?_, .mutBorrow rfl rfl hc hc⟩
      simp [LLBC.Value.layout, hτ_w']
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      intro τ hτ
      exact ⟨τ, by simpa [LLBC.Value.layout] using hτ, .refl rfl⟩
  | shrLoan hv hv' _ ih =>
      subst hv hv'
      intro τ hτ
      obtain ⟨τ', hτ', hc⟩ := ih τ (by simpa [LLBC.Value.layout] using hτ)
      exact ⟨τ', by simpa [LLBC.Value.layout] using hτ', hc⟩
  | resLoan hv hv' =>
      subst hv hv'
      intro τ hτ
      exact ⟨τ, by simpa [LLBC.Value.layout] using hτ, .refl rfl⟩
  | cyclicResLoan hv hv' =>
      subst hv hv'
      intro τ hτ
      exact ⟨τ, by simpa [LLBC.Value.layout] using hτ, .refl rfl⟩
  | box hv hv' _ ih =>
      subst hv hv'
      intro τ hτ
      simp only [LLBC.Value.layout, Option.bind_eq_bind, Option.pure_def] at hτ
      obtain ⟨τ_w, hτ_w, he⟩ := Option.bind_eq_some_iff.mp hτ
      simp only [Option.some.injEq] at he
      subst he
      obtain ⟨τ_w', hτ_w', hc⟩ := ih τ_w hτ_w
      refine ⟨.box τ_w', ?_, .box rfl rfl hc⟩
      simp [LLBC.Value.layout, hτ_w']

theorem Skel.compatible {D : BC.DeclCtx} (hns : NodeStep D N) {v v' : LLBC.Value}
    {τ : BC.Value} (h : Skel N NoJump v v') (hc : v.Compatible D τ) : v'.Compatible D τ :=
  (h.layRel hns (fun h => (h : False).elim)).compatible hc

/-! ## Shape inversions -/

/-- `v'` is obtained from `v` by a node step at the root. -/
def NodeCase (N J : LLBC.Value → LLBC.Value → Prop) (v v' : LLBC.Value) : Prop :=
  N v v' ∧ ChildRel N J v v'

/-- `v'` is obtained from `v` by a node or jump step at the root. -/
def Step (N J : LLBC.Value → LLBC.Value → Prop) (v v' : LLBC.Value) : Prop :=
  NodeCase N J v v' ∨ J v v'

theorem Skel.box_fwd {D : BC.DeclCtx} (hns : NodeStep D N) {b : LLBC.BoxId} {w v' : LLBC.Value}
    (h : Skel N J (.box b w) v') : (∃ w', v' = .box b w' ∧ Skel N J w w') ∨ J (.box b w) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨w, hv, .refl rfl⟩
  | jump hJ => exact Or.inr hJ
  | node hN => exact absurd trivial (hns.notPinned hN).1
  | box hv hv' hw =>
      cases hv
      exact Or.inl ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv => cases hv

theorem Skel.box_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {b : LLBC.BoxId} {w' v : LLBC.Value}
    (h : Skel N NoJump v (.box b w')) : ∃ w, v = .box b w ∧ Skel N NoJump w w' := by
  cases h with
  | refl hv => exact ⟨w', hv.symm, .refl rfl⟩
  | jump hJ => exact hJ.elim
  | node hN => exact absurd trivial (hns.notPinned hN).2
  | box hv hv' hw =>
      cases hv'
      exact ⟨_, hv, hw⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | cyclicResLoan _ hv' => cases hv'

theorem Skel.mutBorrow_fwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {w v' : LLBC.Value}
    (h : Skel N J (.mutBorrow ℓ w) v') :
    (∃ w', v' = .mutBorrow ℓ w' ∧ Skel N J w w') ∨
      J (.mutBorrow ℓ w) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨w, hv, .refl rfl⟩
  | jump hJ => exact Or.inr hJ
  | node hN => exact absurd trivial (hns.notPinned hN).1
  | mutBorrow hv hv' hw =>
      cases hv
      exact Or.inl ⟨_, hv', hw⟩
  | tuple hv | adt hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem Skel.mutBorrow_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {w' v : LLBC.Value}
    (h : Skel N NoJump v (.mutBorrow ℓ w')) : ∃ w, v = .mutBorrow ℓ w ∧ Skel N NoJump w w' := by
  cases h with
  | refl hv => exact ⟨w', hv.symm, .refl rfl⟩
  | jump hJ => exact hJ.elim
  | node hN => exact absurd trivial (hns.notPinned hN).2
  | mutBorrow hv hv' hw =>
      cases hv'
      exact ⟨_, hv, hw⟩
  | tuple _ hv' | adt _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem Skel.cyclicMutBorrow_fwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {τ : BC.Value} {w v' : LLBC.Value}
    (h : Skel N J (.cyclicMutBorrow ℓ τ w) v') :
    (∃ w', v' = .cyclicMutBorrow ℓ τ w' ∧ Skel N J w w') ∨ J (.cyclicMutBorrow ℓ τ w) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨w, hv, .refl rfl⟩
  | jump hJ => exact Or.inr hJ
  | node hN => exact absurd trivial (hns.notPinned hN).1
  | cyclicMutBorrow hv hv' hw =>
      cases hv
      exact Or.inl ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem Skel.cyclicMutBorrow_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {τ : BC.Value} {w' v : LLBC.Value}
    (h : Skel N NoJump v
    (.cyclicMutBorrow ℓ τ w')) : ∃ w, v = .cyclicMutBorrow ℓ τ w ∧ Skel N NoJump w w' := by
  cases h with
  | refl hv => exact ⟨w', hv.symm, .refl rfl⟩
  | jump hJ => exact hJ.elim
  | node hN => exact absurd trivial (hns.notPinned hN).2
  | cyclicMutBorrow hv hv' hw =>
      cases hv'
      exact ⟨_, hv, hw⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem Skel.shrLoan_fwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId} {w v' : LLBC.Value}
    (h : Skel N J (.shrLoan ℓ w) v') :
    (∃ w', v' = .shrLoan ℓ w' ∧ Skel N J w w') ∨
      J (.shrLoan ℓ w) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨w, hv, .refl rfl⟩
  | jump hJ => exact Or.inr hJ
  | node hN => exact absurd trivial (hns.notPinned hN).1
  | shrLoan hv hv' hw =>
      cases hv
      exact Or.inl ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem Skel.shrLoan_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId} {w' v : LLBC.Value}
    (h : Skel N NoJump v (.shrLoan ℓ w')) : ∃ w, v = .shrLoan ℓ w ∧ Skel N NoJump w w' := by
  cases h with
  | refl hv => exact ⟨w', hv.symm, .refl rfl⟩
  | jump hJ => exact hJ.elim
  | node hN => exact absurd trivial (hns.notPinned hN).2
  | shrLoan hv hv' hw =>
      cases hv'
      exact ⟨_, hv, hw⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem Skel.resLoan_fwd {ℓ : LLBC.LoanId} {τ : BC.Value} {w v' : LLBC.Value} (h : Skel N J
    (.resLoan ℓ w τ) v') :
    (∃ w', v' = .resLoan ℓ w' τ ∧ Skel N J w w') ∨ Step N J (.resLoan ℓ w τ) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨w, hv, .refl rfl⟩
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | resLoan hv hv' hw =>
      cases hv
      exact Or.inl ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem Skel.cyclicResLoan_fwd {ℓ : LLBC.LoanId} {τ : BC.Value} {w v' : LLBC.Value}
    (h : Skel N J (.cyclicResLoan ℓ τ w) v') :
    (∃ w', v' = .cyclicResLoan ℓ τ w' ∧ Skel N J w w') ∨ Step N J (.cyclicResLoan ℓ τ w) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨w, hv, .refl rfl⟩
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | cyclicResLoan hv hv' hw =>
      cases hv
      exact Or.inl ⟨_, hv', hw⟩
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | box hv => cases hv

theorem Skel.mutLoan_fwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId} {τ : BC.Value}
    {v' : LLBC.Value}
    (h : Skel N J (.mutLoan ℓ τ) v') : v' = .mutLoan ℓ τ ∨ J (.mutLoan ℓ τ) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr hJ
  | node hN => exact absurd trivial (hns.notPinned hN).1
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.mutLoan_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId} {τ : BC.Value}
    {v : LLBC.Value}
    (h : Skel N NoJump v (.mutLoan ℓ τ)) : v = .mutLoan ℓ τ := by
  cases h with
  | refl hv => exact hv.symm
  | jump hJ => exact hJ.elim
  | node hN => exact absurd trivial (hns.notPinned hN).2
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem Skel.cyclicMutLoan_fwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {τ : BC.Value} {v' : LLBC.Value}
    (h : Skel N J (.cyclicMutLoan ℓ τ) v') :
    v' = .cyclicMutLoan ℓ τ ∨ J (.cyclicMutLoan ℓ τ) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr hJ
  | node hN => exact absurd trivial (hns.notPinned hN).1
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.cyclicMutLoan_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {τ : BC.Value} {v : LLBC.Value}
    (h : Skel N NoJump v (.cyclicMutLoan ℓ τ)) : v = .cyclicMutLoan ℓ τ := by
  cases h with
  | refl hv => exact hv.symm
  | jump hJ => exact hJ.elim
  | node hN => exact absurd trivial (hns.notPinned hN).2
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem Skel.lit_fwd {lv : BC.Literal.Val} {v' : LLBC.Value} (h : Skel N J (.lit lv) v') :
    v' = .lit lv ∨ Step N J (.lit lv) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.fnPtr_fwd {f : String} {τs : List BC.Value} {v' : LLBC.Value}
    (h : Skel N J (.fnPtr f τs) v') :
    v' = .fnPtr f τs ∨ Step N J (.fnPtr f τs) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.resBorrow_fwd {ℓ : LLBC.LoanId} {τ : BC.Value} {v' : LLBC.Value} (h : Skel N J
    (.resBorrow ℓ τ) v') :
    v' = .resBorrow ℓ τ ∨ Step N J (.resBorrow ℓ τ) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.cyclicResBorrow_fwd {ℓ : LLBC.LoanId} {τ : BC.Value} {v' : LLBC.Value}
    (h : Skel N J (.cyclicResBorrow ℓ τ) v') :
    v' = .cyclicResBorrow ℓ τ ∨ Step N J (.cyclicResBorrow ℓ τ) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.shrBorrow_fwd {ℓ : LLBC.LoanId} {τ : BC.Value} {v' : LLBC.Value} (h : Skel N J
    (.shrBorrow ℓ τ) v') :
    v' = .shrBorrow ℓ τ ∨ Step N J (.shrBorrow ℓ τ) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.bot_fwd {τ : BC.Value} {v' : LLBC.Value} (h : Skel N J (.bot τ) v') :
    v' = .bot τ ∨ Step N J (.bot τ) v' := by
  cases h with
  | refl hv => exact Or.inl hv
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

theorem Skel.shrBorrow_bwd {D : BC.DeclCtx} (hns : NodeStep D N) {ℓ : LLBC.LoanId}
    {τ : BC.Value} {v : LLBC.Value} (h : Skel N NoJump v (.shrBorrow ℓ τ)) :
    v = .shrBorrow ℓ τ := by
  cases h with
  | refl hv => exact hv.symm
  | jump hJ => exact hJ.elim
  | node hN => exact absurd rfl (hns.notShrBorrow hN ℓ τ)
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' => cases hv'

theorem Skel.tuple_fwd  {vs : List LLBC.Value} {v' : LLBC.Value}
    (h : Skel N J (.tuple vs) v') :
    (∃ vs', v' = .tuple vs' ∧ ∃ hlen : vs.length = vs'.length,
      ∀ i (hi : i < vs.length), Skel N J vs[i] (vs'[i]'(hlen ▸ hi))) ∨
      Step N J (.tuple vs) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨vs, hv, rfl, fun i hi => .refl rfl⟩
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | tuple hv hv' hlen hw =>
      cases hv
      exact Or.inl ⟨_, hv', hlen, hw⟩
  | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv
  | box hv => cases hv

theorem Skel.adt_fwd {T : String} {c : Nat} {τs : List BC.Value} {vs : List LLBC.Value}
    {v' : LLBC.Value}
    (h : Skel N J (.adt T c τs vs) v') :
    (∃ vs', v' = .adt T c τs vs' ∧ ∃ hlen : vs.length = vs'.length,
      ∀ i (hi : i < vs.length), Skel N J vs[i] (vs'[i]'(hlen ▸ hi))) ∨
      Step N J (.adt T c τs vs) v' := by
  cases h with
  | refl hv => exact Or.inl ⟨vs, hv, rfl, fun i hi => .refl rfl⟩
  | jump hJ => exact Or.inr (Or.inr hJ)
  | node hN hlen hch => exact Or.inr (Or.inl ⟨hN, hlen, hch⟩)
  | adt hv hv' hlen hw =>
      cases hv
      exact Or.inl ⟨_, hv', hlen, hw⟩
  | tuple hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
  | cyclicResLoan hv | box hv => cases hv

/-! ## Read inversions -/

theorem read_box_inv {b : LLBC.BoxId} {v₀ w : LLBC.Value} {Q : LLBC.PathElems}
    (h : LLBC.Read (.box b v₀) (.deref :: Q) w) : LLBC.Read v₀ Q w := by
  cases h with
  | base hP => cases hP
  | derefBox hv hP hr =>
      cases hv
      cases hP
      exact hr
  | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv | fieldTuple hv
  | fieldAdt hv => cases hv

theorem read_mutBorrow_inv {ℓ : LLBC.LoanId} {v₀ w : LLBC.Value} {Q : LLBC.PathElems}
    (h : LLBC.Read (.mutBorrow ℓ v₀) (.deref :: Q) w) : LLBC.Read v₀ Q w := by
  cases h with
  | base hP => cases hP
  | mutBorrow hv hP hr =>
      cases hv
      cases hP
      exact hr
  | derefBox hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv | fieldTuple hv
  | fieldAdt hv => cases hv

theorem read_shrLoan_inv {ℓ : LLBC.LoanId} {v₀ w : LLBC.Value} {Q : LLBC.PathElems}
    (h : LLBC.Read (.shrLoan ℓ v₀) (.loan :: Q) w) : LLBC.Read v₀ Q w := by
  cases h with
  | base hP => cases hP
  | shrLoan hv hP hr =>
      cases hv
      cases hP
      exact hr
  | derefBox hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv | fieldTuple hv
  | fieldAdt hv => cases hv

theorem read_cyclicMutBorrow_inv {ℓ : LLBC.LoanId} {τ : BC.Value} {v₀ w : LLBC.Value}
    {Q : LLBC.PathElems}
    (h : LLBC.Read (.cyclicMutBorrow ℓ τ v₀) (.cycle :: Q) w) : LLBC.Read v₀ Q w := by
  cases h with
  | base hP => cases hP
  | cyclicMutBorrow hv hP hr =>
      cases hv
      cases hP
      exact hr
  | derefBox hv | mutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv | fieldTuple hv
  | fieldAdt hv => cases hv

theorem read_resLoan_inv {ℓ : LLBC.LoanId} {τ : BC.Value} {v₀ w : LLBC.Value} {Q : LLBC.PathElems}
    (h : LLBC.Read (.resLoan ℓ v₀ τ) (.loan :: Q) w) : LLBC.Read v₀ Q w := by
  cases h with
  | base hP => cases hP
  | resLoan hv hP hr =>
      cases hv
      cases hP
      exact hr
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | cyclicResLoan hv | fieldTuple hv
  | fieldAdt hv => cases hv

theorem read_cyclicResLoan_inv {ℓ : LLBC.LoanId} {τ : BC.Value} {v₀ w : LLBC.Value}
    {Q : LLBC.PathElems}
    (h : LLBC.Read (.cyclicResLoan ℓ τ v₀) (.loan :: Q) w) : LLBC.Read v₀ Q w := by
  cases h with
  | base hP => cases hP
  | cyclicResLoan hv hP hr =>
      cases hv
      cases hP
      exact hr
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | fieldTuple hv
  | fieldAdt hv => cases hv

theorem read_tuple_inv  {vs : List LLBC.Value} {w : LLBC.Value} {f : Nat}
    {Q : LLBC.PathElems} (h : LLBC.Read (.tuple vs) (.field f :: Q) w) :
    ∃ v_f, vs[f]? = some v_f ∧ LLBC.Read v_f Q w := by
  cases h with
  | base hP => cases hP
  | fieldTuple hv hf hP hr =>
      cases hv
      cases hP
      exact ⟨_, hf, hr⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldAdt hv => cases hv

theorem read_adt_inv {T : String} {c : Nat} {τs : List BC.Value} {vs : List LLBC.Value}
    {w : LLBC.Value} {f : Nat}
    {Q : LLBC.PathElems} (h : LLBC.Read (.adt T c τs vs) (.field f :: Q) w) :
    ∃ v_f, vs[f]? = some v_f ∧ LLBC.Read v_f Q w := by
  cases h with
  | base hP => cases hP
  | fieldAdt hv hf hP hr =>
      cases hv
      cases hP
      exact ⟨_, hf, hr⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldTuple hv => cases hv

/-! ## Environments -/

/-- Pointwise `Skel N J` on environment elements, preserving frames and
    binders. -/
inductive ElemSkel (N J : LLBC.Value → LLBC.Value → Prop) : LLBC.EnvElem → LLBC.EnvElem → Prop where
  | frame : ∀ {e e' : LLBC.EnvElem}, e = .frame → e' = .frame → ElemSkel N J e e'
  | binding : ∀ {e e' : LLBC.EnvElem} {b : LLBC.Binder} {v v' : LLBC.Value},
      e = .binding b v → e' = .binding b v' → Skel N J v v' → ElemSkel N J e e'

/-- `Ω'` is `Ω` with some nodes rewritten by `N`. -/
def EnvSkel (N J : LLBC.Value → LLBC.Value → Prop) (Ω Ω' : LLBC.Env) : Prop :=
  List.Forall₂ (ElemSkel N J) Ω.elems Ω'.elems

theorem ElemSkel.refl (e : LLBC.EnvElem) : ElemSkel N J e e := by
  cases e with
  | binding b v => exact .binding rfl rfl (.refl rfl)
  | frame => exact .frame rfl rfl

theorem EnvSkel.refl (Ω : LLBC.Env) : EnvSkel N J Ω Ω := by
  unfold EnvSkel
  induction Ω.elems with
  | nil => exact .nil
  | cons e es ih => exact .cons (ElemSkel.refl e) ih

theorem elemsSkel_lookup_fwd {es es' : List LLBC.EnvElem} (h : List.Forall₂ (ElemSkel N J) es es')
    {i : Nat} {v : LLBC.Value}
    (hl : (LLBC.Env.mk es).lookup i = some v) :
    ∃ v', (LLBC.Env.mk es').lookup i = some v' ∧ Skel N J v v' := by
  induction h generalizing i with
  | nil => simp [LLBC.Env.lookup] at hl
  | @cons e e' es es' he _ ih =>
      cases i with
      | zero =>
          cases he with
          | frame h1 _ =>
              subst h1
              simp [LLBC.Env.lookup] at hl
          | binding h1 h2 hv =>
              subst h1 h2
              simp only [LLBC.Env.lookup, List.getElem?_cons_zero, Option.bind_some,
                Option.some.injEq] at hl
              subst hl
              exact ⟨_, by simp [LLBC.Env.lookup], hv⟩
      | succ i =>
          have hl' : (LLBC.Env.mk es).lookup i = some v := by
            simpa [LLBC.Env.lookup] using hl
          obtain ⟨v', h', hv⟩ := ih hl'
          exact ⟨v', by simpa [LLBC.Env.lookup] using h', hv⟩

theorem elemsSkel_lookup_bwd {es es' : List LLBC.EnvElem} (h : List.Forall₂ (ElemSkel N J) es es')
    {i : Nat} {v' : LLBC.Value}
    (hl : (LLBC.Env.mk es').lookup i = some v') :
    ∃ v, (LLBC.Env.mk es).lookup i = some v ∧ Skel N J v v' := by
  induction h generalizing i with
  | nil => simp [LLBC.Env.lookup] at hl
  | @cons e e' es es' he _ ih =>
      cases i with
      | zero =>
          cases he with
          | frame _ h2 =>
              subst h2
              simp [LLBC.Env.lookup] at hl
          | binding h1 h2 hv =>
              subst h1 h2
              simp only [LLBC.Env.lookup, List.getElem?_cons_zero, Option.bind_some,
                Option.some.injEq] at hl
              subst hl
              exact ⟨_, by simp [LLBC.Env.lookup], hv⟩
      | succ i =>
          have hl' : (LLBC.Env.mk es').lookup i = some v' := by
            simpa [LLBC.Env.lookup] using hl
          obtain ⟨v, h', hv⟩ := ih hl'
          exact ⟨v, by simpa [LLBC.Env.lookup] using h', hv⟩

theorem EnvSkel.read_fwd {Ω Ω' : LLBC.Env}
    (hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i)
    (h : EnvSkel N NoJump Ω Ω') {ρ : LLBC.Path}
    {w : LLBC.Value} (hr : LLBC.EnvRead Ω ρ w) :
    ∃ w', LLBC.EnvRead Ω' ρ w' ∧ Skel N NoJump w w' := by
  cases hr with
  | base hl hread =>
      obtain ⟨v', hl', hv⟩ := elemsSkel_lookup_fwd h hl
      obtain ⟨w', hread', hw⟩ := hv.read_fwd hcp hread
      exact ⟨w', .base hl' hread', hw⟩

theorem EnvSkel.read_bwd {Ω Ω' : LLBC.Env}
    (hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i)
    (h : EnvSkel N NoJump Ω Ω') {ρ : LLBC.Path}
    {w' : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ w') :
    ∃ w, LLBC.EnvRead Ω ρ w ∧ Skel N NoJump w w' := by
  cases hr with
  | base hl hread =>
      obtain ⟨v, hl', hv⟩ := elemsSkel_lookup_bwd h hl
      obtain ⟨w, hread', hw⟩ := hv.read_bwd hcp hread
      exact ⟨w, .base hl' hread', hw⟩

/-! ## Writes -/

theorem Write.skel {v w v' : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write v P w v') {x : LLBC.Value} (hr : LLBC.Read v P x)
    (hx : Skel N J x w) : Skel N J v v' := by
  induction hw with
  | base hP hv' =>
      subst hP hv'
      cases hr with
      | base _ hv =>
          subst hv
          exact hx
      | derefBox _ hP | mutBorrow _ hP | shrLoan _ hP | cyclicMutBorrow _ hP
      | resLoan _ hP | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP =>
          cases hP
  | derefBox hv hP hv' _ ih =>
      subst hv hP hv'
      exact .box rfl rfl (ih (read_box_inv hr) hx)
  | mutBorrow hv hP hv' _ ih =>
      subst hv hP hv'
      exact .mutBorrow rfl rfl (ih (read_mutBorrow_inv hr) hx)
  | shrLoan hv hP hv' _ ih =>
      subst hv hP hv'
      exact .shrLoan rfl rfl (ih (read_shrLoan_inv hr) hx)
  | cyclicMutBorrow hv hP hv' _ ih =>
      subst hv hP hv'
      exact .cyclicMutBorrow rfl rfl (ih (read_cyclicMutBorrow_inv hr) hx)
  | resLoan hv hP hv' _ ih =>
      subst hv hP hv'
      exact .resLoan rfl rfl (ih (read_resLoan_inv hr) hx)
  | cyclicResLoan hv hP hv' _ ih =>
      subst hv hP hv'
      exact .cyclicResLoan rfl rfl (ih (read_cyclicResLoan_inv hr) hx)
  | @fieldTuple v w v' v_f v'_f vs f P Q hv hf hP hv' _ ih =>
      subst hv hP hv'
      obtain ⟨v_f', hf', hr'⟩ := read_tuple_inv hr
      rw [hf] at hf'
      cases hf'
      have he := ih hr' hx
      refine .tuple rfl rfl (List.length_set ..).symm ?_
      intro i hi
      by_cases hif : f = i
      · subst hif
        rw [List.getElem_set_self]
        rw [(List.getElem?_eq_some_iff.mp hf).2]
        exact he
      · rw [List.getElem_set_ne hif]
        exact .refl rfl
  | @fieldAdt v w v' v_f v'_f T c τs vs f P Q hv hf hP hv' _ ih =>
      subst hv hP hv'
      obtain ⟨v_f', hf', hr'⟩ := read_adt_inv hr
      rw [hf] at hf'
      cases hf'
      have he := ih hr' hx
      refine .adt rfl rfl (List.length_set ..).symm ?_
      intro i hi
      by_cases hif : f = i
      · subst hif
        rw [List.getElem_set_self]
        rw [(List.getElem?_eq_some_iff.mp hf).2]
        exact he
      · rw [List.getElem_set_ne hif]
        exact .refl rfl

theorem forall₂_set_elemSkel :
    ∀ {es : List LLBC.EnvElem} {i : Nat} {e e' : LLBC.EnvElem},
      es[i]? = some e → ElemSkel N J e e' → List.Forall₂ (ElemSkel N J) es (es.set i e')
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, e, e', h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact .cons he (EnvSkel.refl ⟨xs⟩)
  | x :: xs, i + 1, e, e', h, he => by
      simp only [List.getElem?_cons_succ] at h
      exact .cons (ElemSkel.refl x) (forall₂_set_elemSkel h he)

theorem EnvSkel.update {Ω : LLBC.Env} {i : Nat} {v v' : LLBC.Value}
    (hl : Ω.lookup i = some v) (he : Skel N J v v') : EnvSkel N J Ω (Ω.update i v') := by
  unfold LLBC.Env.lookup at hl
  cases hg : Ω.elems[i]? with
  | none => simp [hg] at hl
  | some e =>
      cases e with
      | frame => simp [hg] at hl
      | binding b w =>
          simp only [hg, Option.bind_some, Option.some.injEq] at hl
          subst hl
          unfold LLBC.Env.update
          simp only [hg]
          exact forall₂_set_elemSkel hg (.binding rfl rfl he)

theorem EnvWrite.skel {Ω Ω' : LLBC.Env} {ρ : LLBC.Path} {x w : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ x) (hw : LLBC.EnvWrite Ω ρ w Ω') (hx : Skel N J x w) :
    EnvSkel N J Ω Ω' := by
  cases hw with
  | base hl hwrite hΩ' =>
      cases hr with
      | base hl' hread =>
          rw [hl] at hl'
          cases hl'
          subst hΩ'
          exact EnvSkel.update hl (Write.skel hwrite hread hx)

theorem Write.read_self {v w v' : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write v P w v') : LLBC.Read v' P w := by
  induction hw with
  | base hP hv' =>
      subst hP hv'
      exact .base rfl rfl
  | derefBox _ hP hv' _ ih =>
      subst hP hv'
      exact .derefBox rfl rfl ih
  | mutBorrow _ hP hv' _ ih =>
      subst hP hv'
      exact .mutBorrow rfl rfl ih
  | shrLoan _ hP hv' _ ih =>
      subst hP hv'
      exact .shrLoan rfl rfl ih
  | cyclicMutBorrow _ hP hv' _ ih =>
      subst hP hv'
      exact .cyclicMutBorrow rfl rfl ih
  | resLoan _ hP hv' _ ih =>
      subst hP hv'
      exact .resLoan rfl rfl ih
  | cyclicResLoan _ hP hv' _ ih =>
      subst hP hv'
      exact .cyclicResLoan rfl rfl ih
  | fieldTuple _ hf hP hv' _ ih =>
      subst hP hv'
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      exact .fieldTuple rfl (by simp [List.getElem?_set_self hfl]) rfl ih
  | fieldAdt _ hf hP hv' _ ih =>
      subst hP hv'
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      exact .fieldAdt rfl (by simp [List.getElem?_set_self hfl]) rfl ih

theorem lookup_update_self {Ω : LLBC.Env} {i : Nat} {v v' : LLBC.Value}
    (hl : Ω.lookup i = some v) : (Ω.update i v').lookup i = some v' := by
  unfold LLBC.Env.lookup at hl
  cases hg : Ω.elems[i]? with
  | none => simp [hg] at hl
  | some e =>
      cases e with
      | frame => simp [hg] at hl
      | binding b w =>
          have hi := (List.getElem?_eq_some_iff.mp hg).1
          simp [LLBC.Env.update, LLBC.Env.lookup, hg, List.getElem?_set_self hi]

theorem EnvWrite.read_self {Ω Ω' : LLBC.Env} {ρ : LLBC.Path} {w : LLBC.Value}
    (hw : LLBC.EnvWrite Ω ρ w Ω') : LLBC.EnvRead Ω' ρ w := by
  cases hw with
  | base hl hwrite hΩ' =>
      subst hΩ'
      exact .base (lookup_update_self hl) (Write.read_self hwrite)

end BorrowCheck.PL.Sim

end

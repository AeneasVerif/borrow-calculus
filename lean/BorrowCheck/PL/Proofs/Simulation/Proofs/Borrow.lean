module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.VState
public import BorrowCheck.PL.Proofs.Simulation.Proofs.LoanEnd

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Shared borrows (`Rv-SharedBorrow-*`)

A fresh shared loan is written at the borrowed location `π` (PL location `π_p`)
and the borrow becomes a new pending root whose PL value is the pointer `π_p`.
Reserved borrows are in `ResBorrow.lean`. -/

variable {D : BC.DeclCtx}

theorem EnvSkel.get_fwd {N J : LLBC.Value → LLBC.Value → Prop} {es es' : List LLBC.EnvElem}
    (h : List.Forall₂ (ElemSkel N J) es es') {i : Nat} {b : LLBC.Binder} {v : LLBC.Value}
    (hget : es[i]? = some (.binding b v)) : ∃ v', es'[i]? = some (.binding b v') := by
  induction h generalizing i with
  | nil => cases hget
  | cons he _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget ⊢
          cases he with
          | frame h1 _ =>
              subst h1
              cases hget
          | binding h1 h2 =>
              subst h1 h2
              cases hget
              exact ⟨_, rfl⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih hget

theorem SkelRoot.step_fwd {R : LLBC.Value → LLBC.Value → Prop} {u₀ u w : LLBC.Value}
    {e : LLBC.PathElem} (h : SkelRoot R u₀ u) (hr : LLBC.Read u₀ [e] w) :
    ∃ w', LLBC.Read u [e] w' := by
  obtain ⟨i, hi, hc, _⟩ := read_cons_inv hr
  have key : ∃ hi' : i < (children u).length, childPath u i = some e := by
    cases h with
    | refl hv =>
        subst hv
        exact ⟨hi, hc⟩
    | tuple hv hv' hlen =>
        subst hv hv'
        simp only [children] at hi ⊢
        refine ⟨hlen ▸ hi, ?_⟩
        simp only [childPath] at hc ⊢
        rw [if_pos hi] at hc
        rw [if_pos (hlen ▸ hi)]
        exact hc
    | adt hv hv' hlen =>
        subst hv hv'
        simp only [children] at hi ⊢
        refine ⟨hlen ▸ hi, ?_⟩
        simp only [childPath] at hc ⊢
        rw [if_pos hi] at hc
        rw [if_pos (hlen ▸ hi)]
        exact hc
    | mutBorrow hv hv' | cyclicMutBorrow hv hv' | shrLoan hv hv' | resLoan hv hv'
    | cyclicResLoan hv hv' | box hv hv' =>
        subst hv hv'
        simp only [children, List.length_singleton, Nat.lt_one_iff] at hi ⊢
        subst hi
        exact ⟨rfl, by simpa [childPath] using hc⟩
  obtain ⟨hi', hc'⟩ := key
  exact ⟨_, read_cons hi' hc' (.base rfl rfl)⟩

section Fresh

variable {Ω Ω' : LLBC.Env} {π : LLBC.Path} {ℓ : LLBC.LoanId} {v : LLBC.Value}

theorem FSetup.newRead (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ u₀) : ∃ u, LLBC.EnvRead Ω' (lG π ρ) u ∧ SkelRoot (FRel ℓ v) u₀ u :=
  h.fw hr

/-- Reached locations stay reached after the shared-loan wrapper is written: their
    new path is `lG π`; the loan location itself remains reached. -/
theorem FSetup.reach_fwd (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} (hr : Reach Ω ρ) :
    Reach Ω' (lG π ρ) ∧ (ρ = π → Reach Ω' π) := by
  have hR : ∀ w, FRel ℓ v w w := fun _ => .refl rfl
  have hloan : Reach Ω' π → Reach Ω' (lG π π) := fun hπ => by
    rw [lG_self]
    exact .child hπ h.newSL (.shrLoan rfl rfl (.base rfl rfl)) (by simp) rfl
  have fin : ∀ t, (Reach Ω' (lG π t) ∨ t = π) → (t = π → Reach Ω' π) →
      Reach Ω' (lG π t) ∧ (t = π → Reach Ω' π) := by
    intro t h1 h2
    rcases h1 with h1 | h1
    · exact ⟨h1, h2⟩
    · subst h1
      exact ⟨hloan (h2 rfl), h2⟩
  have snoc : ∀ (a : LLBC.Path) (e : LLBC.PathElem), Reach Ω' (lG π a ++ [e]) →
      (a ++ [e] ≠ π → Reach Ω' (lG π (a ++ [e]))) ∧ (a ++ [e] = π → Reach Ω' π) := by
    intro a e hre
    refine ⟨fun hne => ?_, fun he => ?_⟩
    · rcases reloc_snoc π (π ++ [LLBC.PathElem.loan]) a e with he' | he'
      · show Reach Ω' (reloc π (π ++ [LLBC.PathElem.loan]) (a ++ [e]))
        rw [he']
        exact hre
      · exact absurd he' hne
    · have hna : ¬ π.IsPrefix a := by
        rw [← he]
        exact not_isPrefix_of_strict rfl (by simp)
      have hg : lG π a = a := lG_of_not hna
      rw [hg, he] at hre
      exact hre
  induction hr with
  | @root ρ₀ i x u hget hρ =>
      subst hρ
      obtain ⟨u', hget'⟩ := EnvSkel.get_fwd h.envSkel hget
      have hr' : Reach Ω' ⟨i, []⟩ := .root hget' rfl
      by_cases hπ : π = ⟨i, []⟩
      · subst hπ
        exact ⟨hloan hr', fun _ => hr'⟩
      · have hna : ¬ π.IsPrefix ⟨i, []⟩ := fun hp => hπ (by
          obtain ⟨hpos, hpr⟩ := hp
          obtain ⟨j, P⟩ := π
          simp only at hpos hpr
          subst hpos
          rw [List.prefix_nil.mp hpr])
        rw [lG_of_not hna]
        exact ⟨hr', fun he => absurd he.symm hπ⟩
  | @child ρ₁ ρ₂ x w e _ hread hstep he hρ ih =>
      subst hρ
      obtain ⟨u, hu, hroot⟩ := h.newRead hread
      obtain ⟨w', hw'⟩ := hroot.step_fwd hstep
      have hre : Reach Ω' (lG π ρ₁ ++ [e]) := .child ih.1 hu hw' he rfl
      obtain ⟨h1, h2⟩ := snoc ρ₁ e hre
      by_cases hne : ρ₁ ++ [e] = π
      · exact fin _ (.inr hne) h2
      · exact fin _ (.inl (h1 hne)) h2
  | @mutLoan ρ₁ ρ_b ρ₂ ℓ' τ w _ hread hb hρ ih =>
      subst hρ
      obtain ⟨u, hu, hroot⟩ := h.newRead hread
      have hu' := hroot.leaf_fwd rfl
      subst hu'
      obtain ⟨ub, hub, hrootb⟩ := h.newRead hb
      obtain ⟨w', hw', _⟩ := hrootb.mutBorrow_fwd hR
      subst hw'
      have hre : Reach Ω' (lG π ρ_b ++ [LLBC.PathElem.deref]) := .mutLoan ih.1 hu hub rfl
      obtain ⟨h1, h2⟩ := snoc ρ_b _ hre
      by_cases hne : ρ_b ++ [LLBC.PathElem.deref] = π
      · exact fin _ (.inr hne) h2
      · exact fin _ (.inl (h1 hne)) h2
  | @cyclicMutLoan ρ₁ ρ_b ρ₂ ℓ' τ τ_b w _ hread hb hρ ih =>
      subst hρ
      obtain ⟨u, hu, hroot⟩ := h.newRead hread
      have hu' := hroot.leaf_fwd rfl
      subst hu'
      obtain ⟨ub, hub, hrootb⟩ := h.newRead hb
      obtain ⟨w', hw', _⟩ := hrootb.cyclicMutBorrow_fwd hR
      subst hw'
      have hre : Reach Ω' (lG π ρ_b ++ [LLBC.PathElem.cycle]) := .cyclicMutLoan ih.1 hu hub rfl
      obtain ⟨h1, h2⟩ := snoc ρ_b _ hre
      by_cases hne : ρ_b ++ [LLBC.PathElem.cycle] = π
      · exact fin _ (.inr hne) h2
      · exact fin _ (.inl (h1 hne)) h2
  | @shrBorrow ρ₁ ρ_l ρ₂ ℓ' τ w _ hread hl hρ ih =>
      subst hρ
      obtain ⟨u, hu, hroot⟩ := h.newRead hread
      have hu' := hroot.leaf_fwd rfl
      subst hu'
      obtain ⟨ul, hul, hrootl⟩ := h.newRead hl
      obtain ⟨w', hw'⟩ : ∃ w', ul = .shrLoan ℓ' w' := by
        cases hrootl with
        | refl hv => exact ⟨w, hv⟩
        | shrLoan hv hv' =>
            cases hv
            exact ⟨_, hv'⟩
        | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv
        | cyclicResLoan hv | box hv => cases hv
      subst hw'
      have hre : Reach Ω' (lG π ρ_l ++ [LLBC.PathElem.loan]) := .shrBorrow ih.1 hu hul rfl
      obtain ⟨h1, h2⟩ := snoc ρ_l _ hre
      by_cases hne : ρ_l ++ [LLBC.PathElem.loan] = π
      · exact fin _ (.inr hne) h2
      · exact fin _ (.inl (h1 hne)) h2
  | @resBorrow ρ₁ ρ_l ρ₂ ℓ' τ τ_f w _ hread hl hρ ih =>
      subst hρ
      obtain ⟨u, hu, hroot⟩ := h.newRead hread
      have hu' := hroot.leaf_fwd rfl
      subst hu'
      obtain ⟨ul, hul, hrootl⟩ := h.newRead hl
      obtain ⟨w', hw', _⟩ := hrootl.resLoan_fwd hR
      subst hw'
      have hre : Reach Ω' (lG π ρ_l ++ [LLBC.PathElem.loan]) := .resBorrow ih.1 hu hul rfl
      obtain ⟨h1, h2⟩ := snoc ρ_l _ hre
      by_cases hne : ρ_l ++ [LLBC.PathElem.loan] = π
      · exact fin _ (.inr hne) h2
      · exact fin _ (.inl (h1 hne)) h2
  | @cyclicResBorrow ρ₁ ρ_l ρ₂ ℓ' τ τ_f w _ hread hl hρ ih =>
      subst hρ
      obtain ⟨u, hu, hroot⟩ := h.newRead hread
      have hu' := hroot.leaf_fwd rfl
      subst hu'
      obtain ⟨ul, hul, hrootl⟩ := h.newRead hl
      obtain ⟨w', hw', _⟩ := hrootl.cyclicResLoan_fwd hR
      subst hw'
      have hre : Reach Ω' (lG π ρ_l ++ [LLBC.PathElem.loan]) := .cyclicResBorrow ih.1 hu hul rfl
      obtain ⟨h1, h2⟩ := snoc ρ_l _ hre
      by_cases hne : ρ_l ++ [LLBC.PathElem.loan] = π
      · exact fin _ (.inr hne) h2
      · exact fin _ (.inl (h1 hne)) h2

end Fresh

theorem VInv.shrBorrowStep {S : State} {tmp : String} {Ω Ω' : LLBC.Env} (hcl : S.Closed)
    {σ : IdSubst} (hn : NInv D S.heap S.env Ω σ) {π : LLBC.Path} {π_p : Path}
    {v_c : LLBC.Value} {v_p : Value} {ℓ : LLBC.LoanId} {τ τ_p : BC.Value}
    (hv : LLBC.EnvRead Ω π v_c) (hreach : Reach Ω π) (hloc : Loc S.env Ω σ π π_p)
    (hvp : HeapRead S.heap π_p v_p) (hlay : LayoutCompat D v_p v_c) (hτp : v_p.HasLayout D τ_p)
    (hfresh : Ω.FreshLoan ℓ) (hc : v_c.Compatible D τ)
    (hw : LLBC.EnvWrite Ω π (.shrLoan ℓ v_c) Ω') :
    ∃ φ, φ ∉ S.heap.dom ∧
      VInv D S tmp (S.heap.update φ (.value (.ptr π_p (.shrBorrow none τ_p)))) [.binding tmp φ]
        (Ω'.cons (.named tmp) (.shrBorrow ℓ τ)) := by
  have hF : FSetup D Ω Ω' π ℓ v_c := ⟨hn.env, hv, hfresh, hw⟩
  have hσℓ : σ.loan ℓ = none := by
    cases hσ : σ.loan ℓ with
    | none => rfl
    | some p =>
        exfalso
        obtain ⟨ρ, u, _, hu, hl⟩ := hn.used ℓ p hσ
        rcases hl with hl | hl
        · exact hF.not_old hu (loan_mem_loans hl)
        · exact hF.not_old hu (borrowOf_mem_loans hl)
  have henv' := hF.envInv
  have hsep' := hF.separated hn.sep
  have hrel' := hF.envRel hn.sep hn.rel hσℓ
  have h₁ : VInv D S tmp S.heap [] Ω' := VInv.init ⟨henv', hcl, _, hsep', hrel'⟩
  have hn' := NInv.of henv' hsep' hrel' h₁.bind
  have hreachπ : Reach Ω' π := (hF.reach_fwd hreach).2 rfl
  have hreachL : Reach Ω' (π ++ [LLBC.PathElem.loan]) := by
    have := (hF.reach_fwd hreach).1
    rwa [lG_self] at this
  have hused : Used Ω' ℓ := ⟨π, _, hreachπ, hF.newSL, .inl rfl⟩
  have hσ' : (normσ Ω' (freshσ S.env Ω σ π ℓ)).loan ℓ = some π_p := by
    rw [normσ_loan_of_used hused]
    exact freshσ_self_of_loc hn.sep hloc
  have hpτ : BC.Compat D τ_p τ := by
    obtain ⟨τl, τr, hlv, hlr, hc₁⟩ := hlay
    obtain ⟨τc, hτc, hc₂⟩ := hc
    have hτc' : v_c.layout D = some τc := hτc
    rw [hτp] at hlv
    cases hlv
    rw [hlr] at hτc'
    cases hτc'
    exact .trans hc₁ hc₂
  have hsl : ∀ ρ_l x, LLBC.EnvRead Ω' ρ_l x → loan x = some ℓ → ρ_l = π ∧ x = .shrLoan ℓ v_c := by
    intro ρ_l x hx hlo
    have he := henv'.loanUnique _ _ _ _ ℓ hx hF.newSL hlo rfl
    subst he
    exact ⟨rfl, LLBC.EnvRead.deterministic hx hF.newSL⟩
  have hsb : ∀ {X : LLBC.PathElems} {ℓ' : LLBC.LoanId} {τ' : BC.Value},
      LLBC.Read (.shrBorrow ℓ τ) X (.shrBorrow ℓ' τ') → ℓ' = ℓ ∧ τ' = τ := by
    intro X ℓ' τ' hX
    cases hX with
    | base _ he =>
        cases he
        exact ⟨rfl, rfl⟩
    | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
    | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
  obtain ⟨φ, hφ, hvi⟩ := h₁.push hn' (w := .shrBorrow ℓ τ)
    (v_l := .ptr π_p (.shrBorrow none τ_p)) (.shrBorrow rfl)
    (.intro ⟨.shrBorrow LLBC.erasedLifetime τ, by simp [LLBC.Value.layout]⟩
      (fun _ hu => by cases hu) trivial)
    (fun _ => .shrBorrow (n := 0) rfl rfl rfl hσ' (fun ρ_l v_r hsl' => by
        obtain ⟨_, hx⟩ := hsl _ _ hsl' rfl
        cases hx
        exact .intro hvp ⟨τ_p, hτp, hpτ⟩ (.zero rfl))
      ⟨.shrBorrow none τ_p, .shrBorrow LLBC.erasedLifetime τ, by simp [Value.layout],
        by simp [LLBC.Value.layout], .shrBorrow (α := none) rfl rfl hpτ⟩)
    (fun X ℓ' τ' hX ρ_l x hx hlo => by
      obtain ⟨rfl, rfl⟩ := hsb hX
      obtain ⟨_, rfl⟩ := hsl _ _ hx hlo
      exact ⟨v_c, rfl, hc⟩)
    (fun X ℓ' τ' hX ρ_l u hu => by
      obtain ⟨rfl, rfl⟩ := hsb hX
      obtain ⟨rfl, _⟩ := hsl _ _ hu rfl
      exact hreachL)
    (by
      intro i hi
      simp only [Value.ids_ptr, Finset.mem_singleton] at hi
      subst hi
      exact hvp.mem_dom)
  exact ⟨φ, hφ, hvi⟩

end BorrowCheck.PL.Sim

end

module

public import BorrowCheck.LLBCA.Proofs.RawRepresentationPaths
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas


@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvEqModComp.lookup {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : EnvEqModComp D Ω Ω') (i : Nat) :
    Option.Rel (EqModComp D) (Ω.lookup i) (Ω'.lookup i) := by
  induction h generalizing i with
  | empty hΩ hΩ' =>
      subst hΩ; subst hΩ'
      simp only [Env.lookup, Env.bindings, List.filterMap_nil, List.getElem?_nil, Option.map_none]
      exact .none
  | frame hΩ hr hΩ' ih =>
      subst hΩ; subst hΩ'
      simpa only [Env.lookup, Env.bindings, Env.pushFrame, List.filterMap_cons_none] using ih i
  | binding hΩ hv hr hΩ' ih =>
      subst hΩ; subst hΩ'
      cases i with
      | zero =>
          simpa only [Env.lookup, Env.bindings, List.filterMap_cons,
            List.getElem?_cons_zero, Option.map_some] using Option.Rel.some hv
      | succ i =>
          simpa only [Env.lookup, Env.bindings, List.filterMap_cons,
            List.getElem?_cons_succ] using ih i

theorem EnvRead.raw_repr {D : BC.DeclCtx} {Ω Ω' : Env}
    (hR : ∀ i, Option.Rel (EqModComp D) (Ω.lookup i) (Ω'.lookup i))
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ EqModComp D v w := by
  cases hr with
  | base hl hr =>
      have h := hR π.pos
      rw [hl] at h
      cases hl' : Ω'.lookup π.pos with
      | none => rw [hl'] at h; cases h
      | some w =>
          rw [hl'] at h
          cases h with
          | some hs =>
              obtain ⟨u, hu, hrel⟩ := hs.read hr
              exact ⟨u, .base hl' hu, hrel⟩

theorem EnvRead.raw_repr_back {D : BC.DeclCtx} {Ω Ω' : Env}
    (hR : ∀ i, Option.Rel (EqModComp D) (Ω.lookup i) (Ω'.lookup i))
    {π : Path} {w : Value} (hr : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ EqModComp D v w := by
  cases hr with
  | base hl hr =>
      have h := hR π.pos
      rw [hl] at h
      cases hl' : Ω.lookup π.pos with
      | none => rw [hl'] at h; cases h
      | some v =>
          rw [hl'] at h
          cases h with
          | some hs =>
              obtain ⟨u, hu, hrel⟩ := hs.read_back hr
              exact ⟨u, .base hl' hu, hrel⟩

/-- The lifetime set stored in a cyclic value, if any. -/
def Value.cyclicSet? : Value → Option BC.LftSet
  | .cyclicMutLoan _ _ Α_c _ _ _ | .cyclicMutBorrow _ Α_c _ _ _ _ _ _
  | .cyclicResLoan _ _ Α_c _ _ _ _ _ | .cyclicResBorrow _ Α_c _ _ _ _ _ _ => some Α_c
  | _ => none

/-- Compatible annotation changes keep the stored set of a cyclic value
    (`EqModComp`'s cyclic rules keep `Α_c` on both sides).

    This is what the weak simulation invariant needs: `Env.ClosedCycles` and
    `Env.WeakWellFormed` pair a cyclic loan with its cyclic borrow *at the same
    stored set*, so a refinement must not move the two sets apart. -/
theorem EqModComp.cyclicSet?_eq {D : BC.DeclCtx} {v w : Value}
    (h : EqModComp D v w) : v.cyclicSet? = w.cyclicSet? := by
  cases h with
  | lit hv hw => subst hv; subst hw; rfl
  | var hv _ hw => subst hv; subst hw; rfl
  | tuple hv _ hw => subst hv; subst hw; rfl
  | box hv _ hw => subst hv; subst hw; rfl
  | mutLoan hv _ _ hw => subst hv; subst hw; rfl
  | mutBorrow hv _ _ hw => subst hv; subst hw; rfl
  | deadMutBorrow hv _ _ _ hw => subst hv; subst hw; rfl
  | cyclicMutLoan hv _ _ hw => subst hv; subst hw; rfl
  | cyclicMutBorrow hv _ _ _ hw => subst hv; subst hw; rfl
  | pinnedMutBorrow hv _ _ _ hw => subst hv; subst hw; rfl
  | virtualMutLoan hv _ _ _ hw => subst hv; subst hw; rfl
  | fakeMutLoan hv _ hw => subst hv; subst hw; rfl
  | fnPtr hv _ hw => subst hv; subst hw; rfl
  | shrLoan hv _ hw => subst hv; subst hw; rfl
  | shrBorrow hv _ _ hw => subst hv; subst hw; rfl
  | deadShrBorrow hv _ _ hw => subst hv; subst hw; rfl
  | resBorrow hv hw => subst hv; subst hw; rfl
  | activatedResBorrow hv hw => subst hv; subst hw; rfl
  | cyclicResBorrow hv hw => subst hv; subst hw; rfl
  | resLoan hv hw => subst hv; subst hw; rfl
  | activatedResLoan hv hw => subst hv; subst hw; rfl
  | cyclicResLoan hv hw => subst hv; subst hw; rfl
  | adt hv _ _ _ _ _ _ _ _ _ _ _ _ hw => subst hv; subst hw; rfl
  | variants hv hw _ _ _ | variantsCons hv hw _ _ _ => subst hv; subst hw; rfl
  | bot hv _ _ hw => subst hv; subst hw; rfl
  | ifThenElse hv hw => subst hv; subst hw; rfl

theorem Env.WeakWellFormed.raw_repr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hs : Ω.WeakWellFormed D Δ Γ)
    (hR : ∀ i, Option.Rel (EqModComp D) (Ω.lookup i) (Ω'.lookup i)) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have hl : Ω'.lookup i = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
    obtain ⟨v, hv, hr⟩ :=
      (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl)).raw_repr_back hR
    exact (hr.weak_compat hs.declsWf (hs.read hv)).1
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨v₁, h₁, hR₁⟩ := hr'.raw_repr_back hR
    exact hs.loanUnique h₀ h₁ (hR₀.ids.1.trans hid) (hR₁.ids.1.trans hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨v₁, h₁, hR₁⟩ := hr'.raw_repr_back hR
    exact hs.borrowUnique h₀ h₁ (hR₀.ids.2.trans hid) (hR₁.ids.2.trans hid')
  · intro π vis ℓ α₀ α τ ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨tf₀, ts₀, rfl, htf⟩ := hR₀.invert_back
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := hs.mlToMb h₀
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
      obtain ⟨tp', vc', rfl, htp, hchild⟩ := hRb.invert
      exact ⟨π_b, β₀, β, tp₀, tp', vc', .inl hb', htf.symm.trans (hc.trans htp)⟩
    · obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
      obtain ⟨tp', tc', vc', rfl, htp, htc, hchild⟩ := hRb.invert
      exact ⟨π_b, β₀, β, tp₀, tp', vc', .inr ⟨tc', hb'⟩, htf.symm.trans (hc.trans htp)⟩
  · intro π ℓ β₀ β tp₀' tp vc hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨tp₀, vc₀, rfl, htp, hchild⟩ := hR₀.invert_back
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨vl, hl', hRl⟩ := hl.raw_repr hR
    obtain ⟨tf', ts', rfl, htf, hts⟩ := hRl.invert
    exact ⟨π_l, vis, α₀, α, tf', ts', hl', htf.symm.trans (hc.trans htp)⟩
  · intro π vis ℓ Α_c α tf ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    have hA₀ := hR₀.cyclicSet?_eq
    obtain ⟨A₀, tf₀, ts₀, rfl, htf⟩ := hR₀.invert_back
    obtain rfl : A₀ = Α_c := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
    have hA₁ := hRb.cyclicSet?_eq
    obtain ⟨A₁, tp', tc', vc', rfl, htp, htc, hchild⟩ := hRb.invert
    obtain rfl : A₁ = A₀ := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₁.symm
    have hcomp := (hchild.weak_compat hs.declsWf (hs.read hb).2.2.1).2
    exact ⟨π_b, β, tp₀, tp', tc₀, tc', vc', hb', hcomp.symm.trans (hc.trans htf)⟩
  · intro π ℓ Α_c β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    have hA₀ := hR₀.cyclicSet?_eq
    obtain ⟨A₀, tp₀, tc₀, vc₀, rfl, htp, htc, hchild⟩ := hR₀.invert_back
    obtain rfl : A₀ = Α_c := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨vl, hl', hRl⟩ := hl.raw_repr hR
    have hA₁ := hRl.cyclicSet?_eq
    obtain ⟨A₁, tf', ts', rfl, htf, hts⟩ := hRl.invert
    obtain rfl : A₁ = A₀ := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₁.symm
    have hcomp := (hchild.weak_compat hs.declsWf (hs.read h₀).2.2.1).2
    exact ⟨π_l, vis, α, tf', ts', hl', hcomp.symm.trans (hc.trans htf)⟩

  · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l
      p_l p_b f_l f_b₀ f_b ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hRl⟩ := hl.raw_repr_back hR
    obtain ⟨vb, hb₀, hRb⟩ := hb.raw_repr_back hR
    obtain ⟨p₀, c₀, f₀, ts₀, rfl, hp, hf, hchild⟩ := hRl.invert_back
    obtain ⟨p₁, ts₁, f₁, rfl, hp', hf'⟩ := hRb.invert_back
    exact hf.symm.trans ((hs.rlRbCompat hl₀ hb₀).trans hf')
  · intro π_l π_b vis ℓ Α_c β_l₀ β_b₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hRl⟩ := hl.raw_repr_back hR
    obtain ⟨vb, hb₀, hRb⟩ := hb.raw_repr_back hR
    have hAl := hRl.cyclicSet?_eq
    have hAb := hRb.cyclicSet?_eq
    obtain ⟨Al, f₀, ts₀, c₀, rfl, hf, hchild⟩ := hRl.invert_back
    obtain ⟨Ab, f₁, p₁, ts₁, rfl, hp, hf'⟩ := hRb.invert_back
    obtain rfl : Al = Α_c := by simpa only [Value.cyclicSet?, Option.some.injEq] using hAl
    obtain rfl : Ab = Al := by simpa only [Value.cyclicSet?, Option.some.injEq] using hAb
    exact hf.symm.trans ((hs.crlCrbCompat hl₀ hb₀).trans hf')

theorem Env.ClosedCycles.raw_repr {D : BC.DeclCtx} {Ω Ω' : Env}
    (hs : Ω.ClosedCycles)
    (hR : ∀ i, Option.Rel (EqModComp D) (Ω.lookup i) (Ω'.lookup i)) :
    Ω'.ClosedCycles := by
  constructor
  · intro π vis ℓ Α_c α tf ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    have hA₀ := hR₀.cyclicSet?_eq
    obtain ⟨A₀, tf₀, ts₀, rfl, htf⟩ := hR₀.invert_back
    obtain rfl : A₀ = Α_c := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hpre⟩ := hs.1 h₀
    obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
    have hA₁ := hRb.cyclicSet?_eq
    obtain ⟨A₁, tp', tc', vc', rfl, htp, htc, hchild⟩ := hRb.invert
    obtain rfl : A₁ = A₀ := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₁.symm
    exact ⟨π_b, β, tp₀, tp', tc₀, tc', vc', hb', hpre⟩
  · intro π ℓ Α_c β₀ β f₀' f p ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    have hA₀ := hR₀.cyclicSet?_eq
    obtain ⟨A₀, f₀, p₀, ts₀, rfl, hp, hf⟩ := hR₀.invert_back
    obtain rfl : A₀ = Α_c := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hpre⟩ := hs.2 h₀
    obtain ⟨vl, hl', hRl⟩ := hl.raw_repr hR
    have hA₁ := hRl.cyclicSet?_eq
    obtain ⟨A₁, f_l', ts_l', c', rfl, hfl, hts, hchild⟩ := hRl.invert
    obtain rfl : A₁ = A₀ := by simpa only [Value.cyclicSet?, Option.some.injEq] using hA₁.symm
    exact ⟨π_l, vis, β_l, f_l', ts_l', c', hl', hpre⟩

theorem EnvEqModComp.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvEqModComp D Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ) :
    Ω'.WeakWellFormed D Δ Γ :=
  hs.raw_repr h.lookup

theorem EnvEqModComp.closedCycles {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : EnvEqModComp D Ω Ω') (hs : Ω.ClosedCycles) : Ω'.ClosedCycles :=
  hs.raw_repr h.lookup

end BorrowCheck.LLBCA

end

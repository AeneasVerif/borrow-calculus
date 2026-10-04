module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViews

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility follows from preserved shapes and the two genuine local
    well-formedness facts, not from an assumed ordinary subtype. -/
theorem CurrentViews.compatType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γwf : BC.LftCtx} {S : SymbolFacts} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : CurrentViews D Γ_s v w)
    (hv : v.WellFormed D Δ Γwf S Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf S Α₁ allow₁)
    (hc : CompatType D v τ) : CompatType D w τ := by
  have hold : BC.Compat D v.toBC τ := hc
  have hτ := (BC.Compat.wellFormed_iff hD hold).mp hv.toBC
  exact BC.Compat.ofShape hw.toBC hτ (h.toBC_shape.trans hold.toShape)

/-- All old shared typings survive checked current-view changes. The spine
    context is independent of both the typing context and the local WF context. -/
theorem CurrentViews.sharedSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γ Γwf : BC.LftCtx} {S : SymbolFacts} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Value}
    (hD : D.WellFormed) (hrel : CurrentViews D Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf S Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf S Α₁ allow₁)
    (h : SharedSubtypeVT D Δ Γ S v σ) : SharedSubtypeVT D Δ Γ S w σ := by
  induction h generalizing w Γwf Α₀ Α₁ allow₀ allow₁ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hrel hsrc hw)
  | resBorrowDeadRight ht hi ih =>
      exact .resBorrowDeadRight ht (ih hrel hsrc hw)
  | resLoan hv ha hb hp hc hm hs hwt ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .resLoan rfl ha hb hp hc hm hs hwt
  | resBorrow hv ha hb hm hf hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .resBorrow rfl ha hb hm hf hs hwt
  | cyclicResLoan hv hb hm hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicResLoan rfl hb hm hs hwt
  | cyclicResBorrow hv ht hb hm hf hc hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicResBorrow rfl ht hb hm hf hc hwt
  | activatedResLoan hv ht hd hp hc hwt hl ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .activatedResLoan rfl ht hd hp hc hwt hl
  | activatedResBorrow hv ht hb ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .activatedResBorrow rfl ht hb
  | activatedResLoanSkip hv hi ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .activatedResLoanSkip rfl hi
  | activatedResBorrowSkip hv hi ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .activatedResBorrowSkip rfl hi
  | lit hv hσ hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .lit rfl hσ hs
  | var hv hσ hx =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .var rfl hσ hx
  | tuple hv hσ hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.invert
      have hlen' := hr.forall₂.length_eq
      refine .tuple rfl hσ (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hri
        (Values.WellFormed.get hsrc i (by omega)) (Values.WellFormed.get hw i hi)
  | mutBorrow hv hσ hge hp hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrow rfl hσ hge hp (ih hr hsrc.2.2.1 hw.2.2.1)
  | cyclicMutBorrow hv hσ hge hp hc hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicMutBorrow rfl hσ hge hp hc hwt
  | deadMutBorrow hv hσ hge hp hc hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrow rfl hσ hge hp hc hwt
  | deadMutBorrowSkip hv hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrowSkip rfl hs
  | shrBorrow hv hσ hge hs hwt =>
      rw [hv] at hrel
      obtain ⟨τ', rfl, hc⟩ := hrel.invert
      exact .shrBorrow rfl hσ hge hs hwt
  | deadShrBorrow hv hσ hge hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadShrBorrow rfl hσ hge hs hwt
  | deadShrBorrowSkip hv hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadShrBorrowSkip rfl hs
  | mutLoan hv hge hmem hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .mutLoan rfl hge hmem hs hwt
  | virtualMutLoan hv hge hmem hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .virtualMutLoan rfl hge hmem hs hwt
  | cyclicMutLoan hv hmem hs hwt =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicMutLoan rfl hmem hs hwt
  | fakeMutLoan hv hσ hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoan rfl hσ hle (ih hr hsrc hw)
  | virtualMutLoanSkip hv hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .virtualMutLoanSkip rfl hs
  | fakeMutLoanSkip hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanSkip rfl (ih hr hsrc hw)
  | shrLoan hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .shrLoan rfl hσ (ih hr hsrc.2 hw.2)
  | box hv hσ hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .box rfl hσ (ih hr hsrc hw)
  | botBot hv hσ hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .botBot rfl hσ hc
  | botEnter hv hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .botEnter rfl hs
  | adt hv hσ hT hlenα hlenτ hc hm hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hσ hT hlenα hlenτ hc hm hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi)
  | cons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi)
  | bot hσ hc => exact .bot hσ (hrel.compatType hD hsrc hw hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .shrLoanLeft rfl (ih hr hsrc.2 hw.2)
  | mutLoanRight hσ hs ih => exact .mutLoanRight hσ (ih hrel hsrc hw)
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hrel hsrc hw)
  | mutBorrowDeadRight hσ hd hc =>
      exact .mutBorrowDeadRight hσ hd (hrel.compatType hD hsrc hw hc)
  | shrBorrowDeadRight hσ hd hc =>
      exact .shrBorrowDeadRight hσ hd (hrel.compatType hD hsrc hw hc)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hBC hwt ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ifThenElseTrue rfl ht hs hBC hwt
  | ifThenElseFalse hv ht hBC hs hwt ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ifThenElseFalse rfl ht hBC hs hwt
  | ifThenElseElim hv hs hBC ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ifThenElseElim rfl hs hBC
  | ifThenElseKnownElim hv hg hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ifThenElseKnownElim rfl hg hs
  | ifThenElseKnownIntroTrue ht hg hs hc hwt ih =>
      exact .ifThenElseKnownIntroTrue ht hg (ih hrel hsrc hw) hc hwt
  | ifThenElseKnownIntroFalse ht hg hs hc hwt ih =>
      exact .ifThenElseKnownIntroFalse ht hg (ih hrel hsrc hw) hc hwt

end BorrowCheck.LLBCA

end

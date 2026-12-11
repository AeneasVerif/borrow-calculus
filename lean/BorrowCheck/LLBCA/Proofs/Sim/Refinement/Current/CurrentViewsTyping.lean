module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViews
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility follows from preserved shapes and the two genuine local
    well-formedness facts, not from an assumed ordinary subtype. -/
theorem CurrentViews.compatType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γwf : BC.LftCtx} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (h : CurrentViews D Γ_s v w)
    (hv : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (hc : CompatType D v τ) : CompatType D w τ := by
  have hold : BC.Compat D v.toBC τ := hc
  have hτ := (BC.Compat.wellFormedL_iff hD hold).mp hv.toBC
  exact BC.Compat.ofShapeRec hw.toBC hτ (hw.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hold).mp (hv.weak hD).toBC_closed)
    (h.toBC_shape.trans hold.toShape)

/-- All old shared typings survive checked current-view changes. The spine
    context is independent of both the typing context and the local WF context. -/
theorem CurrentViews.sharedSubtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γ Γwf : BC.LftCtx} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Ty}
    (hD : D.WellFormed) (hrel : CurrentViews D Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (h : SharedSubtypeVT D Δ Γ v σ) : SharedSubtypeVT D Δ Γ w σ := by
  induction h generalizing w Γwf Α₀ Α₁ allow₀ allow₁ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      exact .resLoanDeadRight ht hd hp hf (ih hrel hsrc hw)
  | resBorrowRight ht hi ih =>
      exact .resBorrowRight ht (ih hrel hsrc hw)
  | resLoan hv ha hb hp hc hm hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .resLoan rfl ha hb hp hc hm hs
  | resBorrow hv ha hb hm hf hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .resBorrow rfl ha hb hm hf hs
  | cyclicResLoan hv hb hm hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicResLoan rfl hb hm hs
  | cyclicResBorrow hv ht hb hm hf hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicResBorrow rfl ht hb hm hf hc
  | activatedResLoan hv ht hd hp hc hl ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .activatedResLoan rfl ht hd hp hc hl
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
  | fnPtr hv hτ hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .fnPtr rfl hτ hs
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
      exact .mutBorrow rfl hσ hge hp (ih hr hsrc.2.2.2.1 hw.2.2.2.1)
  | cyclicMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicMutBorrow rfl hσ hge hp hc
  | pinnedMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .pinnedMutBorrow rfl hσ hge hp hc
  | deadMutBorrow hv hσ hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrow rfl hσ hge hp hc
  | shrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      obtain ⟨τ', rfl, hc⟩ := hrel.invert
      exact .shrBorrow rfl hσ hge hs
  | deadShrBorrow hv hσ hge hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadShrBorrow rfl hσ hge hs
  | mutLoan hv hge hmem hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .mutLoan rfl hge hmem hs
  | virtualMutLoan hv hge hmem hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .virtualMutLoan rfl hge hmem hs
  | cyclicMutLoan hv hmem hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicMutLoan rfl hmem hs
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
  | deadMutBorrowEnter hv hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrowEnter rfl hs
  | deadShrBorrowEnter hv hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadShrBorrowEnter rfl hs
  | @adt _ _ _ _ _ _ cons _ _ _ _ _ _ _ hv hσ hT hlenα hlenτ hc hm hη hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, ηs', ζ', φ', rfl, hr, hann⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      obtain ⟨rfl, rfl⟩ : ηs' = [] ∧ ζ' = none := by
        cases cons with
        | false => exact ⟨(hann rfl).1, (hann rfl).2.1⟩
        | true =>
            obtain ⟨_, _, _, _, _, _, hcw, _⟩ := hw
            exact ⟨(hcw rfl).1, (hcw rfl).2.1⟩
      refine .adt rfl hσ hT hlenα hlenτ hc hm hη hf (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hri
        (Values.WellFormed.get hsrc.adt_values i (by omega))
        (Values.WellFormed.get hw.adt_values i hi)
  | @cons _ _ _ _ _ cons _ _ _ _ _ _ hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, ηs', ζ', φ', rfl, hr, hann⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      obtain ⟨rfl, rfl⟩ : ηs' = [] ∧ ζ' = none := by
        cases cons with
        | false => exact ⟨(hann rfl).1, (hann rfl).2.1⟩
        | true =>
            obtain ⟨_, _, _, _, _, _, hcw, _⟩ := hw
            exact ⟨(hcw rfl).1, (hcw rfl).2.1⟩
      refine .cons rfl hσ hlenτ hc (hlen'.symm.trans hlen) ?_
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hri
        (Values.WellFormed.get hsrc.adt_values i (by omega))
        (Values.WellFormed.get hw.adt_values i hi)
  | folded hv hne hs =>
      rw [hv] at hrel
      obtain ⟨ws, ηs', ζ', φ', rfl, -, hann⟩ := hrel.adt
      obtain ⟨rfl, rfl, rfl⟩ := hann rfl
      exact .folded rfl hne hs
  | variants hv hσ hT hlenτ hc hV hlk hlen hs hσ' hlenm hcm ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .variants rfl hσ hT hlenτ hc hV hlk hlen hs hσ' hlenm hcm
  | @consVariants _ _ _ _ _ _ cons _ _ _ _ _ _ _ _ hv hσ hT hlenτ hc hV hlk hlen hs hσ' hlenm
      hcm ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, ηs', ζ', φ', rfl, hr, hann⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      obtain ⟨rfl, rfl⟩ : ηs' = [] ∧ ζ' = none := by
        cases cons with
        | false => exact ⟨(hann rfl).1, (hann rfl).2.1⟩
        | true =>
            obtain ⟨_, _, _, _, _, _, hcw, _⟩ := hw
            exact ⟨(hcw rfl).1, (hcw rfl).2.1⟩
      refine .consVariants rfl hσ hT hlenτ hc hV hlk (hlen'.symm.trans hlen) ?_ hσ' hlenm hcm
      intro i hi
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hri
        (Values.WellFormed.get hsrc.adt_values i (by omega))
        (Values.WellFormed.get hw.adt_values i hi)
  | variantsAdt hv hσ hT hlenα hlenτ hc hm hex hf hlen hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .variantsAdt rfl hσ hT hlenα hlenτ hc hm hex hf hlen hs
  | variantsCons hv hσ hlenτ hc hlen hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .variantsCons rfl hσ hlenτ hc hlen hs
  | bot hσ hc => exact .bot hσ (hrel.compatType hD hsrc hw hc)
  | mutBorrowDeadRight hσ hd hc =>
      exact .mutBorrowDeadRight hσ hd (hrel.compatType hD hsrc hw hc)
  | shrBorrowDeadRight hσ hd hc =>
      exact .shrBorrowDeadRight hσ hd (hrel.compatType hD hsrc hw hc)
  | shrLoanLeft hv hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .shrLoanLeft rfl (ih hr hsrc.2 hw.2)
  | mutLoanRight hσ hs ih => exact .mutLoanRight hσ (ih hrel hsrc hw)
  | shrLoanRight hσ hs ih => exact .shrLoanRight hσ (ih hrel hsrc hw)
  | symbolicElim hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ifThenElseTrue rfl ht hs hi
  | ifThenElseFalse hv ht hi hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ifThenElseFalse rfl ht hi hs

end BorrowCheck.LLBCA

end

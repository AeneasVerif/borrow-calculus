module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViews

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility follows from preserved shapes and the two genuine local
    well-formedness facts, not from an assumed ordinary subtype. -/
theorem CurrentViews.compatType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_s Γwf : LftCtx} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : CurrentViews D Γ_s v w)
    (hv : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (hc : CompatType D v τ) : CompatType D w τ := by
  have hold : BC.Compat D v.toBC τ := hc
  have hτ := (BC.Compat.wellFormedL_iff hD hold).mp hv.toBC
  exact BC.Compat.ofShapeRec hw.toBC hτ (hw.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hold).mp (hv.weak hD).toBC_closed)
    (h.toBC_shape.trans hold.toShape)

/-- All old bounded shared typings survive checked current-view changes. The spine
    context is independent of both the typing context and the local WF context. -/
theorem CurrentViews.sharedSubtype {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)}
    {Γ_s Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode} {Α₀ Α₁ : BC.LftSet} {allow₀ allow₁ : Bool}
    {v w : Value} {σ : BC.Value}
    (hD : D.WellFormed) (hrel : CurrentViews D Γ_s v w)
    (hsrc : v.WellFormed D Δ Γwf Α₀ allow₀)
    (hw : w.WellFormed D Δ Γwf Α₁ allow₁)
    (h : SharedSubtypeVTB D Δ U Γ m v σ) : SharedSubtypeVTB D Δ U Γ m w σ := by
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
  | resLoanExists hv hmE hμ hμU ha hb hp hc hmem hs ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .resLoanExists rfl hmE hμ hμU ha hb hp hc hmem hs
  | resBorrowExists hv hmE ha hb hmem hp hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .resBorrowExists rfl hmE ha hb hmem hp hs
  | cyclicResLoanExists hv hmE hb hmem hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicResLoanExists rfl hmE hb hmem hs
  | cyclicResBorrowExists hv ht hmE hb hmem hp hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicResBorrowExists rfl ht hmE hb hmem hp hs
  | mutBorrowExists hv hσ hmE hγ hβ hp hc hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .mutBorrowExists rfl hσ hmE hγ hβ hp (ih hr hsrc.2.2.2.1 hw.2.2.2.1) hs
  | cyclicMutBorrowExists hv hσ hmE hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .cyclicMutBorrowExists rfl hσ hmE hge hp hc
  | deadMutBorrowExists hv hσ hmE hge hp hc =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .deadMutBorrowExists rfl hσ hmE hge hp hc
  | mutLoanExists hv hmE hge hmem hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .mutLoanExists rfl hmE hge hmem hs
  | virtualMutLoanExists hv hmE hge hmem hs =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .virtualMutLoanExists rfl hmE hge hmem hs
  | fakeMutLoanExists hv hσ hmE hle hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨c, rfl, hr⟩ := hrel.invert
      exact .fakeMutLoanExists rfl hσ hmE hle (ih hr hsrc hw)
  | adtView hv hσ hmE hT hlenα hlenτ hc hn hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      refine .adtView rfl hσ hmE hT hlenα hlenτ hc hn hf (hlen'.symm.trans hlen) ?_
      intro i hi hi'
      have hri := hr.forall₂.get (by omega) hi
      exact ih i (by omega) hi' hri
        (Values.WellFormed.get hsrc.2.1 i (by omega))
        (Values.WellFormed.get hw.2.1 i hi)
  | mutLoanRightExists hσ hmE hs hb ih =>
      exact .mutLoanRightExists hσ hmE (ih hrel hsrc hw) hb
  | resBorrowRightExists hσ hmE hs hb ih =>
      exact .resBorrowRightExists hσ hmE (ih hrel hsrc hw) hb
  | lower hmE hle hU hs ih =>
      exact .lower hmE hle hU (ih hrel hsrc hw)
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
  | ghost hv hi ih =>
      rw [hv] at hrel
      rw [hrel.invert]
      exact .ghost rfl hi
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
  | adt hv hσ hT hlenα hlenτ hc hn hη hηρ hf hlen hs ih =>
      rw [hv] at hrel hsrc
      obtain ⟨ws, rfl, hr⟩ := hrel.adt
      have hlen' := hr.forall₂.length_eq
      refine .adt rfl hσ hT hlenα hlenτ hc hn hη hηρ hf (hlen'.symm.trans hlen) ?_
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

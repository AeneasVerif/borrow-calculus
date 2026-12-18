module

public import BorrowCheck.BL.Typing.RuleBorrowI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Sem.ResOwnerI
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Typing.RuleShrLoanI
public import BorrowCheck.BL.Typing.RuleAddrI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: `Rv-ReservedBorrow`: the owner holds its key in the mode `own` (`reserveRG`). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp stateInterp curEnv pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

local notation "T" => tProp GF CI

/-- `Rv-ReservedBorrow` at the level of values, for a funded content below its promise and a funded final type, at
    a type with a cell at its head or at a quiet walk. -/
theorem semRvV_resBorrow [IslandsSeatLive GF CI interpI] (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ_p τ_c τ_f : Ty} {π : Path} {α β : Lifetime}
    (hpc : Compat D τ_p τ_c) (hp : O.ok Γ Ω p .mut τ_c π) (hα : LftLive Γ α) (hl : LftLe Γ (some α) (some β))
    (hcf : Compat D τ_p τ_f)
    (hw : Env.Write Ω π (.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f) Ω') :
    SemRvVFI GF D Δ Γ Ω (.resBorrow p) (.resBorrow (some (LftVar.free α)) τ_p (some (LftVar.free β)) τ_f) Ω' := by
  intro E σ ι F J hA hJ hok hn S
  have hwc : τ_c.WellFormed D Δ := Inv.placeProj_wf hok.wf (O.toBC hp)
  have hfp : τ_p.WellFormed D Δ := hpc.wf_bwd PLDecls.wf hwc
  have hwf' : Env.WellFormed D Δ Ω' := Inv.write_wf PLDecls.wf hok.wf (O.toBC hp)
    (.resLoan (α := some _) (β := some _) rfl hpc (hpc.symm.trans hcf) .refl) hw
  have hpcs : τ_p.shape = τ_c.shape := hpc.toShape
  have hshf : τ_c.shape = τ_f.shape := hpcs.symm.trans hcf.toShape
  have hlyL : ι.layoutOf (.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f) = ι.layoutOf τ_c := by
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  have hshL : (Ty.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f).shape = τ_c.shape := by
    simp [Ty.shape]
  have eL : shareIn ι (.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f) =
      .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.life .none (ι.lft (some β)) (shareIn ι τ_f)) := by
    rw [shareIn_resLoan hshf]; rfl
  have hlp : ι.layoutOf τ_p = ι.layoutOf τ_c := layoutOf_eq hpcs
  have eB : shareIn ι (.resBorrow (some (LftVar.free α)) τ_p (some (LftVar.free β)) τ_f) =
      .ptr (.mutBorrow (ι.shapeOf τ_f) (ι.shapeOf τ_c))
      (.life .none (ι.lft (some α)) (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f)) (ι.lft (some β))
        (.none (ι.layoutOf τ_c)))) := by
    rw [shareIn_resBorrow, shapeOf_eq hpcs, hlp]
    rfl
  have hsub : (Rvalue.resBorrow p).subst σ = .resBorrow p := by simp [Rvalue.subst]
  rw [hsub]
  iintro ⟨#HF, HS, Hcur, Hcl⟩
  imod (envFocusAddr O hX (.inl rfl) hp hok hA hJ hn S) $$ [HS Hcur Hcl] with ⟨HS, Hcur, Hcl⟩
  · iframe HS Hcur Hcl; iexact HF
  ihave Hcl := clG_mono (Q := iprop(∃ a : PLoc × IProp GF × Option ℚ,
      Timed.liftI iprop(⌜AddrAt D S p (ι.layoutOf τ_c) a.1⌝) ∗
      Timed.liftI (Mem.laid a.1 (ι.layoutOf τ_c)) ∗ Timed.liftI a.2.1 ∗
      (ownL a.2.2 (shareIn ι τ_c) a.1 ∗ (∀ (τn : Ty) (Ω'' : Env), ⌜Env.Write Ω π τn Ω'' ∧
        ι.layoutOf τn = ι.layoutOf τ_c ∧ τn.shape = τ_c.shape⌝ → Timed.liftI a.2.1 -∗
        RawI.ownO a.2.2 (shareIn ι τn) a.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω'')) ∗ J))) (by
      iintro ⟨⟨%ℓ', %X, %g, %had, HLd, HX, HO, HB⟩, HJ⟩
      iexists (ℓ', X, g)
      isplitl []
      · iapply (Timed.liftI_mono (pure_intro (φ := AddrAt D S p (ι.layoutOf τ_c) ℓ') had :
          (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
        iempintro
      iframe) $$ Hcl
  ihave ⟨%a, Hcl⟩ := clG_exists hX $$ Hcl
  obtain ⟨ℓ', X, g⟩ := a
  icases clG_embed.mp $$ Hcl with ⟨Had, Hcl⟩
  icases clG_embed.mp $$ Hcl with ⟨#HLd, Hcl⟩
  icases clG_embed.mp $$ Hcl with ⟨HX, Hcl⟩
  icases Had with %⟨⟨v₀, hpl₀⟩, haddr⟩
  obtain ⟨-, hfit₀⟩ := haddr v₀ _ hpl₀
  obtain ⟨τ₁, ⟨τ₀, h0, -⟩, -, -⟩ := hfit₀
  ihave Hcl := clG_embed.mpr $$ [HX Hcl]
  · isplitl [HX]; iexact HX; iexact Hcl
  imodintro
  isplitr
  · ipureintro; exact .inr ⟨_, _, .resBorrow rfl hpl₀ h0 rfl rfl rfl⟩
  iintro %v %S₁ %hev
  cases hev with
  | @resBorrow p' v_p π' τ τP hrv hpl hlay hτ hv hS₁ =>
    cases hrv
    subst hτ hv hS₁
    obtain ⟨rfl, hfit⟩ := haddr v_p π' hpl
    obtain ⟨τ₂, ⟨τ₃, h3, hcmp⟩, hwf₂, hL⟩ := hfit
    obtain rfl : τ₃ = τP := Option.some.inj (h3.symm.trans hlay)
    have hwf := Compat.wf_bwd hcmp PLDecls.wf hwf₂
    have hlay' : layoutOf τ₃ = ι.layoutOf τ_c := (layoutOf_eq_of_compat hcmp).trans hL
    have hsh₃ : τ₃.shape = ι.shapeOf τ_c := Layout.ofShape_injective hlay'
    have hshp : ι.shapeOf τ_f = ι.shapeOf τ_c := shapeOf_eq hshf.symm
    have hF : Fits D (.ptr ℓ'.path (.mutBorrow none τ₃ τ₃))
        (.ptr (.mutBorrow (ι.shapeOf τ_f) (ι.shapeOf τ_c)) (ι.layoutOf τ_c)) := by
      have e : layoutOf (.mutBorrow none τ₃ τ₃) = .ptr (.mutBorrow (ι.shapeOf τ_f) (ι.shapeOf τ_c)) (ι.layoutOf τ_c) := by
        rw [← hlay', hshp, ← hsh₃]; simp [layoutOf, Ty.shape, Layout.ofShape]
      exact e ▸ fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) (.mutBorrow (α := none) rfl .refl hwf hwf)
    have hP : Mem.laid (GF := GF) ℓ' (ι.layoutOf τ_c) ⊢@{IProp GF} iprop(⌜Mem.IsPtr (GF := GF) (Loc := PLoc)
        (PL.Value.ptr ℓ'.path (.mutBorrow none τ₃ τ₃)) (.mutBorrow (ι.shapeOf τ_f) (ι.shapeOf τ_c)) ℓ'
        (Share.life .none (ι.lft (some α)) (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f)) (ι.lft (some β))
          (.none (ι.layoutOf τ_c))) : Share CAtom BCK BC.Shape).layout⌝ ∗
        Mem.laid (GF := GF) ℓ' (Share.life .none (ι.lft (some α)) (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f))
          (ι.lft (some β)) (.none (ι.layoutOf τ_c))) : Share CAtom BCK BC.Shape).layout) := by
      simp only [Share.layout]
      iintro #Hl
      isplitr
      · ipureintro; exact ⟨.mutBorrow none τ₃ τ₃, τ₃, rfl, hF, .inl ⟨none, τ₃, .refl⟩, hwf, hlay', fun _ h => by cases h⟩
      · iexact Hl
    have hU : (shareIn ι τ_f).layout = (shareIn ι τ_p).layout := by
      rw [layout_shareIn, layout_shareIn]; exact layoutOf_eq (hpcs.trans hshf).symm
    ihave Hcl := clG_openable (P := iprop(Timed.liftI X ∗ (ownL g (shareIn ι τ_c) ℓ' ∗ _ ∗ J))) hα $$ Hcl
    ihave Hcl := clG_incl hα hl $$ Hcl
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓ' (ι.layoutOf τ_c))).mpr $$ [HLd Hcl]
    · isplitl []; iexact HLd; iexact Hcl
    ihave Hcl := clG_mono (Q := upd iprop(ownVI (GF := GF) (shareIn ι (.resBorrow (some (LftVar.free α)) τ_p
        (some (LftVar.free β)) τ_f)) (.ptr ℓ'.path (.mutBorrow none τ₃ τ₃)) ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J)) (by
      iintro ⟨#HLd, #Hinc, #Ha, HX, HO, HB, HJ⟩
      ihave #Hb := (Timed.openable_incl (a := (ι.lft (some α)).atom) (b := (ι.lft (some β)).atom) : _ ⊢@{T} _) $$ [Ha Hinc]
      · isplitl []; iexact Ha; iexact Hinc
      unfold ownL
      icases HO with ⟨%l, %hg, HO⟩
      have hR := RawI.reserveRG (GF := GF) (Loc := PLoc) (C := shareIn ι τ_c) (P := shareIn ι τ_p) (U := shareIn ι τ_f)
        (a := ι.lft (some α)) (b := ι.lft (some β)) (ℓ := ℓ') (l := l) hU
      rw [layout_shareIn, hlp] at hR
      ihave HK := hR $$ [HO]
      · isplitl []; iexact HLd; isplitl []; iexact Ha; isplitl []; iexact Hb; isplitl []; iexact Hinc
        iexact HO
      imod HK with ⟨HOw, HRf⟩
      ihave HOw := ownG_ownO hg $$ HOw
      rw [← eL] at *
      ihave HE := HB $$ %(.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f) %Ω' %⟨hw, hlyL, hshL⟩ HX HOw
      imod HE
      imodintro
      iframe HE HJ
      rw [eB]
      iapply (ptr_val_intro (GF := GF) (τ := .life .none (ι.lft (some α)) (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f))
        (ι.lft (some β)) (.none (ι.layoutOf τ_c)))) (b := .mutBorrow (ι.shapeOf τ_f) (ι.shapeOf τ_c)) (ℓ' := ℓ') rfl)
      isplitl []
      · iapply (Timed.liftI_mono hP : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓ') (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓ')); iexact HRf) $$ Hcl
    imod clG_run $$ Hcl with Hcl
    imodintro
    iframe
  | _ => simp_all

theorem rv_resBorrow [IslandsSeatLive GF CI interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (ts : TypeSound D)
    (hX : ClExists GF CI interpI) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {p : Place}
    {τ_p τ_c τ_f : Ty} {π : Path} {α β : Lifetime}
    (e : rv = .resBorrow p) (hp : O.ok Γ Ω p .mut τ_c π) (hα : LftLive Γ α) (hl : LftLe Γ (some α) (some β))
    (hc : Compat D τ_p τ_c) (hcf : Compat D τ_p τ_f) (hvp : Ty.ValidLifetimes Γ τ_p) (hvf : Ty.ValidLifetimes Γ τ_f)
    (hw : Env.Write Ω π (.resLoan (some (LftVar.free α)) τ_p τ_c (some (LftVar.free β)) τ_f) Ω')
    (eτ : τ = .resBorrow (some (LftVar.free α)) τ_p (some (LftVar.free β)) τ_f) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  exact assign_tailF hD hX ts (.resBorrow rfl (O.toBC hp) hα hl hc hcf hvp hvf hw rfl)
    (semRvV_resBorrow O hX hc hp hα hl hcf hw)

end BorrowCheck.BL.RulesI

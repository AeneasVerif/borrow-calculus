module

public import BorrowCheck.BL.Typing.RuleShrFreshWI
public import BorrowCheck.BL.Typing.RuleSymI
public import BorrowCheck.BL.Sem.LdLoanEnvLoc
public import BorrowCheck.BL.Spec.LdLoanBC

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6 (`ldloan`): `Rv-SharedBorrow-Loan` at any place BC reaches at `noDerefShr`, shared loans crossed included:
    the shared loan at `p` is relent at its own lifetime by the fresh walk at the loan's type,
    the relent environment is the old one (`envOwnL_relend`), the share forgets the lender (`shrI_show`), is
    shortened to `β`, and the reader walks `P` (`SemPlaceRefI`). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]

local notation "T" => tProp GF CI

theorem envWrite_exists {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path}
    (h : Env.PlaceProj Γ Ω p k τ π) (τn : Ty) : ∃ Ω', Env.Write Ω π τn Ω' := by
  obtain ⟨-, hπ, -, hl, hp⟩ := h
  obtain ⟨τ', hw⟩ := write_any (tyPlaceProj_write_self hp) τn
  exact ⟨_, .base hπ rfl hl hw⟩

/-- `Rv-SharedBorrow-Loan` at any place BC reaches at `noDerefShr`, from the fresh walk at the loan's type: the
    loan relent at its own lifetime. -/
theorem semRvV_shrBorrowLoanEnter_ofWalk
   
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj}
    {α β : Lifetime}
    (hp : Env.PlaceProj Γ Ω p .noDerefShr (.shrLoan (some (LftVar.free α)) τ_l) π) (hβ : LftLive Γ β)
    (hl : LftGe Γ (some α) (some β)) (hτ : SemPlaceRefI GF D β Γ τ_l P τ π')
    (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) (.shrLoan (some (LftVar.free α)) τ_l)) Ω')
    (hWk : ShrWalk (GF := GF) (D := D) Δ Γ Ω Ω' p (.shrLoan (some (LftVar.free α)) τ_l) α) :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow (some (LftVar.free β)) τ) Ω := by
  intro E σ ι F J hA hJ hok hn S
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  have eL : shareIn ι (.shrLoan (some (LftVar.free α)) τ_l) = .life .show (ι.lft (some α)) (shareIn ι τ_l) := by
    rw [shareIn_shrLoan]; rfl
  have eB : shareIn ι (.shrBorrow (some (LftVar.free β)) τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))) := by
    rw [shareIn_shrBorrow]; rfl
  have hLl : ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l) = ι.layoutOf τ_l := by
    simp only [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  have hsub : (Rvalue.shrBorrow (p ++ P)).subst σ = .shrBorrow (p ++ P) := by simp [Rvalue.subst]
  have hpE := hp
  obtain ⟨hpx, hπ, hpos, hlook, hP⟩ := hp
  rename_i x P₀ i τx Pi
  have hmem : (x, τx) ∈ Ω.bindings := List.mem_of_getElem? (binding_of_pos hpos hlook)
  obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (hn x τx hmem)
  have hlay₀ : layoutOf (τx.subst σ) = ι.layoutOf τx := by
    rw [Interp.layoutOf, shapeOf_agree hA (hok.wf x τx hmem)]; rfl
  have hF : frameLaid (GF := GF) D σ E Ω ⊢ Mem.laid (GF := GF) (envLoc E x) (ι.layoutOf τx) := by
    unfold frameLaid
    rw [← hlay₀]
    iintro #H
    iapply H; ipureintro; exact hmem
  have hsa₀ : ShapeAgree D ι τx := ⟨Δ, σ, hok.wf x τx hmem, hA.shape⟩
  have hsa : ShapeAgree D ι τ_l :=
    ⟨Δ, σ, (Ty.WellFormed.shrLoan_iff.mp (Inv.placeProj_wf hok.wf hpE)).1, hA.shape⟩
  have hnb : NoBusyT (GF := GF) iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) := noBusyT_sep envOwnI_noBusy hJ
  rw [hsub]
  iintro ⟨#HF, HS, Hcur, Hcl⟩
  icases +keep (BorrowCheck.PL.Logic.curEnv_agree (D := D)) $$ HS Hcur with %henv
  ihave #HL0 := hF $$ HF
  imod (hWk ι σ F hA hok.2.1 hok.1 (envLoc E) S J)
    $$ [HS Hcl] with ⟨%ℓb, %hm, HS, Hcl⟩
  · iframe
  subst hpx
  ihave Hcl := clG_mono (Q := iprop(shrI (shareIn ι τ_l) (ι.lft (some α)).atom ℓb ∗
      (envOwnI GF D (envLoc E) ι Ω ∗ J))) (by
    iintro ⟨HE, Hs, HJ⟩
    ihave HE := (show envOwnI GF D (envLoc E) ι Ω' ⊢@{T} envOwnI GF D (envLoc E) ι Ω from
      envOwnL_relend (GF := GF) (Val := PL.Value) (η := envLoc E) (ι := ι) hpE hw) $$ HE
    rw [eL]
    ihave Hs := (shrI_show (GF := GF) (m := ι.lft (some α)) (σ := shareIn ι τ_l) (a := ι.lft (some α))
      (ℓ := ℓb)) $$ Hs
    iframe) $$ Hcl
  imod (clG_shr_reads hα hnb) $$ [HS Hcl] with ⟨%hr, HS, Hcl⟩
  · iframe HS Hcl
  icases (mleadsP_of_laid (D := D) (Γ := Γ) (ι := ι) (S := S) hP rfl hsa₀ hm hr) $$ [HS] with ⟨HS, %hmP⟩
  · iframe HS; iexact HL0
  have hlaid := laid_of_mleadsP (D := D) (Γ := Γ) (ι := ι) (S := S) hP rfl hsa₀ hmP hr
  icases hlaid $$ [HS] with ⟨HS, #HLd⟩
  · iframe HS; iexact HL0
  obtain ⟨v', hr'⟩ := hr
  icases +keep (laid_fits (D := D) (S := S) (ℓ := ℓb)
    (L := ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l))) $$ HS HLd with %hfits
  have hadp : AddrAt D S ⟨x, P₀⟩ (ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l)) ℓb :=
    addrAt_of_leads (p := ⟨x, []⟩) (readsAt_root hbx) henv hmP.leads hr' (hfits v' hr')
  ihave Hcl := clG_incl hβ hl $$ Hcl
  ihave Hcl := clG_mono (Q := iprop(shrI (shareIn ι τ_l) (ι.lft (some β)).atom ℓb ∗
      (envOwnI GF D (envLoc E) ι Ω ∗ J))) (by
    iintro ⟨#Hi, #Hs, HR⟩
    iframe HR
    iapply (shrI_shorten (GF := GF) (U := shareIn ι τ_l) (a := ι.lft (some α)) (b' := ι.lft (some β)) (ℓ := ℓb))
    isplitl []; iexact Hi; iexact Hs) $$ Hcl
  ihave #HLp := (show Mem.laid (GF := GF) ℓb (ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l)) ⊢
    Mem.laid (GF := GF) ℓb (ι.layoutOf τ_l) by rw [hLl]) $$ HLd
  ihave Hcl := clG_laid_in $$ [HLp Hcl]
  · iframe HLp Hcl
  imod (hτ ι F ℓb _ S hβ hsa) $$ [HS Hcl] with ⟨HS, Hcl⟩
  · iframe HS Hcl
  ihave Hcl := (clG_mono sep_exists_right.mp) $$ Hcl
  ihave ⟨%z', Hcl⟩ := (clG_exists clExists) $$ Hcl
  obtain ⟨ℓ', hL⟩ := z'
  ihave ⟨#HLd', Hcl⟩ := clG_laid_out $$ Hcl
  imod (clG_shr_reads hβ hnb) $$ [HS Hcl] with ⟨%hr, HS, Hcl⟩
  · iframe HS Hcl
  obtain ⟨v'', hr''⟩ := hr
  icases (laid_fits (D := D) (S := S) (ℓ := ℓ') (L := ι.layoutOf τ)) $$ HS HLd' with %hfits'
  have haddr : AddrAt D S (({ var := x, projs := P₀ } : Place) ++ P) (ι.layoutOf τ) ℓ' := addrAt_of_addr hadp hL hr'' (hfits' v'' hr'')
  obtain ⟨⟨v₀, hpl₀⟩, haddr⟩ := haddr
  obtain ⟨-, hfit₀⟩ := haddr v₀ _ hpl₀
  obtain ⟨τ₁, ⟨τ₀, h0, -⟩, -, -⟩ := hfit₀
  imodintro
  isplitr
  · ipureintro; exact .inr ⟨_, _, .shrBorrow rfl hpl₀ h0 rfl rfl rfl⟩
  iintro %v %S₁ %hev
  cases hev with
  | @shrBorrow p' v_p π'' τ' τP hrv hpl hlay hτ' hv hS₁ =>
    cases hrv
    subst hτ' hv hS₁
    obtain ⟨rfl, hfit⟩ := haddr v_p π'' hpl
    obtain ⟨τ₂, ⟨τ₃, h3, hcmp⟩, hwf₂, hL₂⟩ := hfit
    obtain rfl : τ₃ = τP := Option.some.inj (h3.symm.trans hlay)
    have hwf := Compat.wf_bwd hcmp PLDecls.wf hwf₂
    have hlay' : layoutOf τ₃ = ι.layoutOf τ := (layoutOf_eq_of_compat hcmp).trans hL₂
    have hsh₃ : τ₃.shape = ι.shapeOf τ := Layout.ofShape_injective hlay'
    have hF' : Fits D (.ptr ℓ'.path (.shrBorrow none τ₃))
        (.ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ)) := by
      have e : layoutOf (.shrBorrow none τ₃) = .ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ) := by
        rw [← hlay', ← hsh₃]; simp [layoutOf, Ty.shape, Layout.ofShape]
      exact e ▸ fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) (.shrBorrow (α := none) rfl hwf)
    have hPt : Mem.laid (GF := GF) ℓ' (ι.layoutOf τ) ⊢@{IProp GF} iprop(⌜Mem.IsPtr (GF := GF) (Loc := PLoc)
        (PL.Value.ptr ℓ'.path (.shrBorrow none τ₃)) (.shrBorrow (ι.shapeOf τ)) ℓ'
        (Share.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))).layout⌝ ∗
        Mem.laid (GF := GF) ℓ' (Share.life (.read (shareIn ι τ)) (ι.lft (some β))
          (.none (ι.layoutOf τ)) : Share CAtom BCK BC.Shape).layout) := by
      simp only [Share.layout]
      iintro #Hl
      isplitr
      · ipureintro; exact ⟨.shrBorrow none τ₃, τ₃, rfl, hF', .inr (.inl ⟨none, .refl⟩), hwf, hlay', fun _ h => by cases h⟩
      · iexact Hl
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓ' (ι.layoutOf τ))).mpr $$ [HLd' Hcl]
    · isplitl []; iexact HLd'; iexact Hcl
    ihave Hcl := clG_mono (Q := iprop(ownVI (GF := GF) (shareIn ι (.shrBorrow (some (LftVar.free β)) τ))
        (.ptr ℓ'.path (.shrBorrow none τ₃)) ∗ envOwnI GF D (envLoc E) ι Ω ∗ J)) (by
      iintro ⟨#HLd, #Hsh, HE, HJ⟩
      ihave HK := ownP_read_intro (GF := GF) (U := shareIn ι τ) (a := ι.lft (some β)) (L := ι.layoutOf τ)
        (ℓ := ℓ') $$ Hsh
      iframe HE HJ
      rw [eB]
      iapply (ptr_val_intro (GF := GF) (τ := .life (.read (shareIn ι τ)) (ι.lft (some β))
        (.none (ι.layoutOf τ))) (b := .shrBorrow (ι.shapeOf τ)) (ℓ' := ℓ') rfl)
      isplitl []
      · iapply (Timed.liftI_mono hPt : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓ') (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓ')); iexact HK) $$ Hcl
    imodintro
    iframe
  | _ => simp_all

/-- The input enters a shared loan: it is outside the `NoShrAt` side. -/
theorem not_noShrAt_in_shr {Ω : Env} {i : Nat} {τ₀ τ₁ : Ty} {α' α : Lifetime}
    (hl : Ω.lookup i = some (.shrLoan (some α') (.tuple [.shrLoan (some α) τ₀, τ₁]))) :
    ¬ Env.NoShrAt Ω ⟨i, [.loan, .field 0]⟩ := fun h => by
  have := h _ hl
  simp [NoShrAlong] at this

end BorrowCheck.BL.RulesI

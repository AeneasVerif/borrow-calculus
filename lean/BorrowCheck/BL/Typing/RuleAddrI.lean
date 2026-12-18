module

public import BorrowCheck.BL.Typing.RuleBorrowI
public import BorrowCheck.BL.Typing.RuleShrI
public import BorrowCheck.BL.Typing.RuleConsI
public import BorrowCheck.BL.Typing.ClockReadI
public import BorrowCheck.BL.Sem.SeatSolidLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the address of a focused place — PL evaluates it to the location reached, the place is laid, owned at a
    level, and written back — where the type has a cell at its head or the walk is quiet. -/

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

/-- The read at a focus owned at a level: from what is crossed, or from the seat under the quiet way back. -/
theorem clG_quiet_read [IslandsSeatLive GF CI interpI] {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {S : PL.State}
    {X : IProp GF} {g : Option ℚ} {l : ℚ} {τ : Share CAtom BCK BC.Shape} {ℓ : PLoc} {W J : T}
    (hg : g = none ∨ g = some l) (hJ : NoBusyT J) :
    X ∗ stateInterp D S ∗ ClG ι F Γ iprop(RawI.ownG l τ ℓ ∗ quietBy (RdBy GF D X) g W ∗ J) ⊢
      |==> (⌜∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v⌝ ∗ X ∗ stateInterp D S ∗
        ClG ι F Γ iprop(RawI.ownG l τ ℓ ∗ W ∗ J)) := by
  by_cases hrd : RdBy GF D X ℓ
  · iintro ⟨HX, HS, Hcl⟩
    icases +keep (hrd S) $$ HS HX with %hv
    imodintro
    iframe HX HS
    isplit
    · ipureintro; exact hv
    iapply (clG_mono (sep_mono_right (sep_mono_left quietBy_elim))); iexact Hcl
  · have hg' : ∀ l₀, g = some l₀ → l₀ ≤ l := fun l₀ e => by
      rcases hg with h | h <;> rw [h] at e <;> cases e; exact le_rfl
    iintro ⟨HX, HS, Hcl⟩
    imod (clG_ownG_read (Loc := PLoc) (Val := PL.Value) (S := S) (ι := ι) (F := F) (Γ := Γ) hrd hg' hJ) $$ [Hcl HS]
      with ⟨%hv, Hcl, HS⟩
    · iframe
    imodintro
    iframe HX HS Hcl
    ipureintro; exact hv

/-- THE address statement: the place's address, its layout, what is crossed, the place owned at a level, and the
    way back. -/
theorem envFocusAddr [IslandsSeatLive GF CI interpI] (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    {k : Capa} (hk : k = .mut ∨ k = .noDerefShr) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty}
    {π : Path} (hp : O.ok Γ Ω p k τ π) (hok : EnvInv D Δ Γ Ω) {E : PL.Env} {σ : Subst}
    {ι : Interp CAtom} {F : Iface} {J : T} (hA : AgreeI D Δ ι σ F) (hJ : NoBusyT J)
    (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) (S : PL.State) :
    frameLaid D σ E Ω ∗ stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> (stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
        ⌜AddrAt D S p (ι.layoutOf τ) ℓ'⌝ ∧ (Timed.liftI (Mem.laid ℓ' (ι.layoutOf τ)) ∗ Timed.liftI X ∗
        ownL g (shareIn ι τ) ℓ' ∗ ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧
          τn.shape = τ.shape⌝ → Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗
            upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)) := by
  obtain ⟨e₁, e₂, hx, hl, -⟩ := O.toBC hp
  subst e₁ e₂
  rename_i x P i τx Pi
  have hmem : (x, τx) ∈ Ω.bindings := List.mem_of_getElem? (binding_of_pos hx hl)
  obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (hn x τx hmem)
  have hlay₀ : layoutOf (τx.subst σ) = ι.layoutOf τx := by
    rw [Interp.layoutOf, shapeOf_agree hA (hok.wf x τx hmem)]; rfl
  have hF : frameLaid (GF := GF) D σ E Ω ⊢ Mem.laid (GF := GF) (envLoc E x) (ι.layoutOf τx) := by
    unfold frameLaid
    rw [← hlay₀]
    iintro #H
    iapply H; ipureintro; exact hmem
  let WB : PLoc → IProp GF → Option ℚ → T := fun ℓ' X g => iprop(∀ (τn : Ty) (Ω' : Env),
    ⌜Env.Write Ω ⟨i, Pi⟩ τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
      Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗
        upd (envOwnI GF D (envLoc E) ι Ω'))
  iintro ⟨#HF, HS, Hcur, Hcl⟩
  ihave #HL0 := hF $$ HF
  imod (env_focusG_kR (η := envLoc E) O hk hp hok.ok (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ Hcl
    with Hcl
  ihave Hcl := clG_mono (Q := upd iprop(∃ a : PLoc × IProp GF × Option ℚ × ℚ,
      Timed.liftI iprop(⌜(a.2.1 ⊢ crossed (GF := GF) (envLoc E x) P a.1) ∧
        (a.2.1 ∗ Mem.laid (envLoc E x) (ι.layoutOf τx) ⊢ Mem.laid a.1 (ι.layoutOf τ)) ∧
        (a.2.2.1 = none ∨ a.2.2.1 = some a.2.2.2)⌝) ∗ Timed.liftI a.2.1 ∗
      (RawI.ownG a.2.2.2 (shareIn ι τ) a.1 ∗ quietBy (RdBy GF D a.2.1) a.2.2.1 (WB a.1 a.2.1 a.2.2.1) ∗ J))) (by
      iintro ⟨⟨%ℓ', %X, %g, %⟨hXc, hXl⟩, HX, HO, HB⟩, HJ⟩
      cases g with
      | none =>
        imod (own_lvl (GF := GF) (τ := shareIn ι τ) (ℓ := ℓ') (shareIn_solid ι hA.solid τ)) $$ [HO] with ⟨%l, HO⟩
        · iapply (show RawI.ownO (GF := GF) none (shareIn ι τ) ℓ' ⊢@{T} RawI.ownI (shareIn ι τ) ℓ' from .rfl)
          iexact HO
        imodintro
        iexists (ℓ', X, none, l)
        isplitl []
        · iapply (Timed.liftI_mono (pure_intro (PROP := IProp GF) ⟨hXc, hXl τx hl, .inl rfl⟩ :
            (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
          iempintro
        iframe
      | some l =>
        imodintro
        iexists (ℓ', X, some l, l)
        isplitl []
        · iapply (Timed.liftI_mono (pure_intro (PROP := IProp GF) ⟨hXc, hXl τx hl, .inr rfl⟩ :
            (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
          iempintro
        iframe HX HB HJ
        iapply (show RawI.ownO (GF := GF) (some l) (shareIn ι τ) ℓ' ⊢@{T} RawI.ownG l (shareIn ι τ) ℓ' from .rfl)
        iexact HO) $$ Hcl
  imod clG_run $$ Hcl with Hcl
  ihave ⟨%a, Hcl⟩ := clG_exists hX $$ Hcl
  obtain ⟨ℓ', X, g, l⟩ := a
  icases clG_embed.mp $$ Hcl with ⟨Hpf, Hcl⟩
  icases Hpf with %⟨hXc, hXl, hg⟩
  icases clG_embed.mp $$ Hcl with ⟨HX, Hcl⟩
  have hkeep : iprop(X ∗ Mem.laid (GF := GF) (envLoc E x) (ι.layoutOf τx)) ⊢
      iprop((X ∗ Mem.laid (GF := GF) (envLoc E x) (ι.layoutOf τx)) ∗ Mem.laid (GF := GF) ℓ' (ι.layoutOf τ)) :=
    persistent_entails_left hXl
  ihave ⟨⟨HX, -⟩, #HL⟩ := hkeep $$ [HX]
  · iframe HX; iexact HL0
  imod (clG_quiet_read (hg := hg) (hJ := hJ)) $$ [HX HS Hcl] with ⟨%hr, HX, HS, Hcl⟩
  · iframe
  obtain ⟨v, hv⟩ := hr
  icases +keep (laid_fits (D := D) (GF := GF)) $$ HS HL with %hfit
  have hXc' : X ⊢ crossed (GF := GF) (⟨.stack, ⟨b, []⟩⟩ : PLoc) P ℓ' := by rw [← envLoc_eq hbx]; exact hXc
  have hall : ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ X -∗ ⌜∃ v, PL.Place D S ⟨x, P⟩ v ℓ'.path⌝ := by
    iintro HS Hc HX
    ihave Hcr := hXc' $$ HX
    iapply (place_crossed_with (GF := GF) (D := D) (S := S) (Z := iprop(emp)) hbx (by
      iintro _ _; ipureintro; exact ⟨v, hv⟩)) $$ HS Hc Hcr
    iempintro
  icases +keep hall $$ HS Hcur HX with %hex
  have hun := place_fits hex hv (hfit v hv)
  ihave Hcl := clG_embed.mpr $$ [HX Hcl]
  · isplitl [HX]; iexact HX; iexact Hcl
  ihave Hcl := (clG_embed (R := Mem.laid ℓ' (ι.layoutOf τ))).mpr $$ [HL Hcl]
  · isplitl []; iexact HL; iexact Hcl
  iframe HS Hcur
  imodintro
  iapply (clG_mono ?_) $$ Hcl
  iintro ⟨#HL, HX, HO, HW, HJ⟩
  iframe HJ
  iexists ℓ', X, g
  iapply (pure_andI ⟨hex, hun⟩)
  iframe HL HX HW
  unfold ownL
  iexists l
  isplit
  · ipureintro; exact hg
  · iexact HO

/-- `Rv-MutableBorrow` at the level of values: at any place. -/
theorem semRvV_mutBorrow [IslandsSeatLive GF CI interpI] (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ_c τ_p : Ty} {π : Path} {α β : Lifetime}
    (hp : O.ok Γ Ω p .mut τ_c π) (hc : Compat D τ_p τ_c)
    (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β))
    (hw : Env.Write Ω π (.mutLoan (some (LftVar.free α)) τ_p) Ω')
  :
    SemRvVFI GF D Δ Γ Ω (.mutBorrow p) (.mutBorrow (some (LftVar.free β)) τ_p τ_c) Ω' := by
  intro E σ ι F J hA hJ hok hn S
  have hwf' : Env.WellFormed D Δ Ω' := Inv.write_wf PLDecls.wf hok.wf (O.toBC hp) (.mutLoan (α := some _) rfl hc) hw
  have hfc : τ_c.Formed D := Inv.placeProj_formed hok.2.1 (O.toBC hp)
  have hfp : τ_p.Formed D := (Compat.formed_iff PLDecls.wf hc).mpr hfc
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  have hsh : τ_p.shape = τ_c.shape := hc.toShape
  have hlyL : ι.layoutOf (.mutLoan (some (LftVar.free α)) τ_p) = ι.layoutOf τ_c := by
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape, hsh]
  have hshL : (Ty.mutLoan (some (LftVar.free α)) τ_p).shape = τ_c.shape := by simp [Ty.shape, hsh]
  have eL : shareIn ι (.mutLoan (some (LftVar.free α)) τ_p) = .life .none (ι.lft (some α)) (shareIn ι τ_p) := by
    rw [shareIn_mutLoan]; rfl
  have eB : shareIn ι (.mutBorrow (some (LftVar.free β)) τ_p τ_c) = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some β)) (.none (ι.layoutOf τ_c))) := by
    rw [shareIn_mutBorrow]; rfl
  have hsub : (Rvalue.mutBorrow p).subst σ = .mutBorrow p := by simp [Rvalue.subst]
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
  · ipureintro; exact .inr ⟨_, _, .mutBorrow rfl hpl₀ h0 rfl rfl rfl⟩
  iintro %v %S₁ %hev
  cases hev with
  | @mutBorrow p' v_p π' τ τP hrv hpl hlay hτ hv hS₁ =>
    cases hrv
    subst hτ hv hS₁
    obtain ⟨rfl, hfit⟩ := haddr v_p π' hpl
    obtain ⟨τ₂, ⟨τ₃, h3, hcmp⟩, hwf₂, hL⟩ := hfit
    obtain rfl : τ₃ = τP := Option.some.inj (h3.symm.trans hlay)
    have hwf := Compat.wf_bwd hcmp PLDecls.wf hwf₂
    have hlay' : layoutOf τ₃ = ι.layoutOf τ_c := (layoutOf_eq_of_compat hcmp).trans hL
    have hsh₃ : τ₃.shape = ι.shapeOf τ_c := Layout.ofShape_injective hlay'
    have hshp : ι.shapeOf τ_p = ι.shapeOf τ_c := shapeOf_eq hsh
    have hF : Fits D (.ptr ℓ'.path (.mutBorrow none τ₃ τ₃))
        (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c)) := by
      have e : layoutOf (.mutBorrow none τ₃ τ₃) = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c) := by
        rw [← hlay', hshp, ← hsh₃]; simp [layoutOf, Ty.shape, Layout.ofShape]
      exact e ▸ fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) (.mutBorrow (α := none) rfl .refl hwf hwf)
    have hP : Mem.laid (GF := GF) ℓ' (ι.layoutOf τ_c) ⊢@{IProp GF} iprop(⌜Mem.IsPtr (GF := GF) (Loc := PLoc)
        (PL.Value.ptr ℓ'.path (.mutBorrow none τ₃ τ₃)) (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ'
        (Share.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some β)) (.none (ι.layoutOf τ_c))).layout⌝ ∗
        Mem.laid (GF := GF) ℓ' (Share.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some β))
          (.none (ι.layoutOf τ_c)) : Share CAtom BCK BC.Shape).layout) := by
      simp only [Share.layout]
      iintro #Hl
      isplitr
      · ipureintro; exact ⟨.mutBorrow none τ₃ τ₃, τ₃, rfl, hF, .inl ⟨none, τ₃, .refl⟩, hwf, hlay', fun _ h => by cases h⟩
      · iexact Hl
    ihave Hcl := clG_openable (P := iprop(Timed.liftI X ∗ (ownL g (shareIn ι τ_c) ℓ' ∗ _ ∗ J))) hα $$ Hcl
    ihave Hcl := clG_incl hβ hl $$ Hcl
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓ' (ι.layoutOf τ_c))).mpr $$ [HLd Hcl]
    · isplitl []; iexact HLd; iexact Hcl
    ihave Hcl := clG_mono (Q := upd iprop(ownVI (GF := GF) (shareIn ι (.mutBorrow (some (LftVar.free β)) τ_p τ_c))
        (.ptr ℓ'.path (.mutBorrow none τ₃ τ₃)) ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J)) (by
      iintro ⟨#HLd, #Hinc, #Ha, HX, HO, HB, HJ⟩
      unfold ownL
      icases HO with ⟨%l, %hg, HO⟩
      ihave HK := RawI.borrowP (GF := GF) (a := ι.lft (some α)) (C := shareIn ι τ_c) (P := shareIn ι τ_p)
        (L := ι.layoutOf τ_c) (ℓ := ℓ') (l := l) (by rw [layout_shareIn]; exact layoutOf_eq hsh) $$ [HO]
      · isplitl []; iexact HLd; isplitl []; iexact Ha; iexact HO
      imod HK with ⟨HLn, HK⟩
      ihave HLn := ownG_ownO hg $$ HLn
      ihave HK := ownP_sub (GF := GF) (τ := .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c)))
        (τ' := .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some β)) (.none (ι.layoutOf τ_c))) (ℓ := ℓ') $$ [HK]
      · isplitl []
        · iapply (leF_edit_incl (GF := GF) (C := shareIn ι τ_c) (P := shareIn ι τ_p) (L := ι.layoutOf τ_c) (ℓ := ℓ'))
          iexact Hinc
        · iexact HK
      rw [← eL] at *
      ihave HE := HB $$ %(.mutLoan (some (LftVar.free α)) τ_p) %Ω' %⟨hw, hlyL, hshL⟩ HX HLn
      imod HE
      imodintro
      iframe HE HJ
      rw [eB]
      iapply (ptr_val_intro (GF := GF) (τ := .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some β))
        (.none (ι.layoutOf τ_c))) (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ℓ' := ℓ') rfl)
      isplitl []
      · iapply (Timed.liftI_mono hP : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓ') (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓ')); iexact HK) $$ Hcl
    imod clG_run $$ Hcl with Hcl
    imodintro
    iframe
  | _ => simp_all

theorem rv_mutBorrow [IslandsSeatLive GF CI interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (ts : TypeSound D)
    (hX : ClExists GF CI interpI) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {p : Place}
    {τ_c τ_p : Ty} {π : Path} {α β : Lifetime}
    (e : rv = .mutBorrow p) (hp : O.ok Γ Ω p .mut τ_c π) (hc : Compat D τ_p τ_c)
    (hvl : Ty.ValidLifetimes Γ τ_p) (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β))
    (hw : Env.Write Ω π (.mutLoan (some (LftVar.free α)) τ_p) Ω') (eτ : τ = .mutBorrow (some (LftVar.free β)) τ_p τ_c)
 :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  exact assign_tailF hD hX ts (.mutBorrow rfl (O.toBC hp) hc hvl hβ hl hw rfl)
    (semRvV_mutBorrow O hX hp hc hβ hl hw)

/-- `Rv-SharedBorrow-Fresh` at the level of values: at any place. -/
theorem semRvV_shrBorrowFresh [IslandsSeatLive GF CI interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α β : Lifetime}
    (hp : O.ok Γ Ω p .noDerefShr τ π) (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β))
    (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω')
 :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some (LftVar.free β)) τ) Ω' := by
  intro E σ ι F J hA hJ hok hn S
  have hwf' : Env.WellFormed D Δ Ω' := Inv.write_wf hD hok.wf (O.toBC hp) (.shrLoan (α := some _) rfl .refl) hw
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  have hlyL : ι.layoutOf (.shrLoan (some (LftVar.free α)) τ) = ι.layoutOf τ := by
    simp [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  have hshL : (Ty.shrLoan (some (LftVar.free α)) τ).shape = τ.shape := by simp [Ty.shape]
  have eL : shareIn ι (.shrLoan (some (LftVar.free α)) τ) = .life .show (ι.lft (some α)) (shareIn ι τ) := by
    rw [shareIn_shrLoan]; rfl
  have eB : shareIn ι (.shrBorrow (some (LftVar.free β)) τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))) := by
    rw [shareIn_shrBorrow]; rfl
  have hsub : (Rvalue.shrBorrow p).subst σ = .shrBorrow p := by simp [Rvalue.subst]
  rw [hsub]
  iintro ⟨#HF, HS, Hcur, Hcl⟩
  imod (envFocusAddr O hX (.inr rfl) hp hok hA hJ hn S) $$ [HS Hcur Hcl] with ⟨HS, Hcur, Hcl⟩
  · iframe HS Hcur Hcl; iexact HF
  ihave Hcl := clG_mono (Q := iprop(∃ a : PLoc × IProp GF × Option ℚ,
      Timed.liftI iprop(⌜AddrAt D S p (ι.layoutOf τ) a.1⌝) ∗
      Timed.liftI (Mem.laid a.1 (ι.layoutOf τ)) ∗ Timed.liftI a.2.1 ∗
      (RawI.ownO a.2.2 (shareIn ι τ) a.1 ∗ (∀ (τn : Ty) (Ω'' : Env), ⌜Env.Write Ω π τn Ω'' ∧
        ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ → Timed.liftI a.2.1 -∗
        RawI.ownO a.2.2 (shareIn ι τn) a.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω'')) ∗ J))) (by
      iintro ⟨⟨%ℓ', %X, %g, %had, HLd, HX, HO, HB⟩, HJ⟩
      ihave HO := ownL_ownO $$ HO
      iexists (ℓ', X, g)
      isplitl []
      · iapply (Timed.liftI_mono (pure_intro (φ := AddrAt D S p (ι.layoutOf τ) ℓ') had :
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
  · ipureintro; exact .inr ⟨_, _, .shrBorrow rfl hpl₀ h0 rfl rfl rfl⟩
  iintro %v %S₁ %hev
  cases hev with
  | @shrBorrow p' v_p π' τ' τP hrv hpl hlay hτ hv hS₁ =>
    cases hrv
    subst hτ hv hS₁
    obtain ⟨rfl, hfit⟩ := haddr v_p π' hpl
    obtain ⟨τ₂, ⟨τ₃, h3, hcmp⟩, hwf₂, hL⟩ := hfit
    obtain rfl : τ₃ = τP := Option.some.inj (h3.symm.trans hlay)
    have hwf := Compat.wf_bwd hcmp PLDecls.wf hwf₂
    have hlay' : layoutOf τ₃ = ι.layoutOf τ := (layoutOf_eq_of_compat hcmp).trans hL
    have hsh₃ : τ₃.shape = ι.shapeOf τ := Layout.ofShape_injective hlay'
    have hF : Fits D (.ptr ℓ'.path (.shrBorrow none τ₃))
        (.ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ)) := by
      have e : layoutOf (.shrBorrow none τ₃) = .ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ) := by
        rw [← hlay', ← hsh₃]; simp [layoutOf, Ty.shape, Layout.ofShape]
      exact e ▸ fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) (.shrBorrow (α := none) rfl hwf)
    have hP : Mem.laid (GF := GF) ℓ' (ι.layoutOf τ) ⊢@{IProp GF} iprop(⌜Mem.IsPtr (GF := GF) (Loc := PLoc)
        (PL.Value.ptr ℓ'.path (.shrBorrow none τ₃)) (.shrBorrow (ι.shapeOf τ)) ℓ'
        (Share.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))).layout⌝ ∗
        Mem.laid (GF := GF) ℓ' (Share.life (.read (shareIn ι τ)) (ι.lft (some β))
          (.none (ι.layoutOf τ)) : Share CAtom BCK BC.Shape).layout) := by
      simp only [Share.layout]
      iintro #Hl
      isplitr
      · ipureintro; exact ⟨.shrBorrow none τ₃, τ₃, rfl, hF, .inr (.inl ⟨none, .refl⟩), hwf, hlay', fun _ h => by cases h⟩
      · iexact Hl
    ihave Hcl := clG_alive (P := iprop(Timed.liftI X ∗ (RawI.ownO g (shareIn ι τ) ℓ' ∗ _ ∗ J))) hα $$ Hcl
    ihave Hcl := clG_incl hβ hl $$ Hcl
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓ' (ι.layoutOf τ))).mpr $$ [HLd Hcl]
    · isplitl []; iexact HLd; iexact Hcl
    ihave Hcl := clG_lives $$ Hcl
    ihave Hcl := clG_mono (Q := upd iprop(ownVI (GF := GF) (shareIn ι (.shrBorrow (some (LftVar.free β)) τ))
        (.ptr ℓ'.path (.shrBorrow none τ₃)) ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J)) (by
      iintro ⟨#HLv, #HLd, #Hinc, #Ha, HX, HO, HB, HJ⟩
      imod (share_ownLO (GF := GF) (a := ι.lft (some α)) (τ := shareIn ι τ) (ℓ := ℓ') (g := g)
          (fun _ => shareIn_solid ι hA.solid τ)) $$ [Ha HO] with ⟨HLn, #Hsh2⟩
      · iframe Ha HO
      ihave #Hsh3 := shrI_shorten (GF := GF) (U := shareIn ι τ) (a := ι.lft (some α)) (b' := ι.lft (some β))
        (ℓ := ℓ') $$ [Hsh2]
      · isplitl []; iexact Hinc; iexact Hsh2
      ihave HK := ownP_read_intro (GF := GF) (U := shareIn ι τ) (a := ι.lft (some β)) (L := ι.layoutOf τ)
        (ℓ := ℓ') $$ Hsh3
      rw [← eL] at *
      ihave HE := HB $$ %(.shrLoan (some (LftVar.free α)) τ) %Ω' %⟨hw, hlyL, hshL⟩ HX HLn
      imod HE
      imodintro
      iframe HE HJ
      rw [eB]
      iapply (ptr_val_intro (GF := GF) (τ := .life (.read (shareIn ι τ)) (ι.lft (some β))
        (.none (ι.layoutOf τ))) (b := .shrBorrow (ι.shapeOf τ)) (ℓ' := ℓ') rfl)
      isplitl []
      · iapply (Timed.liftI_mono hP : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓ') (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓ')); iexact HK) $$ Hcl
    imod clG_run $$ Hcl with Hcl
    imodintro
    iframe
  | _ => simp_all

theorem rv_shrBorrowFresh [IslandsSeatLive GF CI interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (ts : TypeSound D)
    (hX : ClExists GF CI interpI) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {Ω' : Env} {p : Place}
    {τ : Ty} {π : Path} {α β : Lifetime}
    (e : rv = .shrBorrow p) (hp : O.ok Γ Ω p .noDerefShr τ π) (hβ : LftLive Γ β)
    (hl : LftGe Γ (some α) (some β)) (hvl : Ty.ValidLifetimes Γ τ)
    (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω') (eτ : τ_rv = .shrBorrow (some (LftVar.free β)) τ)
 :
    SemRvI GF D hD Δ Γ Ω rv τ_rv Ω' := by
  subst e eτ
  exact assign_tailF hD hX ts (.shrBorrowFresh rfl (O.toBC hp) hβ hl hvl hw rfl)
    (semRvV_shrBorrowFresh hD O hX hp hβ hl hw)

end BorrowCheck.BL.RulesI

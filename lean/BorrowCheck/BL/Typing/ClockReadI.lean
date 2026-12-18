module

public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Sem.FocusOwnLoc
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Sem.LdFreshEnvLLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L5: the read at a focus owned at a level, through the clock. -/

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI Timed RawI IslandsI

section Read

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsO GF (LCode Loc K B) interpI] [IslandsSeatLive GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]
  {ι : Interp CAtom} {F : Iface} {Γ : BC.LftCtx}

local notation "T" => tProp GF (LCode Loc K B)

theorem rdI_noBusy : NoBusy (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  unfold RdI; exact noBusy_exists fun n => IslandsIdxTok0.rdI_nobusy n

theorem clG_ownG_read {S : Mem.St GF} {φ : Loc → Prop} {g : Option ℚ} {l : ℚ} {τ : Share CAtom K B} {ℓ : Loc}
    {W R : T} (hx : ¬ φ ℓ) (hg : ∀ l₀, g = some l₀ → l₀ ≤ l) (hR : NoBusy R) :
    ClG (interpR := interpI) ι F Γ iprop(ownG l τ ℓ ∗ quietBy φ g W ∗ R) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClG (interpR := interpI) ι F Γ iprop(ownG l τ ℓ ∗ W ∗ R) ∗ Mem.state S) := by
  have h1 : ∀ X : T, iprop((RdI ∗ ownG l τ ℓ ∗ quietBy φ g W ∗ R) ∗ X) ⊢@{T}
      iprop(ownG l τ ℓ ∗ quietBy φ g W ∗ (RdI ∗ R ∗ X)) := fun _ => by
    iintro ⟨⟨HR, HO, HW, HQ⟩, HX⟩; iframe
  have h2 : ∀ X : T, iprop(ownG l τ ℓ ∗ W ∗ (RdI ∗ R ∗ X)) ⊢@{T}
      iprop((RdI ∗ ownG l τ ℓ ∗ W ∗ R) ∗ X) := fun _ => by
    iintro ⟨HO, HW, HR, HQ, HX⟩; iframe
  have hpost : iprop((⌜∃ v, Mem.reads S ℓ v⌝ ∗ Mem.state S) ∗ ClG (interpR := interpI) ι F Γ iprop(ownG l τ ℓ ∗ W ∗ R)) ⊢
      iprop(⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClG (interpR := interpI) ι F Γ iprop(ownG l τ ℓ ∗ W ∗ R) ∗ Mem.state S) := by
    iintro ⟨⟨%hr, HS⟩, Hc⟩; iframe HS Hc; ipureintro; exact hr
  refine (clGo_cl_upd (interp := interpI) (B := iprop(⌜∃ v, Mem.reads S ℓ v⌝ ∗ Mem.state S)) fun w X hX => ?_).trans
    (BIUpdate.mono hpost)
  have hXnb : NoBusy X := hX.trans (only_imp fun _ _ h => h.elim)
  iintro ⟨Hc, HS⟩
  ihave Hc := IslandsG.cl_mono (interp := interpI) (h1 X) $$ Hc
  imod (ownG_read (w := w) (W := W) (R := iprop(RdI ∗ R ∗ X)) hx hg
    (noBusy_sep rdI_noBusy (noBusy_sep hR hXnb))) $$ [Hc HS] with ⟨%hr, Hc, HS⟩
  · iframe
  imodintro
  isplitl [HS]
  · isplitr; · ipureintro; exact hr
    · iexact HS
  · iapply (IslandsG.cl_mono (interp := interpI) (h2 X)); iexact Hc

end Read

/-- L6-clean wrapper around `LdFreshEnvLLoc.cl_walkS` through `ClG`, supplying `Models`, liveness,
    and unhiddenness (`(ι.lft a).atom ∉ w.hid`) from `ClViewInv` without exposing `World` or `View`. -/
theorem clG_walkS {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val BC.Shape]
    [DecidableEq Loc] [IslandsTok GF (LCode Loc BCK BC.Shape)]
    [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF]
    [IslandsTokBind GF (LCode Loc BCK BC.Shape)] [LeafI GF BCK]
    [IslandsG GF (LCode Loc BCK BC.Shape) interpI] [IslandsO GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsFin GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsIdxTok GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsIdx GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsIdxW GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsIdxA GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsIdxUA GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsIdxLA GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsOpenTriv GF (LCode Loc BCK BC.Shape) interpI]
    [IslandsEx GF (LCode Loc BCK BC.Shape) interpI]
    {ι : Interp CAtom} {F : Iface} {Γ : BC.LftCtx}
    {D : BC.DeclCtx} [FromBC.AdtsDecls D]
    {Ω Ω' : BC.Env} {p : BC.Place} {τ : BC.Ty} {π : BC.Path} {α : BC.Lifetime}
    (hα : BC.LftLive Γ α) (hp : BC.Env.PlaceProj Γ Ω p .noDerefShr τ π)
    (hw : BC.Env.Write Ω π (.shrLoan (some (BC.LftVar.free α)) τ) Ω')
    (hf : BC.Env.Formed D Ω) (hv : BC.Env.ValidLifetimes Γ Ω)
    (hs : (shareIn ι τ).silent (fun _ => true) = false)
    (η : String → Loc) {St : Mem.St GF} {J : tProp GF (LCode Loc BCK BC.Shape)} :
    ClG (interpR := interpI) ι F Γ iprop(envOwnL η ι Ω ∗ J) ∗ Mem.state St ⊢
      |==> ∃ ℓb : Loc, ⌜MLeads St (η p.var) (wpath p.projs) ℓb⌝ ∗ Mem.state St ∗
        ClG (interpR := interpI) ι F Γ iprop(envOwnL η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗ J) := by
  unfold ClG ClGo
  iintro ⟨⟨%w, %hi, %E, %ownedEx, %retired, %D_dead, %debts, %hinv, Hc⟩, HS⟩
  have hM : FromBC.Models ι.lft Γ w := hinv.view.models
  have hlv : ∀ a, BC.LftLiveOpt Γ a → Worlds.dead w (ι.lft a) = false := by
    rintro (_ | β) hβ
    · exact hβ.elim
    · exact Bool.eq_false_iff.mpr fun hd => hinv.view.alive_name hβ (World.dead_iff.mp hd)
  have hopen : ∀ a, BC.LftLiveOpt Γ a → (ι.lft a).atom ∉ w.hid := by
    rintro (_ | β) hβ
    · exact hβ.elim
    · exact hinv.hidEq ▸ hinv.view.live_not_mem_setHid_killableFix hβ
  have h1 : iprop(clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) F E ownedEx D_dead debts ∗
        RdI ∗ envOwnL η ι Ω ∗ J) ⊢@{tProp GF (LCode Loc BCK BC.Shape)}
      iprop(RdI ∗ envOwnL η ι Ω ∗
        (clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) F E ownedEx D_dead debts ∗ J)) := by
    iintro ⟨Hres, HRd, HO, HJ⟩; iframe
  ihave Hc := IslandsG.cl_mono (interp := interpI) h1 $$ Hc
  imod (cl_walkS (Val := Val) hM hlv hopen (hlv (some α) hα) hp hw hf hv hs η (St := St)
    (J := iprop(clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) F E ownedEx D_dead debts ∗ J))) $$ [Hc HS]
    with ⟨%ℓb, %hm, HS, Hc⟩
  · iframe
  imodintro
  iexists ℓb
  isplitr
  · ipureintro; exact hm
  iframe HS
  iexists w, hi, E, ownedEx, retired, D_dead, debts
  isplitr
  · ipureintro; exact hinv
  have h2 : iprop(RdI ∗ envOwnL η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗
        (clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) F E ownedEx D_dead debts ∗ J)) ⊢@{tProp GF (LCode Loc BCK BC.Shape)}
      iprop(clExRes (GF := GF) (C := LCode Loc BCK BC.Shape) (interp := interpI) F E ownedEx D_dead debts ∗
        RdI ∗ envOwnL η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗ J) := by
    iintro ⟨HRd, HO', Hsh, Hres, HJ⟩; iframe
  iapply (IslandsG.cl_mono (interp := interpI) h2)
  iexact Hc

end BorrowCheck.BL.Clock

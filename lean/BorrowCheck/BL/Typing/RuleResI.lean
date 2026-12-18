module

public import BorrowCheck.BL.Typing.RulePlaceI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Sem.ResOwnerI
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Typing.RuleShrLoanI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: two-phase borrows. `enterResLoan` at `immut`: the reader goes through the live owner into its content,
    for a firm final type (the owner's continuation is funded). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI Timed

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  {Γ : LftCtx} {v τ' : Ty} {P : List Proj} {ps' Pi : PathElems}

local notation "T" => tProp GF CI

/-- `enterResLoan` at `immut`, the final type firm except for live shared loans of firm contents, and of the content's shape. -/
theorem placeI_enterResLoan_immut {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (hsh : τ_c.shape = τ_f.shape)
    (h₁ : v = .resLoan α τ_p τ_c β τ_f) (h₂ : ps' = PathElem.loan :: Pi) (hα : LftLiveOpt Γ α)
    (ih : SemPlaceI GF D Γ τ_c P .immut τ' Pi) : SemPlaceI GF D Γ v P .immut τ' ps' := by
  subst h₁ h₂
  obtain ⟨α, rfl⟩ : ∃ a, α = some a := by
    cases α with
    | none => exact hα.elim
    | some a => exact ⟨a, rfl⟩
  have hα' : LftLive Γ α := by simpa [LftLiveOpt, LftLive] using hα
  have e : ∀ ι : Interp CAtom, shareIn ι (.resLoan (↑(some α)) τ_p τ_c (↑β) τ_f) =
      .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.life .none (ι.lft β) (shareIn ι τ_f)) :=
    fun ι => by rw [shareIn_resLoan hsh, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt,
      LftVar.toFree?_ofOpt]
  have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.loan :: Pi →
      (Ty.resLoan (↑(some α)) τ_p τ_c (↑β) τ_f).ValidLifetimes Γ ∧ BoxSolid ι (.resLoan (↑(some α)) τ_p τ_c (↑β) τ_f)) →
      (PathElem.deref ∈ Pi → τ_c.ValidLifetimes Γ ∧ BoxSolid ι τ_c) := fun ι hv h => by
    obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
    cases hb with | resLoan hb => exact ⟨hl.2.2.1, hb⟩
  have step : ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (Bk R : T),
      ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι (.resLoan (↑(some α)) τ_p τ_c (↑β) τ_f)) ℓ ∗ R) ⊢
        |==> ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι τ_c) ℓ ∗ R) := fun ι F ℓ Bk R => by
    rw [e]
    iintro HCl
    ihave HCl := (clGo_openable hα') $$ HCl
    ihave HCl := clGo_mono (Q := upd iprop(RawI.seenI Bk (shareIn ι τ_c) ℓ ∗ R)) (by
      iintro ⟨#Ha, HS, HR⟩
      ihave HU := seen_owner (GF := GF) (Loc := PLoc) (C := shareIn ι τ_c) (P := shareIn ι τ_p)
        (σ := .life .none (ι.lft β) (shareIn ι τ_f)) (a := ι.lft (some α)) (ℓ := ℓ) (Bk := Bk) $$ [HS]
      · isplitl []; iexact Ha
        iexact HS
      iapply (IslandsG.upd_frame_r (interp := interpI) (P := RawI.seenI Bk (shareIn ι τ_c) ℓ) (Q := R))
      isplitl [HU]; iexact HU; iexact HR) $$ HCl
    iapply clGo_run
    iexact HCl
  refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
  · iintro ⟨HS, HCl⟩
    imod (step ι F ℓ Bk R) $$ HCl with HCl
    iapply (ih.rdS ι F ℓ Bk R S (pre ι hv))
    iframe HS HCl
  · iintro HCl
    imod (step ι F ℓ Bk R) $$ HCl with HCl
    iapply (ih.rdG ι F ℓ Bk R (pre ι hv))
    iexact HCl

/-- `enterResLoan` at `mut` / `noDerefShr` while the reservation lives: the owner is opened, its content focused,
    and the rebuilt content put back. -/
theorem placeI_enterResLoan_mut (hE : ClExists GF CI interpI) {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} {k : Capa}
    (hk : k = .mut ∨ k = .noDerefShr) (hsh : τ_c.shape = τ_f.shape)
    (h₁ : v = .resLoan α τ_p τ_c β τ_f) (h₂ : ps' = PathElem.loan :: Pi) (hα : LftLiveOpt Γ α)
    (hp : Ty.PlaceProj Γ τ_c P k τ' Pi) (ih : SemPlaceI GF D Γ τ_c P k τ' Pi) :
    SemPlaceI GF D Γ v P k τ' ps' := by
  subst h₁ h₂
  obtain ⟨α, rfl⟩ : ∃ a, α = some a := by
    cases α with
    | none => exact hα.elim
    | some a => exact ⟨a, rfl⟩
  have hα' : LftLive Γ α := by simpa [LftLiveOpt, LftLive] using hα
  have main : SemPlaceMutI GF D Γ (.resLoan (↑(some α)) τ_p τ_c (↑β) τ_f) P τ' (PathElem.loan :: Pi) := by
    have ihm : SemPlaceMutI GF D Γ τ_c P τ' Pi := by rcases hk with rfl | rfl <;> exact ih
    intro ι F ℓ R g hsa hv
    have hsa' : ShapeAgree D ι τ_c := hsa.mono D fun _ h => (Ty.WellFormed.resLoan_iff.mp h).2.2.2.1
    have hv' : PathElem.deref ∈ Pi → τ_c.ValidLifetimes Γ ∧ BoxSolid ι τ_c := fun h => by
      obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
      cases hb with | resLoan hb => exact ⟨hl.2.2.1, hb⟩
    have e : ∀ τ₁ : Ty, τ₁.shape = τ_f.shape → shareIn ι (.resLoan (↑(some α)) τ_p τ₁ (↑β) τ_f) =
        .life (.edit (shareIn ι τ₁) (shareIn ι τ_p)) (ι.lft (some α)) (.life .none (ι.lft β) (shareIn ι τ_f)) :=
      fun τ₁ h => by rw [shareIn_resLoan h, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt,
        LftVar.toFree?_ofOpt]
    rw [e τ_c hsh]
    set WB : ℚ → tProp GF CI := fun l => iprop(∀ C', RawI.ownG l C' ℓ -∗
          upd (RawI.ownO g (.life (.edit C' (shareIn ι τ_p)) (ι.lft (some α))
            (.life .none (ι.lft β) (shareIn ι τ_f))) ℓ)) with hWB
    refine (clG_openable hα').trans <|
      (clG_mono (Q := upd iprop((∃ z : {l : ℚ // ∀ l₀, g = some l₀ → l₀ < l},
        RawI.ownG z.1 (shareIn ι τ_c) ℓ ∗ RawI.HoleQ z.1 ℓ (WB z.1)) ∗ R)) ?_).trans <|
      clG_run.trans <| (BIUpdate.mono ?_).trans BIUpdate.trans
    · iintro ⟨#Ha, HO, HR⟩
      ihave HD := own_owner_openQ (GF := GF) (Loc := PLoc) (g := g) (C := shareIn ι τ_c) (P := shareIn ι τ_p)
        (U := shareIn ι τ_f) (a := ι.lft (some α)) (b := ι.lft β) (ℓ := ℓ) $$ [HO]
      · isplitl []; iexact Ha; iexact HO
      imod HD with ⟨%l, %hl0, HC, HW⟩
      imodintro
      iframe HR
      iexists ⟨l, hl0⟩
      iframe
    refine (clG_mono sep_exists_right.1).trans <| (clG_exists hE).trans <| exists_elim fun ⟨l, hl0⟩ => ?_
    refine (clG_mono ?_).trans <| (ihm ι F ℓ iprop(RawI.HoleQ l ℓ (WB l) ∗ R) (some l) hsa'
      hv').trans (BIUpdate.mono (clG_mono ?_))
    · rw [ownO_some]
      iintro ⟨⟨HC, HW⟩, HR⟩
      iframe HC HR
      iexact HW
    · iintro ⟨H, HW, HR⟩
      icases H with ⟨%ℓ', %X, %g', %hX, HX, HO, HB⟩
      iframe HR
      iexists ℓ', X, g'
      have hq : RdBy GF D X ℓ ∨ ∃ l₀, g' = some l₀ ∧ l ≤ l₀ := by
        rcases hX.2.2 with h | h
        · obtain ⟨l₁, e, hl'⟩ := h l rfl; exact .inr ⟨l₁, e, hl'⟩
        · exact .inl h
      iapply (pure_andI ⟨hX.1, by
        have hlay : ι.layoutOf (.resLoan (↑(some α)) τ_p τ_c (↑β) τ_f) = ι.layoutOf τ_c := by
          rw [← layout_shareIn, e τ_c hsh]; simp only [Share.layout_life, layout_shareIn]; simp [Interp.layoutOf, Interp.shapeOf, hsh]
        rw [hlay]
        exact hX.2.1, by
          rcases hq with h | ⟨l₁, e₁, hl₁⟩
          · exact .inr h
          · exact .inl fun l₀ e₀ => ⟨l₁, e₁, (hl0 l₀ e₀).le.trans hl₁⟩⟩)
      isplitl [HX]
      · iexact HX
      isplitl [HO]
      · iexact HO
      iapply (quietBy_close (φ := RdBy GF D X) (φ' := RdBy GF D X) (B := RawI.HoleQ l ℓ (WB l)) (fun _ h => h)
        (RawI.holeQ_elim hq) ?_) $$ HB HW
      iintro ⟨HB, HW⟩ %τn %τo %⟨hw, hl, hs⟩ HX HN
      obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv' hw
      have hsh₁ : τ₁.shape = τ_f.shape := (write_shape_proj hp hw' hs).trans hsh
      ihave HB := HB $$ %τn %τ₁ %⟨hw', hl, hs⟩ HX HN
      imod HB
      rw [ownO_some]
      ihave HK := HW $$ %(shareIn ι τ₁) HB
      rw [e τ₁ hsh₁]
      iexact HK
  rcases hk with rfl | rfl <;> exact main

end BorrowCheck.BL.RulesI

module

public import BorrowCheck.BL.Typing.RuleBorrowI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Typing.RuleShrI
public import BorrowCheck.BL.Typing.RuleShrLoanI
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Sem.CellLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: reading through a shared reference (`derefShrBorrow`) and into a shared loan (`enterShrLoan`) at `immut`,
    for a content firm except for live shared loans of firm contents. -/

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
  {Γ : LftCtx} {v τ τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems}

local notation "T" => tProp GF CI

/-- `derefShrBorrow` at `immut`: the pointer cell is crossed, the content of the live reference is seen. -/
theorem placeI_derefShrBorrow_immut (hE : ClExists GF CI interpI)
    {α : Lifetime} (h₁ : v = .shrBorrow (some α) τ) (h₂ : ps = Proj.deref :: P) (h₃ : ps' = PathElem.deref :: Pi)
    (_ : Ty.PlaceProj Γ τ P .immut τ' Pi) (ih : SemPlaceI GF D Γ τ P .immut τ' Pi) :
    SemPlaceI GF D Γ v ps .immut τ' ps' := by
  subst h₁ h₂ h₃
  have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.deref :: Pi →
      (Ty.shrBorrow (some α) τ).ValidLifetimes Γ ∧ BoxSolid ι (.shrBorrow (some α) τ)) →
      LftLive Γ α ∧ (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) := fun ι hv => by
    obtain ⟨hval, hbs⟩ := hv List.mem_cons_self
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    refine ⟨?_, fun _ => ⟨hval.2, by cases hbs with | shrBorrow h => exact h⟩⟩
    have := hval.1
    simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
  have e : ∀ ι : Interp CAtom, shareIn ι (.shrBorrow (some α) τ) =
      .ptr (.shrBorrow (ι.shapeOf τ)) (.life (.read (shareIn ι τ)) (ι.lft (some α)) (.none (ι.layoutOf τ))) :=
    fun ι => by rw [shareIn_shrBorrow]; rfl
  have step : ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (Bk R : T), LftLive Γ α →
      ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι (.shrBorrow (some α) τ)) ℓ ∗ R) ⊢ |==> ∃ ℓ₁ : PLoc,
        ClGo ι F Γ iprop(Timed.liftI (Mem.ptr ℓ (.shrBorrow (ι.shapeOf τ)) ℓ₁ (ι.layoutOf τ)) ∗
          (Timed.liftI (Mem.ptr ℓ (.shrBorrow (ι.shapeOf τ)) ℓ₁ (ι.layoutOf τ)) -∗
            upd (RawI.seenI Bk (shareIn ι τ) ℓ₁)) ∗ R) := fun ι F ℓ Bk R hα => by
    rw [e]
    have hX := seen_shr_x (GF := GF) (Loc := PLoc) (Bk := Bk) (b := .shrBorrow (ι.shapeOf τ))
      (U := shareIn ι τ) (a := ι.lft (some α)) (L := ι.layoutOf τ) (ℓ := ℓ) rfl
    iintro HCl
    ihave HCl := (clGo_alive hα) $$ HCl
    ihave HCl := (clGo_mono ((sep_assoc.2).trans
      ((sep_mono_left hX).trans (IslandsG.upd_frame_r (interp := interpI))))) $$ HCl
    imod clGo_run $$ HCl with HCl
    ihave HCl := (clGo_mono sep_exists_right.mp) $$ HCl
    ihave ⟨%ℓ₁, HCl⟩ := (clGo_exists hE) $$ HCl
    imodintro
    iexists ℓ₁
    iapply (clGo_mono sep_assoc.mp)
    iexact HCl
  have close : ∀ (ι : Interp CAtom) (F : Iface) (ℓ ℓ₁ : PLoc) (Bk R : T),
      ClGo ι F Γ iprop(Timed.liftI (Mem.ptr ℓ (.shrBorrow (ι.shapeOf τ)) ℓ₁ (ι.layoutOf τ)) ∗
          (Timed.liftI (Mem.ptr ℓ (.shrBorrow (ι.shapeOf τ)) ℓ₁ (ι.layoutOf τ)) -∗
            upd (RawI.seenI Bk (shareIn ι τ) ℓ₁)) ∗ R) ⊢ |==> ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι τ) ℓ₁ ∗ R) :=
      fun ι F ℓ ℓ₁ Bk R => by
    iintro HCl
    ihave HCl := clGo_mono (Q := upd iprop(RawI.seenI Bk (shareIn ι τ) ℓ₁ ∗ R)) (by
      iintro ⟨Hp, HW, HR⟩
      ihave H := HW $$ Hp
      iapply (IslandsG.upd_frame_r (interp := interpI) (P := RawI.seenI Bk (shareIn ι τ) ℓ₁) (Q := R))
      isplitl [H]; iexact H; iexact HR) $$ HCl
    iapply clGo_run
    iexact HCl
  refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
  · obtain ⟨hα, hv'⟩ := pre ι hv
    iintro ⟨HS, HCl⟩
    imod (step ι F ℓ Bk R hα) $$ HCl with ⟨%ℓ₁, HCl⟩
    icases clGo_embed.mp $$ HCl with ⟨Hp, HCl⟩
    icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
    ihave HCl := clGo_embed.mpr $$ [Hp HCl]
    · isplitl [Hp]; iexact Hp; iexact HCl
    imod (close ι F ℓ ℓ₁ Bk R) $$ HCl with HCl
    imod (ih.rdS ι F ℓ₁ Bk R S hv') $$ [HS HCl] with ⟨HS, HCl⟩
    · iframe HS HCl
    imodintro
    iframe HS
    iapply (clGo_mono (sep_mono_left (exists_elim fun (z : {ℓ' : PLoc // Leads D S ℓ₁ P ℓ'}) => exists_intro
      (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ (Proj.deref :: P) ℓ'} => RawI.seenI Bk (shareIn ι τ') z.1)
      ⟨z.1, leads_deref hptr z.2⟩)))
    iexact HCl
  · obtain ⟨hα, hv'⟩ := pre ι hv
    iintro HCl
    imod (step ι F ℓ Bk R hα) $$ HCl with ⟨%ℓ₁, HCl⟩
    imod (close ι F ℓ ℓ₁ Bk R) $$ HCl with HCl
    iapply (ih.rdG ι F ℓ₁ Bk R hv')
    iexact HCl

/-- `enterShrLoan` at `immut`: the content of a shared loan is seen. -/
theorem placeI_enterShrLoan_immut {α : Option Lifetime} (h₁ : v = .shrLoan α τ)
    (h₂ : ps' = PathElem.loan :: Pi) (_ : Ty.PlaceProj Γ τ P .immut τ' Pi) (ih : SemPlaceI GF D Γ τ P .immut τ' Pi) :
    SemPlaceI GF D Γ v P .immut τ' ps' := by
  subst h₁ h₂
  have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.loan :: Pi → (Ty.shrLoan (↑α) τ).ValidLifetimes Γ ∧
      BoxSolid ι (.shrLoan (↑α) τ)) → (PathElem.deref ∈ Pi → τ.ValidLifetimes Γ ∧ BoxSolid ι τ) := fun ι hv h => by
    obtain ⟨hl, hb⟩ := hv (List.mem_cons_of_mem _ h)
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hl
    cases hb with | shrLoan hb => exact ⟨hl.2, hb⟩
  have e : ∀ ι : Interp CAtom, shareIn ι (.shrLoan (↑α) τ) = .life .show (ι.lft α) (shareIn ι τ) := fun ι => by
    rw [shareIn_shrLoan, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
  have core : ∀ (ι : Interp CAtom) (F : Iface) (ℓ : PLoc) (Bk R : T),
      ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι (.shrLoan (↑α) τ)) ℓ ∗ R) ⊢ |==>
        ClGo ι F Γ iprop(RawI.seenI Bk (shareIn ι τ) ℓ ∗ R) := fun ι F ℓ Bk R => by
    rw [e]
    exact (clGo_mono (sep_mono_left (seen_show (GF := GF) (Loc := PLoc)))).trans BIUpdate.intro
  refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
  · iintro ⟨HS, HCl⟩
    imod (core ι F ℓ Bk R) $$ HCl with HCl
    iapply (ih.rdS ι F ℓ Bk R S (pre ι hv))
    iframe HS HCl
  · exact (core ι F ℓ Bk R).trans (BIUpdate.mono (ih.rdG ι F ℓ Bk R (pre ι hv))) |>.trans BIUpdate.trans

end BorrowCheck.BL.RulesI

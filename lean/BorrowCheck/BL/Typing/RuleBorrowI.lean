module

public import BorrowCheck.BL.Typing.RuleAssignI
public import BorrowCheck.BL.Typing.RulePlaceI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: through a mutable borrow (`derefMutBorrow` at `mut`) and the mutable borrow (`Rv-MutableBorrow`). -/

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
  {Γ : LftCtx} {v τ' : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}

local notation "T" => tProp GF CI

/-- `derefMutBorrow` at the mutable capability: the pointer cell is crossed, the content of the live borrow
    comes out, the way back writes any content of the same shape. -/
theorem placeI_derefMutBorrow (hE : ClExists GF CI interpI) {α : Lifetime} {τ_p τ_c : Ty}
    (h₁ : v = .mutBorrow (some α) τ_p τ_c) (h₂ : ps = Proj.deref :: P) (h₃ : ps' = PathElem.deref :: Pi)
    (hp : Ty.PlaceProj Γ τ_c P k τ' Pi)
    (_ : k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ih : SemPlaceI GF D Γ τ_c P k τ' Pi) (hd : ∀ β, k ≠ .deref β) : SemPlaceI GF D Γ v ps k τ' ps' := by
  subst h₁ h₂ h₃
  cases k with
  | «mut» | noDerefShr =>
    intro ι F ℓ R g hsa hv
    have hsa' : ShapeAgree D ι τ_c := hsa.mono D fun _ h => (Ty.WellFormed.mutBorrow_iff.mp h).2.2.1
    obtain ⟨hval, hbs⟩ := hv List.mem_cons_self
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hα : LftLive Γ α := by
      have := hval.1
      simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    have hv' : PathElem.deref ∈ Pi → τ_c.ValidLifetimes Γ ∧ BoxSolid ι τ_c := fun _ =>
      ⟨hval.2.2, by cases hbs with | mutBorrow h => exact h⟩
    have e : ∀ τ₁ : Ty, shareIn ι (.mutBorrow (some α) τ_p τ₁) =
        .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ₁))
          (.life (.edit (shareIn ι τ₁) (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ₁))) := fun τ₁ => by
      rw [shareIn_mutBorrow]; rfl
    rw [e]
    have hF := focus_edit_xQ (GF := GF) (Loc := PLoc) (g := g) (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (C := shareIn ι τ_c) (P := shareIn ι τ_p) (a := ι.lft (some α)) (L := ι.layoutOf τ_c) (ℓ := ℓ)
    refine (clG_openable hα).trans <| (clG_mono ((sep_assoc.2.trans (sep_mono_left hF)).trans IslandsG.upd_frame_r)).trans <|
      clG_run.trans <| (BIUpdate.mono ?_).trans BIUpdate.trans
    refine (clG_mono sep_exists_right.1).trans <| (clG_exists hE).trans <| exists_elim fun ℓ₁ => ?_
    refine (clG_mono sep_exists_right.1).trans <| (clG_exists hE).trans <| exists_elim fun l => ?_
    refine (clG_mono ?_).trans <| (ih ι F ℓ₁ iprop(Timed.liftI (Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁
      (ι.layoutOf τ_c)) ∗ RawI.HoleQ l ℓ₁ iprop(∀ C', Timed.liftI (Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁
        (ι.layoutOf τ_c)) -∗ RawI.ownG l C' ℓ₁ -∗ upd (RawI.ownO g (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
          (.life (.edit C' (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c)))) ℓ)) ∗ R) (some l) hsa' hv').trans
      (BIUpdate.mono (clG_mono ?_))
    · rw [ownO_some]
      iintro ⟨⟨Hp, HO, HB⟩, HR⟩
      isplitl [HO]
      · iexact HO
      · iframe HR; iframe Hp; iexact HB
    · iintro ⟨H, Hp, HB, HR⟩
      icases H with ⟨%ℓ', %X, %g', %hX, HX, HO, HBi⟩
      iframe HR
      iexists ℓ', iprop(Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c) ∗ X), g'
      have hc : iprop(Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c) ∗ X) ⊢
          crossed (GF := GF) ℓ (Proj.deref :: P) ℓ' := by
        rw [crossed_deref]
        iintro ⟨Hp, HX⟩
        iexists _, ℓ₁, _
        iframe Hp
        isplitl []
        · iapply (Mem.boxTok_not (GF := GF) (Loc := PLoc) (ℓ' := ℓ₁)
            (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) rfl); iempintro
        iapply hX.1; iexact HX
      have hq : RdBy GF D iprop(Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁
          (ι.layoutOf τ_c) ∗ X) ℓ₁ ∨ ∃ l₀, g' = some l₀ ∧ l ≤ l₀ := by
        rcases hX.2.2 with h | h
        · obtain ⟨l₁, e, hl⟩ := h l rfl; exact .inr ⟨l₁, e, hl⟩
        · exact .inl (rdBy_sep h)
      iapply (pure_andI ⟨hc, by
            iintro ⟨⟨Hp, HX⟩, -⟩
            ihave HL := (Mem.ptr_laid (GF := GF)) $$ Hp
            iapply hX.2.1
            iframe, .inr (rdBy_head (D := D) hc)⟩)
      isplitl [Hp HX]
      · iapply (liftI_sepT (GF := GF)).mpr; iframe Hp; iexact HX
      isplitl [HO]
      · iexact HO
      have hφ₀ : ∀ x, RdBy GF D X x → RdBy GF D iprop(Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p)
          (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c) ∗ X) x := fun _ => rdBy_sep
      iapply (quietBy_close hφ₀ (RawI.holeQ_elim hq) ?_) $$ HBi HB
      iintro ⟨HBi, HB⟩ %τn %τo %⟨hw, hl, hs⟩ HNX HN
      ihave ⟨Hp, HX⟩ := (liftI_sepT (GF := GF)).mp $$ HNX
      obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv' hw
      have hsh : τ₁.shape = τ_c.shape := write_shape_proj hp hw' hs
      ihave HBi := HBi $$ %τn %τ₁ %⟨hw', hl, hs⟩ HX HN
      imod HBi
      rw [ownO_some]
      ihave HK := HB $$ %(shareIn ι τ₁) Hp HBi
      rw [e, shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
      iexact HK
  | immut =>
    have pre : ∀ ι : Interp CAtom, (PathElem.deref ∈ PathElem.deref :: Pi →
        (Ty.mutBorrow (some α) τ_p τ_c).ValidLifetimes Γ ∧ BoxSolid ι (.mutBorrow (some α) τ_p τ_c)) →
        LftLive Γ α ∧ (PathElem.deref ∈ Pi → τ_c.ValidLifetimes Γ ∧ BoxSolid ι τ_c) := fun ι hv => by
      obtain ⟨hval, hbs⟩ := hv List.mem_cons_self
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      refine ⟨?_, fun _ => ⟨hval.2.2, by cases hbs with | mutBorrow h => exact h⟩⟩
      have := hval.1
      simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    have e : ∀ ι : Interp CAtom, shareIn ι (.mutBorrow (some α) τ_p τ_c) =
        .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
          (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c))) := fun ι => by
      rw [shareIn_mutBorrow]; rfl
    refine SemPlaceI.mkRd (fun ι F ℓ Bk R S hv => ?_) (fun ι F ℓ Bk R hv => ?_)
    rotate_left
    · obtain ⟨hα, hv'⟩ := pre ι hv
      rw [e]
      have hX := seen_edit_x (GF := GF) (Loc := PLoc) (Bk := Bk) (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
        (C := shareIn ι τ_c) (P := shareIn ι τ_p) (a := ι.lft (some α)) (L := ι.layoutOf τ_c) (ℓ := ℓ)
      iintro HCl
      ihave HCl := (clGo_openable hα) $$ HCl
      ihave HCl := (clGo_mono ((sep_assoc.2.trans (sep_mono_left hX)).trans
        (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
      imod clGo_run $$ HCl with HCl
      ihave HCl := (clGo_mono sep_exists_right.mp) $$ HCl
      ihave ⟨%ℓ₁, HCl⟩ := (clGo_exists hE) $$ HCl
      ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
      ihave HCl := clGo_mono (Q := upd iprop(RawI.seenI Bk (shareIn ι τ_c) ℓ₁ ∗ R)) (by
        iintro ⟨Hp, HW, HR⟩
        ihave H := HW $$ Hp
        iapply (IslandsG.upd_frame_r (interp := interpI) (P := RawI.seenI Bk (shareIn ι τ_c) ℓ₁) (Q := R))
        isplitl [H]; iexact H; iexact HR) $$ HCl
      imod clGo_run $$ HCl with HCl
      iapply (ih.rdG ι F ℓ₁ Bk R hv')
      iexact HCl
    obtain ⟨hα, hv'⟩ := pre ι hv
    rw [e]
    have hX := seen_edit_x (GF := GF) (Loc := PLoc) (Bk := Bk) (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (C := shareIn ι τ_c) (P := shareIn ι τ_p) (a := ι.lft (some α)) (L := ι.layoutOf τ_c) (ℓ := ℓ)
    iintro ⟨HS, HCl⟩
    ihave HCl := (clGo_openable hα) $$ HCl
    ihave HCl := (clGo_mono ((sep_assoc.2.trans (sep_mono_left hX)).trans
      (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
    imod clGo_run $$ HCl with HCl
    ihave HCl := (clGo_mono sep_exists_right.mp) $$ HCl
    ihave ⟨%ℓ₁, HCl⟩ := (clGo_exists hE) $$ HCl
    ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
    icases clGo_embed.mp $$ HCl with ⟨Hp, HCl⟩
    icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
    ihave HCl := clGo_embed.mpr $$ [Hp HCl]
    · isplitl [Hp]; iexact Hp; iexact HCl
    ihave HCl := clGo_mono (Q := upd iprop(RawI.seenI Bk (shareIn ι τ_c) ℓ₁ ∗ R)) (by
      iintro ⟨Hp, HW, HR⟩
      ihave H := HW $$ Hp
      iapply (IslandsG.upd_frame_r (interp := interpI) (P := RawI.seenI Bk (shareIn ι τ_c) ℓ₁) (Q := R))
      isplitl [H]; iexact H; iexact HR) $$ HCl
    imod clGo_run $$ HCl with HCl
    imod (ih.rdS ι F ℓ₁ Bk R S hv') $$ [HS HCl] with ⟨HS, HCl⟩
    · iframe HS HCl
    imodintro
    iframe HS
    iapply (clGo_mono (sep_mono_left (exists_elim fun (z : {ℓ' : PLoc // Leads D S ℓ₁ P ℓ'}) => exists_intro
      (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ (Proj.deref :: P) ℓ'} => RawI.seenI Bk (shareIn ι τ') z.1)
      ⟨z.1, leads_deref hptr z.2⟩)))
    iexact HCl
  | deref β => exact (hd β rfl).elim

/-- The content of a focused place guarded at a level: the focus's own level when it has one. -/
def ownL (g : Option ℚ) (τ : Share CAtom BCK BC.Shape) (ℓ : PLoc) : T :=
  iprop(∃ l : ℚ, ⌜g = none ∨ g = some l⌝ ∧ RawI.ownG l τ ℓ)

theorem ownG_ownO {g : Option ℚ} {l : ℚ} {τ : Share CAtom BCK BC.Shape} {ℓ : PLoc} (h : g = none ∨ g = some l) :
    RawI.ownG l τ ℓ ⊢@{T} RawI.ownO g τ ℓ := by
  rcases h with rfl | rfl
  · rw [ownO_none]; exact ownG_ownI
  · rw [ownO_some]

theorem ownL_ownO {g : Option ℚ} {τ : Share CAtom BCK BC.Shape} {ℓ : PLoc} : ownL g τ ℓ ⊢@{T} RawI.ownO g τ ℓ := by
  unfold ownL
  refine exists_elim fun l => pure_elim_left fun h => ?_
  rcases h with rfl | rfl
  · rw [ownO_none]; exact ownG_ownI
  · rw [ownO_some]

section MutBorrow

variable (D) in
/-- The facts of PL's state at the place `p` of type `τ` focused at `ℓ'`: it evaluates, only to `ℓ'`, and what
    it reads fits the type's layout. -/
def AddrAt (S : PL.State) (p : Place) (L : Layout BC.Shape) (ℓ' : PLoc) : Prop :=
  (∃ v, PL.Place D S p v ℓ'.path) ∧ ∀ v π', PL.Place D S p v π' → π' = ℓ'.path ∧ Fits D v L

end MutBorrow

end BorrowCheck.BL.RulesI

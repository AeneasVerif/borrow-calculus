module

public import BorrowCheck.BL.Typing.RuleRefWalkI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: the steps of a place at `deref β` through a box (`shrI_box`), to a tuple field (`shrI_field`) and to a
    constructor field (`shrI_cfield`), at any type. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

local notation "T" => tProp GF CI

/-- A constructor field under a shared reference, at the clock's token. -/
theorem shrI_cfieldT {b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)} {i : Nat} (hi : i < σs.length)
    {a : Atom} {ℓ : PLoc} :
    Timed.alive a ∗ RdI ∗ shrI (.con b n σs) a ℓ ⊢@{T} upd iprop(RdI ∗ shrI σs[i] a (Mem.cfield GF ℓ n i)) :=
  shrI_cfield (GF := GF) (Loc := PLoc) hi

theorem placeRef_fieldCons {Γ : LftCtx} {β : Lifetime} {τ' : Ty} {P : List Proj} {Pi : PathElems}
    {Tn : String} {n : Nat} {τs υs : List Ty} {f : Nat} (hf : f < υs.length)
    (ih : SemPlaceRefI GF D β Γ υs[f] P τ' Pi) :
    SemPlaceRefI GF D β Γ (.cons Tn n τs υs) (.consField Tn n f :: P) τ' (.field f :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι υs[f] :=
    hsa.mono D fun _ h => (Ty.WellFormed.cons_iff.mp h).2.2 _ (List.getElem_mem hf)
  have hLF : Mem.laid (GF := GF) ℓ (ι.layoutOf (.cons Tn n τs υs)) ⊢
      Mem.laid (Mem.cfield GF ℓ n f) (ι.layoutOf υs[f]) := by
    obtain ⟨Δ, σ, hw, hsh⟩ := hsa
    have hL : ι.layoutOf (.cons Tn n τs υs) = .base (BC.Shape.adt Tn (τs.map ι.shapeOf)) := by
      rw [← layout_shareIn, shareIn_cons]; rfl
    rw [hL]
    exact Mem.laid_cfield (GF := GF) (Loc := PLoc) (ℓ := ℓ) (conLay_cons (GF := GF) (D := D) hw hsh hf)
  have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
  have hX : RawI.seenI RdI (shareIn ι (.cons Tn n τs υs)) ℓ ⊢@{T}
      upd iprop(Timed.liftI (Mem.cnode ℓ (BC.Shape.adt Tn (τs.map ι.shapeOf)) n (υs.map (shareIn ι)).length) ∗
      (Timed.liftI (Mem.cnode ℓ (BC.Shape.adt Tn (τs.map ι.shapeOf)) n (υs.map (shareIn ι)).length) -∗
        RawI.seenI RdI (shareIn ι υs[f]) (Mem.cfield GF ℓ n f))) := by
    rw [shareIn_cons, ← List.getElem_map (f := shareIn ι)]
    exact seen_cfield (GF := GF) hf'
  have hF : Timed.alive (ι.lft (some β)).atom ∗ RdI ∗ shrI (shareIn ι (.cons Tn n τs υs)) (ι.lft (some β)).atom ℓ ⊢@{T}
      upd iprop(RdI ∗ shrI (shareIn ι υs[f]) (ι.lft (some β)).atom (Mem.cfield GF ℓ n f)) := by
    rw [shareIn_cons, ← List.getElem_map (f := shareIn ι)]
    exact shrI_cfieldT hf'
  iintro ⟨HS, HCl⟩
  ihave ⟨#HL, HCl⟩ := clG_laid_out $$ HCl
  imod clG_shrStart hβ $$ HCl with HCl
  ihave HCl := (clGo_mono ((sep_mono_left hX).trans (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hn, HCl⟩
  icases (cnode_shape (D := D) (S := S)) $$ [HS Hn] with ⟨HS, Hn, %hsh⟩
  · iframe
  ihave HCl := clGo_embed.mpr $$ [Hn HCl]
  · isplitl [Hn]; iexact Hn; iexact HCl
  ihave HCl := clGo_mono (Q := iprop(RawI.seenI RdI (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) ∗
      (shrI (shareIn ι (.cons Tn n τs υs)) (ι.lft (some β)).atom ℓ ∗ R))) (by
    iintro ⟨Hn, HW, Hs, HR⟩
    isplitl [Hn HW]
    · iapply HW; iexact Hn
    iframe HR Hs) $$ HCl
  imod clGo_seenEnd $$ HCl with HCl
  ihave HCl := clG_alive hβ $$ HCl
  imod (clG_shrStep hF) $$ HCl with HCl
  ihave #HL' := hLF $$ HL
  ihave HCl := clG_laid_in $$ [HL' HCl]
  · iframe HL' HCl
  imod (ih ι F (Mem.cfield GF ℓ n f) R S hβ hsa') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clG_mono (sep_mono_left (laid_shr_relead (D := D) (S := S) (ℓ := ℓ) (ℓ₁ := Mem.cfield GF ℓ n f) (P₁ := P)
    (P₂ := Proj.consField Tn n f :: P) fun (ℓ' : PLoc) (h : Leads D S (Mem.cfield GF ℓ n f) P ℓ') =>
      leads_cons hsh (by simpa using hf) h)))
  iexact HCl

theorem placeRef_fieldTupleX {Γ : LftCtx} {β : Lifetime} {τ' : Ty} {P : List Proj} {Pi : PathElems}
    {τs : List Ty} {i : Nat} (hi : i < τs.length)
    (ih : SemPlaceRefI GF D β Γ τs[i] P τ' Pi) :
    SemPlaceRefI GF D β Γ (.tuple τs) (.tupleField i :: P) τ' (.field i :: Pi) :=
  placeRef_fieldTuple hi ih

/-- Through a box under a shared reference: the pointer cell, then the share of the pointee. -/
theorem placeRef_derefBoxAny {Γ : LftCtx} {β : Lifetime} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}
    (hE : ClExists GF CI interpI) (ih : SemPlaceRefI GF D β Γ τ P τ' Pi) :
    SemPlaceRefI GF D β Γ (.box τ) (.deref :: P) τ' (.deref :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τ := hsa.mono D fun _ h => Ty.WellFormed.box_iff.mp h
  rw [shareIn_box]
  iintro ⟨HS, HCl⟩
  ihave ⟨-, HCl⟩ := clG_laid_out $$ HCl
  ihave HCl := clG_alive hβ $$ HCl
  ihave HCl := clG_open.mp $$ HCl
  ihave HCl := clGo_mono (Q := upd iprop(∃ ℓ', Timed.liftI (Mem.ptr ℓ (.box (ι.shapeOf τ)) ℓ' (shareIn ι τ).layout) ∗
      ((Timed.liftI (Mem.ptr ℓ (.box (ι.shapeOf τ)) ℓ' (shareIn ι τ).layout) -∗
        upd iprop(RdI ∗ shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ')) ∗ R))) (by
    iintro ⟨HRd, #Ha, #Hs, HR⟩
    imod (shrI_box (GF := GF) (Loc := PLoc) (b := .box (ι.shapeOf τ)) (τ := shareIn ι τ) (a := ι.lft (some β))
      (ℓ := ℓ) rfl) $$ [HRd] with ⟨%ℓ', Hp, HW⟩
    · iframe Ha HRd Hs
    imodintro
    iexists ℓ'
    iframe) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave ⟨%ℓ', HCl⟩ := clGo_exists hE $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hp, HCl⟩
  icases (ptr_laid_keep (GF := GF)) $$ Hp with ⟨#HL1, Hp⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
  ihave HCl := clGo_embed.mpr $$ [Hp HCl]
  · isplitl [Hp]; iexact Hp; iexact HCl
  ihave HCl := clGo_mono (Q := upd iprop(RdI ∗ (shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ' ∗ R))) (by
    iintro ⟨Hp, HW, HR⟩
    ihave H := HW $$ Hp
    imod H with ⟨HRd, Hs⟩
    imodintro
    iframe) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := clG_open.mpr $$ HCl
  rw [layout_shareIn] at *
  ihave HCl := clG_laid_in $$ [HL1 HCl]
  · iframe HL1 HCl
  imod (ih ι F ℓ' R S hβ hsa') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clG_mono (sep_mono_left (laid_shr_relead (D := D) (S := S) (ℓ := ℓ) (ℓ₁ := ℓ') (P₁ := P)
    (P₂ := Proj.deref :: P) fun (ℓ'' : PLoc) (h : Leads D S ℓ' P ℓ'') => leads_deref hptr h)))
  iexact HCl

/-- Through a stored `&mut` under a shared reference at `β ⊑ α`: the pointer cell, then the share of the content. -/
theorem placeRef_derefMutBorrow {Γ : LftCtx} {β : Lifetime} {τ' : Ty} {P : List Proj} {Pi : PathElems}
    (hE : ClExists GF CI interpI) {α : Lifetime} {τ_p τ_c : Ty} (hle : LftLe Γ (some β) (some α))
    (ih : SemPlaceRefI GF D β Γ τ_c P τ' Pi) :
    SemPlaceRefI GF D β Γ (.mutBorrow (some α) τ_p τ_c) (.deref :: P) τ' (.deref :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τ_c := hsa.mono D fun _ h => (Ty.WellFormed.mutBorrow_iff.mp h).2.2.1
  obtain ⟨α', e, hα⟩ := hle.live_right β rfl hβ
  cases e
  have e : shareIn ι (.mutBorrow (some α) τ_p τ_c) = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c))) := by
    rw [shareIn_mutBorrow]; rfl
  rw [e]
  iintro ⟨HS, HCl⟩
  ihave ⟨-, HCl⟩ := clG_laid_out $$ HCl
  ihave HCl := clG_incl hβ hle $$ HCl
  ihave HCl := clG_alive hα $$ HCl
  ihave HCl := clG_alive hβ $$ HCl
  ihave HCl := clG_open.mp $$ HCl
  ihave HCl := clGo_mono (Q := upd iprop(∃ ℓ', Timed.liftI (Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ'
      (ι.layoutOf τ_c)) ∗ ((Timed.liftI (Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ' (ι.layoutOf τ_c)) -∗
        upd iprop(RdI ∗ shrI (shareIn ι τ_c) (ι.lft (some β)).atom ℓ')) ∗ R))) (by
    iintro ⟨HRd, #Ha, #Hm, #Hi, #Hs, HR⟩
    imod (shrI_edit (GF := GF) (Loc := PLoc) (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (C := shareIn ι τ_c) (P := shareIn ι τ_p) (m := ι.lft (some α)) (L := ι.layoutOf τ_c) (a := ι.lft (some β))
      (ℓ := ℓ)) $$ [HRd] with ⟨%ℓ', Hp, HW⟩
    · iframe Hi Ha Hm HRd Hs
    imodintro
    iexists ℓ'
    iframe) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave ⟨%ℓ', HCl⟩ := clGo_exists hE $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hp, HCl⟩
  icases (ptr_laid_keep (GF := GF)) $$ Hp with ⟨#HL1, Hp⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
  ihave HCl := clGo_embed.mpr $$ [Hp HCl]
  · isplitl [Hp]; iexact Hp; iexact HCl
  ihave HCl := clGo_mono (Q := upd iprop(RdI ∗ (shrI (shareIn ι τ_c) (ι.lft (some β)).atom ℓ' ∗ R))) (by
    iintro ⟨Hp, HW, HR⟩
    ihave H := HW $$ Hp
    imod H with ⟨HRd, Hs⟩
    imodintro
    iframe) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := clG_open.mpr $$ HCl
  ihave HCl := clG_laid_in $$ [HL1 HCl]
  · iframe HL1 HCl
  imod (ih ι F ℓ' R S hβ hsa') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clG_mono (sep_mono_left (laid_shr_relead (D := D) (S := S) (ℓ := ℓ) (ℓ₁ := ℓ') (P₁ := P)
    (P₂ := Proj.deref :: P) fun (ℓ'' : PLoc) (h : Leads D S ℓ' P ℓ'') => leads_deref hptr h)))
  iexact HCl

end BorrowCheck.BL.RulesI

end

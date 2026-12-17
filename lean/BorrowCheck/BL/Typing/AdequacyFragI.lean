module

public import BorrowCheck.BL.Typing.AdequacyClosedI
public import BorrowCheck.BL.Typing.FragSoundI
public import BorrowCheck.BL.Typing.FragNamesI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L7: BC's soundness on the FRAGMENT, without any hypothesis on open fields: the contracts by Löb induction from
    `evalBlockF_sound`, the type-level side on a well-formed context (`sideT_closed`). -/

namespace BorrowCheck.BL.AdequacyI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.RulesI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI Timed
open Islands2 (Codes IReq RegG NMap Pin)

/-- The type-level side on a well-formed context: no type-level field is open (`Forgettable-Adt`:
    `forg_adt_of_budget`). -/
theorem sideT_closed {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) : SideT D :=
  sideT_of_open hD fun _ => ⟨⟩

section Contracts

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [LeafI GF BCK] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI] [IslandsSeatLive GF CI interpI] [LeafValI GF D] [LeafFnI GF D]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  [IslandsIdxDead GF CI interpI] [IslandsIdxA GF CI interpI] [IslandsIdxUA GF CI interpI] [IslandsIdxLA GF CI interpI]

/-- A function whose body is in the fragment meets its contract, under the contracts one step later. -/
theorem fun_soundF (hD : D.WellFormed) (T : SideT D) {f_d : FunDecl} {hwf : f_d.WellFormed D}
    (h : f_d.BorrowChecksF D hwf) : ▷ ContractsI GF D hD ⊢ fnSpecI GF D f_d hwf.validLftCtx := by
  obtain ⟨Out, hb, hret₀⟩ := h
  have hret : ∀ o ∈ Out, o ∈ retOutB D f_d hwf.validLftCtx := fun o ho => hret₀ o ho
  unfold fnSpecI
  iintro #HC
  iintro !> %σ %ι %E %F %J %⟨hA, hJ, hok⟩ HF HCl
  obtain ⟨Out', hsub', -, -, hsem⟩ := evalBlockF_sound (GF := GF) hD T hb (Inv.fnEnv_wf hwf) hwf.bodySymbolicIds
  iapply wpB_monoI fun r => postI_mono (fun o ho => hret o (hsub' ho)) r
  iapply (hsem E σ ι F J hA hJ (hok.inv (Inv.fnEnv_wf hwf)))
  isplitr
  · iexact HC
  · iframe

theorem contracts_soundF (hD : D.WellFormed) (T : SideT D) (hB : ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.BorrowChecksF D (hD.funDecl hf)) : ⊢ ContractsI GF D hD := by
  have hstep : ▷ ContractsI GF D hD ⊢ ContractsI GF D hD := by
    unfold ContractsI
    exact forall_intro fun f => forall_intro fun f_d => forall_intro fun hf => fun_soundF hD T (hB f f_d hf)
  iapply loeb
  iintro #IH
  iapply hstep
  iexact IH

end Contracts

theorem contractsR_soundF {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D] [PLHeapGS GF] [WpGS GF] [PLDecls D]
    (Rg : Registry GF D) (hD : D.WellFormed) (T : SideT D) (hB : ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.BorrowChecksF D (hD.funDecl hf)) : ⊢ ContractsR Rg hD := by
  let _ := Rg.tok; let _ := Rg.tok0; let _ := Rg.leaf; let _ := Rg.isl; let _ := Rg.idx; let _ := Rg.own; let _ := Rg.leafVal; let _ := Rg.leafFn; let _ := Rg.live; have := Rg.fin; have := Rg.ix; have := Rg.ixW; have := Rg.ixHead; have := Rg.ixDead; have := Rg.ixA; have := Rg.ixUA; have := Rg.ixLA
  exact contracts_soundF hD T hB

/-- BC is sound on the fragment: a program whose functions borrow-check in the fragment, its declarations well
    formed, started at a function `f(u32) -> u32`, never gets stuck, and if it stops it has
    returned with a `u32` in its output variable. No hypothesis on open fields. -/
theorem bc_sound_frag_at {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D] [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    (hD : D.WellFormed) (hF : D.FragChecks) {f : String} {v : UInt32} {S_e : PL.State}
    {b : Block} (hinit : PL.ProgramInit D f v S_e b) :
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) := by
  have T := sideT_closed hD
  have _ : PLDecls D := ⟨hD⟩
  obtain ⟨hD', hB'⟩ := hF.named
  refine PL.Logic.wpB_safe (GF := GF) 0 ?_
  intro _ _
  iintro
  imod PL.Logic.heap_init_empty (GF := GF) (D := D) with ⟨%inst, HS, Hcur⟩
  imod (main_start hD T.typeSound hinit) $$ [HS Hcur] with ⟨%Rg, HS, Hwp⟩
  · iframe
  ihave HC := contractsR_soundF Rg hD T hB'
  ispecialize Hwp $$ HC
  imodintro
  iexists inferInstance, _
  iframe HS Hwp
  iintro %res %S' HS ⟨%hres, %b, %c, %⟨hb, hc⟩, Hcur, Hpt⟩
  icases +keep PL.Logic.curEnv_agree $$ HS Hcur with %hE
  icases PL.Logic.pointsTo_readC $$ HS Hpt with %hrc
  ipureintro
  rw [envLoc_eq hb] at hrc
  refine ⟨hres, ?_⟩
  obtain ⟨bv, rfl⟩ : ∃ bv, c = .int .u32 bv := by
    cases c with
    | bool _ => rcases hc with hc | hc <;> simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hc
    | int τ bv =>
      rcases hc with hc | hc
      · simp only [BC.Literal.Val.toType, BC.Literal.Val.ty, Ty.lit.injEq, Literal.Ty.int.injEq] at hc
        subst hc
        exact ⟨bv, rfl⟩
      · simp at hc
  exact ⟨UInt32.ofBitVec bv, .move rfl (.base rfl (hE ▸ hb) hrc.read (.base rfl rfl rfl))⟩

omit [Adts] in
/-- `bc_sound_frag_at` for every declaration context, the declared types read by the nominal unfolding of `D`. -/
theorem bc_sound_frag {GF : BundledGFunctors} {D : DeclCtx} [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap] :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    ∀ (hD : D.WellFormed), D.FragChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  fun hD hF _ _ _ _ hinit =>
    @bc_sound_frag_at (Adts.ofDeclsNom D) GF D (AdtsDecls.ofDeclsNom D) _ _ _ _ _ _ _ _ _ _ _ _ hD hF _ _ _ _ hinit

omit [Adts] in
/-- THE RESULT: BC is sound on the fragment, at the concrete ghost functors `bcGF`, for every declaration
    context, with no hypothesis beyond the program's own checks. -/
theorem bc_sound_frag_closed (D : DeclCtx) :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    ∀ (hD : D.WellFormed), D.FragChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  bc_sound_frag (GF := bcGF) (D := D)

end BorrowCheck.BL.AdequacyI

module

public import BorrowCheck.BL.Typing.RuleShrLoanI
public import BorrowCheck.BL.Typing.RulePlaceI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Sem.SettledLoc
public import BorrowCheck.BL.Typing.RuleCopyI
public import BorrowCheck.BL.Sem.ShrReadsLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: the steps of a place at the capability `deref β` (`SemPlaceRefI`, a shared reference walked along the
    place, laid at each type), under the reader's theorems `shrStart` and `seen_ref`: base, the three loans (a
    reserved one of two contents of one shape), `fieldTuple`, `derefShrBorrow`; `derefBox`, `derefMutBorrow` and
    `fieldCons` in `RuleRefBoxI`.
    `Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan` with the walk from the place record, at any final type: the
    end is read by the address fact of the share (`shr_readsI`) and fits by the layout carried along the walk. -/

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

section Read

/-- A reading started from a reference held in the clock. -/
theorem clG_shrStart {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {β : Lifetime} {ℓ : PLoc} {R : tProp GF CI}
    {τ : Ty} (hβ : LftLive Γ β) :
    ClG ι F Γ iprop(shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ ∗ R) ⊢ |==>
      ClGo ι F Γ iprop(RawI.seenI RdI (shareIn ι τ) ℓ ∗ (shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ ∗ R)) := by
  refine (clG_alive hβ).trans ((clGo_mono ?_).trans clGo_run)
  iintro ⟨HRd, #Ha, #Hs, HR⟩
  ihave H := (RawI.shrStart (Loc := PLoc) (Val := PL.Value) (K := BCK) (B := BC.Shape)) $$ [HRd]
  · isplitl []; iexact Ha
    isplitl []; iexact Hs
    iexact HRd
  imod H
  imodintro
  iframe
  iexact Hs

/-- A reading ends: the reader's token goes back into the clock. -/
theorem clGo_seenEnd {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {σ : Share CAtom BCK BC.Shape} {ℓ' : PLoc}
    {Q : tProp GF CI} :
    ClGo ι F Γ iprop(RawI.seenI RdI σ ℓ' ∗ Q) ⊢ |==> ClG ι F Γ Q :=
  (clGo_mono ((sep_mono_left (seen_end (GF := GF))).trans (IslandsG.upd_frame_r (interp := interpI)))).trans clGo_run

/-- One step of a shared reference that needs the reader's token and its lifetime alive, at the clock. -/
theorem clG_shrStep {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {a : Atom} {σ σ' : Share CAtom BCK BC.Shape}
    {ℓ ℓ' : PLoc} {R : tProp GF CI}
    (h : Timed.alive a ∗ RdI ∗ shrI σ a ℓ ⊢@{T} upd iprop(RdI ∗ shrI σ' a ℓ')) :
    ClG ι F Γ iprop(Timed.alive a ∗ (shrI σ a ℓ ∗ R)) ⊢ |==> ClG ι F Γ iprop(shrI σ' a ℓ' ∗ R) := by
  refine (clGo_mono ?_).trans clGo_run
  iintro ⟨HR, Ha, HS, HQ⟩
  imod h $$ [Ha HR HS] with ⟨HR, HS⟩
  · iframe Ha HR HS
  imodintro
  iframe

end Read

section ShrBorrowBorrow

theorem seen_refPtr {ι : Interp CAtom} {α : Lifetime} {τ : Ty} {Bk Q : tProp GF CI} {ℓ : PLoc} :
    Timed.alive (ι.lft (some α)).atom ∗ (RawI.seenI Bk (shareIn ι (.shrBorrow (some α) τ)) ℓ ∗ Q) ⊢@{T}
      upd iprop(∃ ℓ₁, Timed.liftI (Mem.ptr ℓ (.shrBorrow (ι.shapeOf τ)) ℓ₁ (ι.layoutOf τ)) ∗
        ((Timed.liftI (Mem.ptr ℓ (.shrBorrow (ι.shapeOf τ)) ℓ₁ (ι.layoutOf τ)) -∗
          upd iprop(shrI (shareIn ι τ) (ι.lft (some α)).atom ℓ₁ ∗ Bk)) ∗ Q)) := by
  rw [shareIn_shrBorrow, show LftVar.toFree? (some (LftVar.free α)) = some α from rfl]
  iintro ⟨#Ha, Hs, HR⟩
  imod (seen_ref (GF := GF) (Loc := PLoc) (Bk := Bk) (b := .shrBorrow (ι.shapeOf τ)) (ℓ := ℓ) (U := shareIn ι τ)
    (a := ι.lft (some α)) (L := ι.layoutOf τ) rfl) $$ [Hs] with ⟨%ℓ₁, Hp, HW⟩
  · iframe Ha Hs
  imodintro
  iexists ℓ₁
  iframe

end ShrBorrowBorrow

section Steps

variable {Γ : LftCtx} {β : Lifetime} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}

theorem clG_laid_out {ι : Interp CAtom} {F : Iface} {ℓ : PLoc} {L : Layout BC.Shape} {X R : T} :
    ClG ι F Γ iprop((Timed.liftI (Mem.laid ℓ L) ∗ X) ∗ R) ⊢ Mem.laid ℓ L ∗ ClG ι F Γ iprop(X ∗ R) :=
  (clG_mono sep_assoc.1).trans clG_embed.1

theorem clG_laid_in {ι : Interp CAtom} {F : Iface} {ℓ : PLoc} {L : Layout BC.Shape} {X R : T} :
    Mem.laid ℓ L ∗ ClG ι F Γ iprop(X ∗ R) ⊢ ClG ι F Γ iprop((Timed.liftI (Mem.laid ℓ L) ∗ X) ∗ R) :=
  clG_embed.2.trans (clG_mono sep_assoc.2)

theorem laid_shr_relead {S : PL.State} {ℓ ℓ₁ : PLoc} {P₁ P₂ : List Proj} {U : Share CAtom BCK BC.Shape}
    {a : Atom} {L : Layout BC.Shape} (h : ∀ ℓ', Leads D S ℓ₁ P₁ ℓ' → Leads D S ℓ P₂ ℓ') :
    iprop(∃ z : {ℓ' : PLoc // Leads D S ℓ₁ P₁ ℓ'}, Timed.liftI (Mem.laid z.1 L) ∗ shrI U a z.1) ⊢@{T}
      iprop(∃ z : {ℓ' : PLoc // Leads D S ℓ P₂ ℓ'}, Timed.liftI (Mem.laid z.1 L) ∗ shrI U a z.1) :=
  exists_elim fun z => exists_intro
    (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ P₂ ℓ'} => iprop(Timed.liftI (Mem.laid z.1 L) ∗ shrI U a z.1))
    ⟨z.1, h z.1 z.2⟩

theorem ptr_laid_keep {ℓ ℓ' : PLoc} {b : BC.Shape} {L : Layout BC.Shape} :
    Mem.ptr (GF := GF) ℓ b ℓ' L ⊢ Mem.laid ℓ' L ∗ Mem.ptr (GF := GF) ℓ b ℓ' L :=
  (and_intro Mem.ptr_laid .rfl).trans persistent_and_sep_mp

theorem placeRef_base : SemPlaceRefI GF D β Γ τ [] τ [] := by
  intro ι F ℓ R S _ _
  refine (sep_mono_right (clG_mono (sep_mono_left ?_))).trans BIUpdate.intro
  exact exists_intro (Ψ := fun z : {ℓ' : PLoc // Leads D S ℓ [] ℓ'} =>
    iprop(Timed.liftI (Mem.laid z.1 (ι.layoutOf τ)) ∗ shrI (shareIn ι τ) (ι.lft (some β)).atom z.1)) ⟨ℓ, leads_nil⟩

open Timed (dead) in
theorem placeRef_enterMutLoan {α : Option Lifetime} (hd : LftDead Γ α) (ih : SemPlaceRefI GF D β Γ τ P τ' Pi) :
    SemPlaceRefI GF D β Γ (.mutLoan α τ) P τ' (.loan :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τ := hsa.mono D fun _ h => (Ty.WellFormed.mutLoan_iff.mp h).1
  have hL : ι.layoutOf (.mutLoan (↑α) τ) = ι.layoutOf τ := by simp only [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  have hD : dead (ι.lft α).atom ∗ shrI (shareIn ι (.mutLoan (↑α) τ)) (ι.lft (some β)).atom ℓ ⊢@{T}
      shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ := by cases α <;> exact shrI_dead
  rw [hL]
  refine (sep_mono_right ((clG_dead hd).trans (clG_mono ?_))).trans (ih ι F ℓ R S hβ hsa')
  iintro ⟨Hd, ⟨HL, HS⟩, HR⟩
  iframe HL HR
  iapply hD; iframe

theorem placeRef_enterShrLoan {α : Option Lifetime} (ih : SemPlaceRefI GF D β Γ τ P τ' Pi) :
    SemPlaceRefI GF D β Γ (.shrLoan α τ) P τ' (.loan :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τ := hsa.mono D fun _ h => (Ty.WellFormed.shrLoan_iff.mp h).1
  have hL : ι.layoutOf (.shrLoan (↑α) τ) = ι.layoutOf τ := by simp only [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  rw [hL]
  exact (sep_mono_right (clG_mono (sep_mono_left (sep_mono_right shrI_show)))).trans (ih ι F ℓ R S hβ hsa')

theorem placeRef_enterResLoan {α δ : Option Lifetime} {τ_p τ_c τ_f : Ty} (hs : τ_c.shape = τ_f.shape)
    (hle : LftLe Γ (some β) α) (ih : SemPlaceRefI GF D β Γ τ_c P τ' Pi) :
    SemPlaceRefI GF D β Γ (.resLoan α τ_p τ_c δ τ_f) P τ' (.loan :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τ_c := hsa.mono D fun _ h => (Ty.WellFormed.resLoan_iff.mp h).2.2.2.1
  have hL : ι.layoutOf (.resLoan (↑α) τ_p τ_c (↑δ) τ_f) = ι.layoutOf τ_c := by
    simp only [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  rw [hL, shareIn_resLoan hs]
  have hlα := Inv.live_of_le hle hβ
  cases α with
  | none => exact hlα.elim
  | some α =>
    have h1 : ClG ι F Γ iprop(shrI (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α))
        (.life .none (ι.lft (LftVar.toFree? δ)) (shareIn ι τ_f))) (ι.lft (some β)).atom ℓ ∗
          (Timed.liftI (Mem.laid ℓ (ι.layoutOf τ_c)) ∗ R)) ⊢
        |==> ClG ι F Γ iprop(shrI (shareIn ι τ_c) (ι.lft (some β)).atom ℓ ∗ (Timed.liftI (Mem.laid ℓ (ι.layoutOf τ_c)) ∗ R)) :=
      ((clG_incl hβ hle).trans ((clG_alive hβ).trans (clG_alive hlα))).trans clG_shrOwner
    refine (sep_mono_right ((clG_mono (sep_assoc.1.trans sep_left_comm.1)).trans
      (h1.trans (BIUpdate.mono (clG_mono (sep_left_comm.1.trans sep_assoc.2)))))).trans ?_
    iintro ⟨HS, HCl⟩
    imod HCl
    iapply (ih ι F ℓ R S hβ hsa')
    iframe HS HCl

theorem placeRef_fieldTuple
    {τs : List Ty} {i : Nat} (hi : i < τs.length)
    (ih : SemPlaceRefI GF D β Γ τs[i] P τ' Pi) :
    SemPlaceRefI GF D β Γ (.tuple τs) (.tupleField i :: P) τ' (.field i :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τs[i] := hsa.mono D fun _ h => Ty.WellFormed.tuple_iff.mp h _ (List.getElem_mem hi)
  have hi' : i < (τs.map (shareIn ι)).length := by simpa using hi
  have hL : ι.layoutOf (.tuple τs) = .tuple (τs.map (shareIn ι) |>.map Share.layout) := by
    rw [← layout_shareIn, shareIn_tuple, Share.layout_tuple]
  have hLi : (τs.map (shareIn ι) |>.map Share.layout)[i]'(by simpa using hi) = ι.layoutOf τs[i] := by
    simp [layout_shareIn]
  have hLF : Mem.laid (GF := GF) ℓ (ι.layoutOf (.tuple τs)) ⊢ Mem.laid (Mem.field GF ℓ i) (ι.layoutOf τs[i]) := by
    rw [hL]
    iintro #HL
    ihave HL := (Mem.laid_field (GF := GF) (Loc := PLoc) (ℓ := ℓ) (by simpa using hi)) $$ HL
    rw [hLi]
    iexact HL
  have hX : RawI.seenI RdI (shareIn ι (.tuple τs)) ℓ ⊢@{T} upd iprop(Timed.liftI (Mem.node ℓ (τs.map (shareIn ι)).length) ∗
      (Timed.liftI (Mem.node ℓ (τs.map (shareIn ι)).length) -∗ RawI.seenI RdI (shareIn ι τs[i]) (Mem.field GF ℓ i))) := by
    rw [shareIn_tuple, ← List.getElem_map (f := shareIn ι)]
    exact seen_field (GF := GF) hi'
  have hF : Timed.alive (ι.lft (some β)).atom ∗ RdI ∗ shrI (shareIn ι (.tuple τs)) (ι.lft (some β)).atom ℓ ⊢@{T}
      upd iprop(RdI ∗ shrI (shareIn ι τs[i]) (ι.lft (some β)).atom (Mem.field GF ℓ i)) := by
    rw [shareIn_tuple, ← List.getElem_map (f := shareIn ι)]
    exact shrI_field (GF := GF) hi'
  iintro ⟨HS, HCl⟩
  ihave ⟨#HL, HCl⟩ := clG_laid_out $$ HCl
  imod clG_shrStart hβ $$ HCl with HCl
  ihave HCl := (clGo_mono ((sep_mono_left hX).trans (IslandsG.upd_frame_r (interp := interpI)))) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := (clGo_mono sep_assoc.mp) $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hn, HCl⟩
  icases +keep BorrowCheck.PL.Logic.shapeAt_readC (D := D) (S := S) (k := ℓ.kind) (π := ℓ.path)
    (s := .tuple (τs.map (shareIn ι)).length) $$ HS Hn with %hsh
  ihave HCl := clGo_embed.mpr $$ [Hn HCl]
  · isplitl [Hn]; iexact Hn; iexact HCl
  ihave HCl := clGo_mono (Q := iprop(RawI.seenI RdI (shareIn ι τs[i]) (Mem.field GF ℓ i) ∗
      (shrI (shareIn ι (.tuple τs)) (ι.lft (some β)).atom ℓ ∗ R))) (by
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
  imod (ih ι F (Mem.field GF ℓ i) R S hβ hsa') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clG_mono (sep_mono_left (laid_shr_relead (D := D) (S := S) (ℓ := ℓ) (ℓ₁ := Mem.field GF ℓ i) (P₁ := P)
    (P₂ := Proj.tupleField i :: P) fun (ℓ' : PLoc) (h : Leads D S (Mem.field GF ℓ i) P ℓ') =>
      leads_tuple (by simpa using hsh) hi h)))
  iexact HCl

theorem placeRef_derefShrBorrow (hE : ClExists GF CI interpI)
    {α : Lifetime} (hle : LftLe Γ (some β) (some α)) (ih : SemPlaceRefI GF D β Γ τ P τ' Pi) :
    SemPlaceRefI GF D β Γ (.shrBorrow (some α) τ) (.deref :: P) τ' (.deref :: Pi) := by
  intro ι F ℓ R S hβ hsa
  have hsa' : ShapeAgree D ι τ := hsa.mono D fun _ h => (Ty.WellFormed.shrBorrow_iff.mp h).1
  obtain ⟨α', e, hα⟩ := hle.live_right β rfl hβ
  cases e
  iintro ⟨HS, HCl⟩
  ihave ⟨#HL0, HCl⟩ := clG_laid_out $$ HCl
  imod clG_shrStart hβ $$ HCl with HCl
  ihave HCl := clGo_alive hα $$ HCl
  ihave HCl := (clGo_mono seen_refPtr) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave ⟨%ℓ₁, HCl⟩ := (clGo_exists hE) $$ HCl
  icases clGo_embed.mp $$ HCl with ⟨Hp, HCl⟩
  icases (ptr_laid_keep (GF := GF)) $$ Hp with ⟨#HL1, Hp⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
  ihave HCl := clGo_embed.mpr $$ [Hp HCl]
  · isplitl [Hp]; iexact Hp; iexact HCl
  ihave HCl := clGo_mono (Q := upd iprop(RdI ∗ (shrI (shareIn ι τ) (ι.lft (some α)).atom ℓ₁ ∗ R))) (by
    iintro ⟨Hp, HW, -, HR⟩
    ihave H := HW $$ Hp
    imod H with ⟨Hs, HRd⟩
    imodintro
    iframe) $$ HCl
  imod clGo_run $$ HCl with HCl
  ihave HCl := (clG_open (interpR := interpI)).2 $$ HCl
  ihave HCl := clG_incl hβ hle $$ HCl
  ihave HCl := clG_mono (Q := iprop(shrI (shareIn ι τ) (ι.lft (some β)).atom ℓ₁ ∗ R)) (by
    iintro ⟨#Hi, #Hs, HR⟩
    iframe HR
    iapply (shrI_shorten (GF := GF) (U := shareIn ι τ) (a := ι.lft (some α)) (b' := ι.lft (some β)) (ℓ := ℓ₁))
    isplitl []; iexact Hi; iexact Hs) $$ HCl
  ihave HCl := clG_laid_in $$ [HL1 HCl]
  · iframe HL1 HCl
  imod (ih ι F ℓ₁ R S hβ hsa') $$ [HS HCl] with ⟨HS, HCl⟩
  · iframe HS HCl
  imodintro
  iframe HS
  iapply (clG_mono (sep_mono_left (laid_shr_relead (D := D) (S := S) (ℓ := ℓ) (ℓ₁ := ℓ₁) (P₁ := P)
    (P₂ := Proj.deref :: P) fun (ℓ' : PLoc) (h : Leads D S ℓ₁ P ℓ') => leads_deref hptr h)))
  iexact HCl

end Steps

section Glue

theorem placeEval_append {S : PL.State} {π π₁ π' : PL.Path} {v v₁ w : PL.Value} {P₁ P₂ : List Proj}
    (h₁ : PL.PlaceEval D S π v P₁ v₁ π₁) (h₂ : PL.PlaceEval D S π₁ v₁ P₂ w π') :
    PL.PlaceEval D S π v (P₁ ++ P₂) w π' := by
  induction h₁ with
  | base hP hw hπ => subst hP hw hπ; simpa using h₂
  | deref hv hP hr hp hc _ ih => subst hP; exact .deref hv rfl hr hp hc (ih h₂)
  | fieldTuple hv hi hP _ ih => subst hP; exact .fieldTuple hv hi rfl (ih h₂)
  | fieldAdt hv hi hP _ ih => subst hP; exact .fieldAdt hv hi rfl (ih h₂)

/-- PL's evaluation of `p ++ Ps`: `p` read at `ℓp`, `Ps` leading from `ℓp` to `ℓ'`, a value observed at `ℓ'`. -/
theorem addrAt_of_leads {S : PL.State} {E : PL.Env} {p : Place} {ℓp ℓ' : PLoc} {Ps : List Proj} {v' : PL.Value}
    {L : Layout BC.Shape} (hR : ReadsAt D S E p ℓp) (henv : S.env = E) (hL : Leads D S ℓp Ps ℓ')
    (hv' : PL.Logic.StateReadC S ℓ'.path ℓ'.kind.tags v') (hfit : Fits D v' L) : AddrAt D S (p ++ Ps) L ℓ' := by
  obtain ⟨v₀, hv₀, he⟩ := hL v' hv'
  have hpl : PL.Place D S (p ++ Ps) v' ℓ'.path := by
    cases hR v₀ hv₀ henv with
    | base hp hl hr he₀ => subst hp; exact .base rfl hl hr (placeEval_append he₀ he)
  refine ⟨⟨v', hpl⟩, fun v π hpl' => ?_⟩
  obtain ⟨rfl, rfl⟩ := PL.Place.deterministic hpl hpl'
  exact ⟨rfl, hfit⟩

end Glue

/-- The read at the place of a live shared reference held in the clock, the frame holding no busy end. -/
theorem clG_shr_reads {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {β : Lifetime}
    {U : Share CAtom BCK BC.Shape} {ℓ : PLoc} {R : T} {S : PL.State} (hβ : LftLive Γ β) (hR : NoBusyT R) :
    stateInterp D S ∗ ClG ι F Γ iprop(shrI U (ι.lft (some β)).atom ℓ ∗ R) ⊢
      |==> (⌜∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v⌝ ∗ stateInterp D S ∗
        ClG ι F Γ iprop(shrI U (ι.lft (some β)).atom ℓ ∗ R)) := by
  refine (sep_mono_right (clG_alive hβ)).trans ?_
  iintro ⟨HS, Hc⟩
  have hupd : ClGo (interp := interpI) ι F Γ iprop(RdI ∗ Timed.alive (ι.lft (some β)).atom ∗
        shrI U (ι.lft (some β)).atom ℓ ∗ R) ∗ stateInterp D S ⊢
      |==> ((⌜∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v⌝ ∗ stateInterp D S) ∗
        ClGo (interp := interpI) ι F Γ iprop(RdI ∗ shrI U (ι.lft (some β)).atom ℓ ∗ R)) :=
    clGo_cl_upd fun w X hX => by
      have hRX : NoBusyT iprop(R ∗ X) := noBusyT_sep hR (hX.trans (Timed.only_imp fun _ _ h => h.elim))
      iintro ⟨Hc, HS⟩
      ihave Hc := IslandsG.cl_mono (interp := interpI) (Q := iprop(RdI ∗ (Timed.alive (ι.lft (some β)).atom ∗
        shrI U (ι.lft (some β)).atom ℓ) ∗ (R ∗ X))) (by iintro ⟨⟨HR, Ha, Hs, HQ⟩, HX⟩; iframe) $$ Hc
      imod (shr_readsI (GF := GF) (Loc := PLoc) (S := S) (U := U) (a := (ι.lft (some β)).atom) (ℓ := ℓ) hRX) $$ [Hc HS]
        with ⟨%hr, Hc, HS⟩
      · iframe
      imodintro
      isplitl [HS]
      · isplitl []
        · ipureintro; exact hr
        · iexact HS
      · have hclm : iprop(RdI ∗ (Timed.alive (ι.lft (some β)).atom ∗ shrI U (ι.lft (some β)).atom ℓ) ∗ (R ∗ X)) ⊢@{tProp GF CI}
            iprop((RdI ∗ shrI U (ι.lft (some β)).atom ℓ ∗ R) ∗ X) := by
          iintro ⟨HR, ⟨-, Hs⟩, HQ, HX⟩; iframe
        iapply (IslandsG.cl_mono (interp := interpI) hclm)
        iexact Hc
  ihave Hc := clG_open.mp $$ Hc
  imod hupd $$ [Hc HS] with ⟨⟨%hr, HS⟩, Hc⟩
  · iframe
  imodintro
  isplit
  · ipureintro; exact hr
  iframe HS
  iapply clG_open.mpr
  iexact Hc

/-- `Rv-SharedBorrow-Borrow`, at the level of values: any final type. -/
theorem semRvV_shrBorrowBorrow (O : PlaceOracle GF D)
    (hX : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj}
    {α β : Lifetime} (hp : O.ok Γ Ω p .immut (.shrBorrow (some α) τ_l) π) (hβ : LftLive Γ β)
    (hl : LftGe Γ (some α) (some β)) (hτ : O.tok Γ τ_l P (.deref β) τ π') :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow (p ++ Proj.deref :: P)) (.shrBorrow (some (LftVar.free β)) τ) Ω := by
  intro E σ ι F J hA hJ hok hn S
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  have eB : shareIn ι (.shrBorrow (some (LftVar.free β)) τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))) := by
    rw [shareIn_shrBorrow]; rfl
  have hsub : (Rvalue.shrBorrow (p ++ Proj.deref :: P)).subst σ = .shrBorrow (p ++ Proj.deref :: P) := by
    simp [Rvalue.subst]
  have hsa : ShapeAgree D ι τ_l :=
    ⟨Δ, σ, (Ty.WellFormed.shrBorrow_iff.mp (Inv.placeProj_wf hok.wf (O.toBC hp))).1, hA.shape⟩
  have hnb : NoBusyT (GF := GF) iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) := noBusyT_sep envOwnI_noBusy hJ
  rw [hsub]
  iintro ⟨-, HS, Hcur, Hcl⟩
  icases +keep (BorrowCheck.PL.Logic.curEnv_agree (D := D)) $$ HS Hcur with %henv
  imod (env_seenI O hp hok.ok hn (envSolid_of_agree hA Ω) S) $$ [HS Hcl] with ⟨HS, %Bk, Hcl⟩
  · iframe
  ihave Hcl := (clGo_mono sep_exists_right.mp) $$ Hcl
  ihave ⟨%z, Hcl⟩ := (clGo_exists hX) $$ Hcl
  ihave Hcl := clGo_alive hα $$ Hcl
  ihave Hcl := (clGo_mono seen_refPtr) $$ Hcl
  imod clGo_run $$ Hcl with Hcl
  ihave ⟨%ℓ₁, Hcl⟩ := (clGo_exists hX) $$ Hcl
  icases clGo_embed.mp $$ Hcl with ⟨Hp, Hcl⟩
  icases (ptr_laid_keep (GF := GF)) $$ Hp with ⟨#HL1, Hp⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %hptr
  ihave Hcl := clGo_embed.mpr $$ [Hp Hcl]
  · isplitl [Hp]; iexact Hp; iexact Hcl
  ihave Hcl := clGo_mono (Q := upd iprop(RdI ∗ (shrI (shareIn ι τ_l) (ι.lft (some α)).atom ℓ₁ ∗
      (envOwnI GF D (envLoc E) ι Ω ∗ J)))) (by
    iintro ⟨Hp, HW, HB, HJ⟩
    ihave H := HW $$ Hp
    imod H with ⟨Hs, Hbk⟩
    ihave ⟨HRd, HE⟩ := HB $$ Hbk
    imodintro
    iframe) $$ Hcl
  imod clGo_run $$ Hcl with Hcl
  ihave Hcl := (clG_open (interpR := interpI)).2 $$ Hcl
  ihave Hcl := clG_incl hβ hl $$ Hcl
  ihave Hcl := clG_mono (Q := iprop(shrI (shareIn ι τ_l) (ι.lft (some β)).atom ℓ₁ ∗
      (envOwnI GF D (envLoc E) ι Ω ∗ J))) (by
    iintro ⟨#Hi, #Hs, HR⟩
    iframe HR
    iapply (shrI_shorten (GF := GF) (U := shareIn ι τ_l) (a := ι.lft (some α)) (b' := ι.lft (some β)) (ℓ := ℓ₁))
    isplitl []; iexact Hi; iexact Hs) $$ Hcl
  ihave Hcl := clG_laid_in $$ [HL1 Hcl]
  · iframe HL1 Hcl
  imod ((O.tokSound hτ (by cases Inv.placeProj_formed hok.2.1 (O.toBC hp); assumption) : SemPlaceRefI GF D β Γ τ_l P τ π') ι F ℓ₁ _ S hβ hsa) $$ [HS Hcl] with ⟨HS, Hcl⟩
  · iframe HS Hcl
  ihave Hcl := (clG_mono sep_exists_right.mp) $$ Hcl
  ihave ⟨%z', Hcl⟩ := (clG_exists hX) $$ Hcl
  obtain ⟨ℓ', hL⟩ := z'
  ihave ⟨#HLd, Hcl⟩ := clG_laid_out $$ Hcl
  imod (clG_shr_reads hβ hnb) $$ [HS Hcl] with ⟨%hr, HS, Hcl⟩
  · iframe HS Hcl
  obtain ⟨v', hr'⟩ := hr
  icases (laid_fits (D := D) (S := S) (ℓ := ℓ') (L := ι.layoutOf τ)) $$ HS HLd with %hfits
  have hfit' := hfits v' hr'
  have haddr : AddrAt D S (p ++ Proj.deref :: P) (ι.layoutOf τ) ℓ' :=
    addrAt_of_leads z.2 henv (leads_deref hptr hL) hr' hfit'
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
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓ' (ι.layoutOf τ))).mpr $$ [HLd Hcl]
    · isplitl []; iexact HLd; iexact Hcl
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
      · iapply (Timed.liftI_mono hP : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓ') (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓ')); iexact HK) $$ Hcl
    imodintro
    iframe
  | _ => simp_all

theorem rv_shrBorrowBorrow (hD : D.WellFormed) (O : PlaceOracle GF D) (ts : TypeSound D)
    (hX : ClExists GF CI interpI) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {p : Place}
    {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj} {α β : Lifetime}
    (e : rv = .shrBorrow (p ++ Proj.deref :: P)) (hp : O.ok Γ Ω p .immut (.shrBorrow (some α) τ_l) π)
    (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β)) (hτ : O.tok Γ τ_l P (.deref β) τ π')
    (hvl : Ty.ValidLifetimes Γ τ) (eτ : τ_rv = .shrBorrow (some β) τ) :
    SemRvI GF D hD Δ Γ Ω rv τ_rv Ω := by
  have hev : EvalRv D Δ Γ Ω rv τ_rv Ω := .shrBorrowBorrow e (O.toBC hp) hβ hl (O.tokBC hτ) hvl eτ
  subst e eτ
  exact assign_tailF hD hX ts hev (semRvV_shrBorrowBorrow O hX hp hβ hl hτ)

/-- PL's evaluation of `p ++ Ps` from the address of `p`. -/
theorem addrAt_of_addr {S : PL.State} {p : Place} {ℓp ℓ' : PLoc} {Ps : List Proj} {v' : PL.Value}
    {L₀ L : Layout BC.Shape} (hA : AddrAt D S p L₀ ℓp) (hL : Leads D S ℓp Ps ℓ')
    (hv' : PL.Logic.StateReadC S ℓ'.path ℓ'.kind.tags v') (hfit : Fits D v' L) : AddrAt D S (p ++ Ps) L ℓ' := by
  obtain ⟨v₀, hv₀, he⟩ := hL v' hv'
  obtain ⟨⟨v, hpl⟩, -⟩ := hA
  obtain rfl := PL.StateRead.deterministic (place_read hpl) hv₀.read
  have hpl' : PL.Place D S (p ++ Ps) v' ℓ'.path := by
    cases hpl with
    | base hp hl hr he₀ => subst hp; exact .base rfl hl hr (placeEval_append he₀ he)
  refine ⟨⟨v', hpl'⟩, fun v π hpl'' => ?_⟩
  obtain ⟨rfl, rfl⟩ := PL.Place.deterministic hpl' hpl''
  exact ⟨rfl, hfit⟩

/-- `Rv-SharedBorrow-Loan` with a projection, at the level of values. -/
theorem semRvV_shrBorrowLoanWalk [IslandsSeatLive GF CI interpI] (hD : D.WellFormed)
    (O : PlaceOracle GF D)
    (hX : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj}
    {α β : Lifetime}
    (hp : O.ok Γ Ω p .noDerefShr (.shrLoan (some (LftVar.free α)) τ_l) π) (hβ : LftLive Γ β)
    (hl : LftGe Γ (some α) (some β)) (hτ : O.tok Γ τ_l P (.deref β) τ π')
 :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow (some (LftVar.free β)) τ) Ω := by
  intro E σ ι F J hA hJ hok hn S
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  have eL : shareIn ι (.shrLoan (some (LftVar.free α)) τ_l) = .life .show (ι.lft (some α)) (shareIn ι τ_l) := by
    rw [shareIn_shrLoan]; rfl
  have eB : shareIn ι (.shrBorrow (some (LftVar.free β)) τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))) := by
    rw [shareIn_shrBorrow]; rfl
  have hsub : (Rvalue.shrBorrow (p ++ P)).subst σ = .shrBorrow (p ++ P) := by simp [Rvalue.subst]
  have hsa : ShapeAgree D ι τ_l :=
    ⟨Δ, σ, (Ty.WellFormed.shrLoan_iff.mp (Inv.placeProj_wf hok.wf (O.toBC hp))).1, hA.shape⟩
  have hnb : NoBusyT (GF := GF) iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) := noBusyT_sep envOwnI_noBusy hJ
  have hLl : ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l) = ι.layoutOf τ_l := by
    simp only [Interp.layoutOf, Interp.shapeOf, Ty.shape]
  rw [hsub]
  iintro ⟨#HF, HS, Hcur, Hcl⟩
  imod (envFocusAddr O hX (.inr rfl) hp hok hA hJ hn S) $$ [HS Hcur Hcl] with ⟨HS, Hcur, Hcl⟩
  · iframe HS Hcur Hcl; iexact HF
  ihave Hcl := clG_mono (Q := iprop(∃ a : PLoc × IProp GF × Option ℚ,
      Timed.liftI iprop(⌜AddrAt D S p (ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l)) a.1⌝) ∗
      Timed.liftI (Mem.laid a.1 (ι.layoutOf τ_l)) ∗ Timed.liftI a.2.1 ∗
      (RawI.ownO a.2.2 (shareIn ι (.shrLoan (some (LftVar.free α)) τ_l)) a.1 ∗ (∀ (τn : Ty) (Ω'' : Env), ⌜Env.Write Ω π τn Ω'' ∧
        ι.layoutOf τn = ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l) ∧
        τn.shape = (Ty.shrLoan (some (LftVar.free α)) τ_l).shape⌝ → Timed.liftI a.2.1 -∗
        RawI.ownO a.2.2 (shareIn ι τn) a.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω'')) ∗ J))) (by
      iintro ⟨⟨%ℓ', %X, %g, %had, #HL0, HX, HO, HB⟩, HJ⟩
      ihave HO := ownL_ownO $$ HO
      iexists (ℓ', X, g)
      isplitl []
      · iapply (Timed.liftI_mono (pure_intro (φ := AddrAt D S p
          (ι.layoutOf (.shrLoan (some (LftVar.free α)) τ_l)) ℓ') had :
          (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
        iempintro
      isplitl []
      · rw [hLl] at *; iexact HL0
      iframe) $$ Hcl
  ihave ⟨%a, Hcl⟩ := clG_exists hX $$ Hcl
  obtain ⟨ℓp, X, g⟩ := a
  icases clG_embed.mp $$ Hcl with ⟨Had, Hcl⟩
  icases Had with %hadp
  icases clG_embed.mp $$ Hcl with ⟨#HLp, Hcl⟩
  ihave Hcl := clG_alive (P := iprop(Timed.liftI X ∗
    (RawI.ownO g (shareIn ι (.shrLoan (some (LftVar.free α)) τ_l)) ℓp ∗ _ ∗ J))) hα $$ Hcl
  ihave Hcl := clG_incl hβ hl $$ Hcl
  ihave Hcl := clG_lives $$ Hcl
  ihave Hcl := clG_mono (Q := upd iprop(shrI (shareIn ι τ_l) (ι.lft (some β)).atom ℓp ∗
      (envOwnI GF D (envLoc E) ι Ω ∗ J))) (by
    iintro ⟨#HLv, #Hinc, #Ha, HX, HO, HB, HJ⟩
    rw [eL] at *
    imod reshareO (GF := GF) (a := ι.lft (some α)) (τ := shareIn ι τ_l) (ℓ := ℓp) (g := g)
      (fun _ => shareIn_solid ι hA.solid τ_l) $$ [HO] with ⟨HO, #Hsh⟩
    · isplitl []; iexact Ha; iexact HO
    ihave HO := @id (RawI.ownO (GF := GF) g (.life .show (ι.lft (some α)) (shareIn ι τ_l)) ℓp ⊢@{T}
      RawI.ownO g (shareIn ι (.shrLoan (some (LftVar.free α)) τ_l)) (ℓp, X, g).1) .rfl $$ HO
    ihave HE := HB $$ %(.shrLoan (some (LftVar.free α)) τ_l) %Ω %⟨envWrite_self (O.toBC hp), rfl, rfl⟩ HX HO
    imod HE
    imodintro
    iframe HE HJ
    iapply (shrI_shorten (GF := GF) (U := shareIn ι τ_l) (a := ι.lft (some α)) (b' := ι.lft (some β)) (ℓ := ℓp))
    isplitl []; iexact Hinc; iexact Hsh) $$ Hcl
  imod clG_run $$ Hcl with Hcl
  ihave Hcl := clG_laid_in $$ [HLp Hcl]
  · iframe HLp Hcl
  imod ((O.tokSound hτ (by cases Inv.placeProj_formed hok.2.1 (O.toBC hp); assumption) : SemPlaceRefI GF D β Γ τ_l P τ π') ι F ℓp _ S hβ hsa) $$ [HS Hcl] with ⟨HS, Hcl⟩
  · iframe HS Hcl
  ihave Hcl := (clG_mono sep_exists_right.mp) $$ Hcl
  ihave ⟨%z', Hcl⟩ := (clG_exists hX) $$ Hcl
  obtain ⟨ℓ', hL⟩ := z'
  ihave ⟨#HLd, Hcl⟩ := clG_laid_out $$ Hcl
  imod (clG_shr_reads hβ hnb) $$ [HS Hcl] with ⟨%hr, HS, Hcl⟩
  · iframe HS Hcl
  obtain ⟨v', hr'⟩ := hr
  icases (laid_fits (D := D) (S := S) (ℓ := ℓ') (L := ι.layoutOf τ)) $$ HS HLd with %hfits
  have hfit' := hfits v' hr'
  have haddr : AddrAt D S (p ++ P) (ι.layoutOf τ) ℓ' := addrAt_of_addr hadp hL hr' hfit'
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
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓ' (ι.layoutOf τ))).mpr $$ [HLd Hcl]
    · isplitl []; iexact HLd; iexact Hcl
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
      · iapply (Timed.liftI_mono hP : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓ') (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓ')); iexact HK) $$ Hcl
    imodintro
    iframe
  | _ => simp_all

theorem rv_shrBorrowLoanWalk [IslandsSeatLive GF CI interpI] (hD : D.WellFormed)
    (O : PlaceOracle GF D) (ts : TypeSound D)
    (hX : ClExists GF CI interpI) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {p : Place}
    {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj} {α β : Lifetime} (e : rv = .shrBorrow (p ++ P))
    (hp : O.ok Γ Ω p .noDerefShr (.shrLoan (some (LftVar.free α)) τ_l) π) (hβ : LftLive Γ β)
    (hl : LftGe Γ (some α) (some β)) (hτ : O.tok Γ τ_l P (.deref β) τ π') (hvl : Ty.ValidLifetimes Γ τ)
    (eτ : τ_rv = .shrBorrow (some (LftVar.free β)) τ)
 :
    SemRvI GF D hD Δ Γ Ω rv τ_rv Ω := by
  have hev : EvalRv D Δ Γ Ω rv τ_rv Ω := .shrBorrowLoan e (O.toBC hp) hβ hl (O.tokBC hτ) hvl eτ
  subst e eτ
  exact assign_tailF hD hX ts hev (semRvV_shrBorrowLoanWalk hD O hX hp hβ hl hτ)

end BorrowCheck.BL.RulesI

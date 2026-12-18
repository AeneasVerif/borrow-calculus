module

public import BorrowCheck.BL.Typing.AdequacyEntryI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L7: the general closed entry — lifetime parameters (fresh live atoms at the top), type arguments at closed BC
    types (`Eval-Call`'s premises at `Δ = ∅`), inputs literals and tuples of them, any output type. The top is a
    caller with an empty environment: `call_body_viaAt`, then `callee_exit`. -/

namespace BorrowCheck.BC

/-- The lifetime context of the top: the lifetime parameters live, not frozen, the declared constraints. -/
def FunDecl.topCtx (f_d : FunDecl) (hc : ∀ c ∈ f_d.lifetimeConstraints,
    c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes) : LftCtx where
  live := f_d.lifetimes.toFinset
  frozen := ∅
  constraints := f_d.lifetimeConstraints.toFinset
  frozenLive := by simp
  liveValid c h := by simpa using hc c (List.mem_toFinset.1 h)

end BorrowCheck.BC

namespace BorrowCheck.BL.AdequacyI

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.RulesI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI Timed
open Islands2 (Codes IReq RegG RegExG NMap Pin ExEntry)

attribute [local instance] RawI.cellAtDecI

/-- A closed value of a type: literals, and tuples of them. -/
inductive DataVal (D : DeclCtx) : PL.Value → Ty → Prop
  | lit {c : BC.Literal.Val} {l : BC.Literal.Ty} : c.HasType (.lit l) → DataVal D (.lit c) (.lit l)
  | tuple {vs : List PL.Value} {τs : List Ty} : vs.length = τs.length →
      (∀ i (h₁ : i < vs.length) (h₂ : i < τs.length), DataVal D vs[i] τs[i]) → DataVal D (.tuple vs) (.tuple τs)

/-- A program started at `f` with type arguments `τs` and inputs `vs`: `Eval-Call`'s premises at the top. -/
inductive ProgramInitT (D : DeclCtx) (f : String) (τs : List Ty) (vs : List PL.Value) (S_e : PL.State)
    (b : Block) : Prop
  | init : ∀ {f_d : FunDecl} {σ : Subst} (hwf : f_d.WellFormed D),
      D.HasFunDecl f f_d →
      τs.length = f_d.typeVars.length →
      (∀ j (hj : j < τs.length), Ty.LiveLifetimes (f_d.topCtx hwf.validLftCtx) τs[j]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D .empty τs[j]) →
      (∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D .empty) →
      (∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D .empty τs[j]) →
      (∀ j (hj : j < τs.length), f_d.varIsForget j = true →
        Forgettable D .empty (f_d.topCtx hwf.validLftCtx) ∅ false τs[j]) →
      (∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅) →
      σ.tyVars = (f_d.substParams (f_d.lifetimes.map some) τs).tyVars →
      vs.length = f_d.inputs.length →
      (∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length), DataVal D vs[k] (f_d.inputs[k].2.subst σ)) →
      PL.AllocFrame ⟨∅, []⟩ (callVars f_d σ vs).reverse S_e →
      b = Block.subst σ f_d.body → ProgramInitT D f τs vs S_e b

/-- The output value: it fits the layout of the output type, and is a literal of it at a literal type. -/
def OutVal (D : DeclCtx) (τ : Ty) (v : PL.Value) : Prop :=
  Fits D v (layoutOf τ) ∧ ∀ l, τ = .lit l → ∃ c : BC.Literal.Val, v = .lit c ∧ c.HasType (.lit l)

theorem LftCtx.eq_of {Γ Γ' : LftCtx} (h₁ : Γ.live = Γ'.live) (h₂ : Γ.frozen = Γ'.frozen)
    (h₃ : Γ.constraints = Γ'.constraints) : Γ = Γ' := by
  cases Γ; cases Γ'; simp only at h₁ h₂ h₃; subst h₁ h₂ h₃; rfl

theorem substParams_self_lftVars {f_d : FunDecl} {τs : List Ty} {α : Lifetime} (h : α ∈ f_d.lifetimes) :
    (f_d.substParams (f_d.lifetimes.map some) τs).lftVars α = some α := by
  simp only [callSubst_lftVars rfl, h, ↓reduceIte]
  simp only [callAct]
  obtain ⟨j, hj⟩ : ∃ j, f_d.lifetimes.findIdx? (fun β => decide (β = α)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨α, h, by simp⟩)
  obtain ⟨hjl, hje, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  simp only [hj, List.getElem?_eq_getElem hjl, Option.getD_some]
  simpa using hje

section Data

variable {D : DeclCtx}

theorem DataVal.fits {v : PL.Value} {τ : Ty} (h : DataVal D v τ) : Fits D v (layoutOf τ) := by
  induction h with
  | lit hc => exact fits_lit_hasType hc
  | @tuple vs τs hl _ ih =>
    have e : layoutOf (Ty.tuple τs) = .tuple (τs.map layoutOf) := by
      simp [layoutOf, Ty.shape, List.map_map, Function.comp_def]
    rw [e]
    refine Fits.tuple (List.forall₂_iff_get.2 ⟨by simp [hl], fun i h₁ h₂ => ?_⟩)
    simpa using ih i h₁ (by omega)

theorem DataVal.laid {v : PL.Value} {τ : Ty} (h : DataVal D v τ) : v.Laid D := by
  induction h with
  | lit => exact .lit _
  | tuple hl _ ih =>
    refine .tuple fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih i hi (by omega)

end Data

variable [Adts]

section Values

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [PLDecls D] [IslandsTok GF CI] [IslandsIdxTok0 GF CI]
  [IslandsExTok GF] [IslandsTokBind GF CI]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

theorem valsI_of {ι : Interp CAtom} : ∀ {τs : List Ty} {vs : List PL.Value}, vs.length = τs.length →
    (∀ i (h₁ : i < vs.length) (h₂ : i < τs.length), (emp : T) ⊢ valI (GF := GF) (Loc := PLoc) (shareIn ι τs[i]) vs[i]) →
    (emp : T) ⊢ valsI (GF := GF) (Loc := PLoc) (τs.map (shareIn ι)) vs
  | [], [], _, _ => valsI_nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | τ :: τs, v :: vs, hl, h =>
    (emp_sep.2.trans (sep_mono (h 0 (by simp) (by simp))
      (valsI_of (by simpa using hl) fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂)))).trans
      valsI_cons_intro

theorem dataVal_valI {ι : Interp CAtom} {v : PL.Value} {τ : Ty} (h : DataVal D v τ) :
    (emp : T) ⊢ valI (GF := GF) (Loc := PLoc) (shareIn ι τ) v := by
  induction h with
  | @lit c l hc =>
    rw [shareIn_lit, valI]
    exact (Timed.liftI_mono (pure_intro ⟨c, rfl, hc⟩ : (emp : IProp GF) ⊢ _))
  | @tuple vs τs hl _ ih =>
    rw [shareIn_tuple]
    exact (valsI_of hl ih).trans (valI_tuple_intro rfl)

theorem dataVals_ownVsI {ι : Interp CAtom} {τs : List Ty} {vs : List PL.Value} (hl : vs.length = τs.length)
    (h : ∀ k (h₁ : k < vs.length) (h₂ : k < τs.length), DataVal D vs[k] τs[k]) :
    (emp : T) ⊢ RulesI.ownVsI (GF := GF) (τs.map (shareIn ι)) vs := by
  refine Entails.trans ?_ (RawI.ownVsI_mk (ρs := τs.map (shareIn ι)))
  exact emp_sep.2.trans (sep_mono satVs_refl (valsI_of hl fun i h₁ h₂ => dataVal_valI (h i h₁ h₂)))

end Values

section Clock

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [PLDecls D] [IslandsTok GF CI] [IslandsIdxTok0 GF CI]
  [IslandsExTok GF] [IslandsTokBind GF CI] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

theorem clG_freshList {F : Iface} {P : tProp GF CI} : ∀ (αs : List Lifetime) {ι : Interp CAtom} {Γ : LftCtx},
    αs.Nodup → (∀ α ∈ αs, α ∉ Γ) →
    ClG (interpR := interpI) ι F Γ P ⊢ |==> ∃ (ι' : Interp CAtom) (Γ' : LftCtx),
      ⌜F.Keeps ι ι' ∧ Γ'.live = Γ.live ∪ αs.toFinset ∧ Γ'.frozen = Γ.frozen ∧ Γ'.constraints = Γ.constraints⌝ ∗
        ClG (interpR := interpI) ι' F Γ' P
  | [], ι, Γ, _, _ => by
    iintro H
    imodintro
    iexists ι, Γ
    iframe H
    ipureintro
    exact ⟨Iface.Keeps.refl, by simp, rfl, rfl⟩
  | α :: αs, ι, Γ, hnd, hα => by
    have hα' := hα α List.mem_cons_self
    have hβ : ∀ β ∈ αs, β ∉ Γ.addLive α := fun β hβ hm => by
      change β ∈ insert α Γ.live at hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact (List.nodup_cons.1 hnd).1 hβ
      · exact hα β (List.mem_cons_of_mem _ hβ) hm
    iintro H
    imod clG_freshK hα' $$ H with ⟨%a, %hk, H⟩
    imod clG_freshList αs (List.nodup_cons.1 hnd).2 hβ $$ H with ⟨%ι', %Γ', %⟨hk', h1, h2, h3⟩, H⟩
    imodintro
    iexists ι', Γ'
    iframe H
    ipureintro
    refine ⟨hk.trans hk', ?_, h2, h3⟩
    rw [h1]
    change insert α Γ.live ∪ αs.toFinset = Γ.live ∪ (α :: αs).toFinset
    ext x; simp

theorem clG_constrainList {F : Iface} {P : tProp GF CI} {ι : Interp CAtom} (hP : Stable P) :
    ∀ (cs : List LftConstraint) {Γ : LftCtx}, (∀ c ∈ cs, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live) →
    ClG (interpR := interpI) ι F Γ P ⊢ |==> ∃ Γ' : LftCtx,
      ⌜Γ'.live = Γ.live ∧ Γ'.frozen = Γ.frozen ∧ Γ'.constraints = Γ.constraints ∪ cs.toFinset⌝ ∗
        ClG (interpR := interpI) ι F Γ' P
  | [], Γ, _ => by
    iintro H
    imodintro
    iexists Γ
    iframe H
    ipureintro
    simp
  | c :: cs, Γ, hc => by
    have h0 := hc c List.mem_cons_self
    iintro H
    imod clG_constrainS (α := c.shorter) (β := c.longer) h0.1 h0.2 hP $$ H with H
    imod clG_constrainList hP cs (Γ := Γ.addConstraint ⟨c.shorter, c.longer⟩ h0.1 h0.2)
      (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) $$ H with ⟨%Γ', %⟨h1, h2, h3⟩, H⟩
    imodintro
    iexists Γ'
    iframe H
    ipureintro
    refine ⟨h1, h2, ?_⟩
    rw [h3]
    change insert c Γ.constraints ∪ cs.toFinset = Γ.constraints ∪ (c :: cs).toFinset
    ext x; simp

/-- The clock of the top: fresh live atoms for the lifetime parameters, the declared constraints added. -/
theorem clG_top {f_d : FunDecl} (hc : LftOk f_d) (hnd : f_d.lifetimes.Nodup) :
    IslandsG.Cl (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := CI)
        (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI) ⊢
      |==> ∃ ι : Interp CAtom, ⌜Iface.top.Keeps ι₀ ι⌝ ∗
        ClG (interpR := interpI) ι Iface.top (f_d.topCtx hc) (emp : tProp GF CI) := by
  iintro H
  ihave H := (IslandsG.cl_mono (sep_mono_right (sep_mono_right (sep_mono_right sep_emp.2))) :
    IslandsG.Cl (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := CI)
        (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI) ⊢
    IslandsG.Cl startW iprop(
      liftI (IslandsEx.StackTop (GF := GF) (C := CI)
        (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
      liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI ∗ emp)) $$ H
  ihave H := clG_start (Γ := LftCtx.empty) (ι := ι₀) rfl (fun _ => rfl) $$ H
  imod clG_freshList f_d.lifetimes hnd (fun _ _ h => Finset.notMem_empty _ h) $$ H with ⟨%ι, %Γ₁, %⟨hk, h1, h2, h3⟩, H⟩
  imod clG_constrainList stable_emp f_d.lifetimeConstraints (Γ := Γ₁) (fun c hm => by
    rw [h1]; exact ⟨by simpa [LftCtx.empty] using (hc c hm).1, by simpa [LftCtx.empty] using (hc c hm).2⟩) $$ H
    with ⟨%Γ₂, %⟨g1, g2, g3⟩, H⟩
  have e : Γ₂ = f_d.topCtx hc := LftCtx.eq_of (by rw [g1, h1]; simp [LftCtx.empty, FunDecl.topCtx])
    (by rw [g2, h2]; rfl) (by rw [g3, h3]; simp [LftCtx.empty, FunDecl.topCtx])
  subst e
  imodintro
  iexists ι
  iframe H
  ipureintro
  exact hk

end Clock

section Entry

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

theorem shareIn_out_lit {ι ι' : Interp CAtom} {σ : Subst} {τ : Ty} {l : BC.Literal.Ty}
    (he : ι'.args = (ι.subst σ).args) (h : τ.subst σ = .lit l) : shareIn ι' τ = .val (.lit l) := by
  cases τ <;> simp [Ty.subst] at h
  · subst h; rfl
  · rw [shareIn_var, he, Interp.subst_ty, h]; rfl

/-- What the output value of a share is, given its layout and its leaf at a literal type. -/
theorem ownVI_outVal {τ : Ty} {s : Share CAtom BCK BC.Shape} {v : PL.Value} (hl : s.layout = layoutOf τ)
    (hlit : ∀ l, τ = .lit l → s = .val (.lit l)) :
    RawI.ownVI (GF := GF) (Loc := PLoc) s v ⊢@{T} ⌜OutVal D τ v⌝ := by
  by_cases hτ : ∃ l, τ = .lit l
  · obtain ⟨l, rfl⟩ := hτ
    rw [hlit l rfl]
    refine (ownVI_val_elim (GF := GF) (Loc := PLoc) (B := BC.Shape) (k := (.lit l : BCK)) (v := v)).trans ?_
    refine exists_elim fun k' => pure_elim_left fun ⟨_, hk⟩ => ?_
    cases k' with
    | lit l' =>
      refine (RawI.liftI_pure (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (φ := ∃ c : BC.Literal.Val, v = .lit c ∧ c.HasType (.lit l'))).trans (pure_mono ?_)
      rintro ⟨c, rfl, hc⟩
      have hc' := hasType_of_leAll hk hc
      exact ⟨fits_lit_hasType hc', fun l'' e => ⟨c, rfl, by cases e; exact hc'⟩⟩
    | fn _ | item _ _ | ty _ | args _ => exact hk.elim
  · refine (ownVI_fits (GF := GF) (Loc := PLoc) (τ := s) (v := v)).trans (pure_mono fun h => ⟨?_, fun l e => (hτ ⟨l, e⟩).elim⟩)
    rw [← hl]; exact h

/-- The exit of the top: the callee's return read on its clock gives the output value and its cell. -/
theorem top_exit [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (ts : TypeSound D) (ms : MoveSound D) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {ι : Interp CAtom} {Γ : LftCtx} {σp : Subst}
    (hsh : ι.layoutOf (f_d.output.subst σp) = layoutOf (f_d.output.subst σp)) {E_f : PL.Env} (res : Result)
    (S : PL.State) :
    stateInterp D S ∗ iprop(⌜res = .return⌝ ∗ callRetAt GF D [] ι Iface.top Γ
        (f_d.lftCtx (hD.funDecl hf).validLftCtx) (ι.subst σp) ⟨[]⟩ emp f_d (hD.funDecl hf).validLftCtx E_f) ⊢
      |={⊤}=> (stateInterp D S ∗ iprop(⌜res = .return⌝ ∗ ∃ v, ⌜OutVal D (f_d.output.subst σp) v⌝ ∗ curEnv E_f ∗
        pointsTo (envLoc E_f outVar).kind (envLoc E_f outVar).path v)) := by
  have hwf := hD.funDecl hf
  unfold callRetAt postI plFrame
  iintro ⟨HS, %hres, %F', %bd, %σf, %σs, %J_post, %J_base, %⟨hr, hAfr, -⟩, %Γ'', %Ωf, %ι'', %⟨hm, hk, -⟩, ⟨Hcur, -, -⟩, Hcl⟩
  obtain ⟨Γ₂, Ω₂, e, hbot, ⟨τ_out, hτo, hsubo⟩, hle, hnm⟩ := hm
  cases e
  have hA'' := hAfr.keeps hk
  have hl : (shareIn ι'' f_d.output).layout = layoutOf (f_d.output.subst σp) := by
    rw [layout_shareIn, ← hsh, ← Interp.layoutOf_subst]
    simp only [Interp.layoutOf, Interp.shapeOf, hk.1]
  ihave Hcl := clG_subtype ts hA'' $$ Hcl
  ihave Hcl := clG_complete ms hA'' hwf.outputMoveable $$ Hcl
  imod clG_updEOut2 clExists (callee_exit (η := envLoc E_f) hwf hnm hbot hτo hsubo
    (hsubo.wf_bwd hD (FunDecl.WellFormed.typesWf hwf _ (by simp)))) $$ Hcl with ⟨%v, Hpt, -, Hcl⟩
  icases clG_pure ((sep_mono_left (ownVI_outVal (D := D) hl fun l e => shareIn_out_lit hk.1 e)).trans sep_elim_left) $$ Hcl
    with ⟨%hov, -⟩
  imod spt_pointsTo (D := D) (k := (envLoc E_f outVar).kind) v (envLoc E_f outVar).path $$ [HS Hpt] with ⟨HS, Hpt⟩
  · iframe
  imodintro
  iframe HS
  isplitr
  · ipureintro; exact hres
  iexists v
  iframe
  ipureintro; exact hov

/-- The semantic entry: the top is a caller with an empty environment, its inputs any values owned at the
    instances of the declared types. -/
theorem entry_wp_gen [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (ts : TypeSound D) (ms : MoveSound D) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {τs : List Ty} (hτl : τs.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes (f_d.topCtx (hD.funDecl hf).validLftCtx) τs[j])
    (hwfτ : ∀ j (hj : j < τs.length), Ty.WellFormed D .empty τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D .empty)
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D .empty τs[j])
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true →
      Forgettable D .empty (f_d.topCtx (hD.funDecl hf).validLftCtx) ∅ false τs[j])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅)
    {σ : Subst} (hσ : σ.tyVars = (f_d.substParams (f_d.lifetimes.map some) τs).tyVars)
    {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) {S_e : PL.State}
    (hA : PL.AllocFrame ⟨∅, []⟩ (callVars f_d σ vs).reverse S_e) {ι : Interp CAtom} (hk : Iface.top.Keeps ι₀ ι) :
    ContractsI GF D hD ∗ curEnv S_e.env ∗ frameLaid D σ S_e.env f_d.env ∗
      ([∗list] q ∈ callVars f_d σ vs, Mem.pt (GF := GF) (envLoc S_e.env q.1) q.2) ∗
      ClG ι Iface.top (f_d.topCtx (hD.funDecl hf).validLftCtx)
        (RulesI.ownVsI (GF := GF) ((f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs)).map
          (shareIn ι)) vs) ⊢
    wpB D (Block.subst σ f_d.body) (fun res => iprop(⌜res = .return⌝ ∗ ∃ v,
      ⌜OutVal D (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) v⌝ ∗ curEnv S_e.env ∗
        pointsTo (envLoc S_e.env outVar).kind (envLoc S_e.env outVar).path v)) := by
  have hwfd := hD.funDecl hf
  have hc := hwfd.validLftCtx
  have hA0 : AgreeI D TyVarCtx.empty ι ⟨some, Ty.var⟩ Iface.top := (agreeI₀ rfl rfl _ _).keeps hk
  have hmap : τs.map (Ty.subst ⟨some, Ty.var⟩) = τs := by
    rw [show Ty.subst ⟨some, Ty.var⟩ = id from funext Ty.subst_id, List.map_id]
  have hground : ∀ a ∈ f_d.tyVarCtx.names,
      ((f_d.substParams (f_d.lifetimes.map some) τs).tyVars a).WellFormed D .empty := fun a ha => by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (callSubst_tyVars_mem (αs := f_d.lifetimes.map some) hτl ha)
    rw [← e]
    exact hwfτ j hj
  have hAf : ∀ F' (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι Iface.top (f_d.topCtx hc)),
      ReturnsAt (interp := interpI) ι (f_d.topCtx hc) Iface.top (f_d.lftCtx hc)
        (ι.subst (f_d.substParams (f_d.lifetimes.map some) τs)) F' bd →
      AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams (f_d.lifetimes.map some) τs))
        σ F' := fun F' bd hr => by
    have h := AgreeI.callAt_of_returnsAt (Γf := f_d.lftCtx hc) (αc := f_d.lifetimes.map some)
      (αp := f_d.lifetimes.map some) ts ms hA0 hwfd.2.1 hτl hlive hwfτ hmove hforget hcopy hsy hr
    rw [hmap] at h
    exact RulesI.AgreeI.subst_congr h (fun a _ => by rw [hσ]) (fun a ha => by rw [hσ]; exact hground a ha)
  have hαl : ∀ i (hi : i < f_d.lifetimes.length), LftLive (f_d.topCtx hc) f_d.lifetimes[i] := fun i hi =>
    List.mem_toFinset.2 (List.getElem_mem hi)
  have hcons : ∀ c ∈ f_d.lifetimeConstraints, LftLe (f_d.topCtx hc)
      ((f_d.substParams (f_d.lifetimes.map some) τs).lftVars c.shorter)
      ((f_d.substParams (f_d.lifetimes.map some) τs).lftVars c.longer) := fun c hm => by
    rw [substParams_self_lftVars (hc c hm).1, substParams_self_lftVars (hc c hm).2]
    exact .assum (List.mem_toFinset.2 hm)
  have hsub : ∀ k (h₁ : k < (f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs)).length)
      (h₂ : k < f_d.inputs.length), Subtype D .empty (f_d.topCtx hc) ∅
        (f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs))[k]
        (Ty.subst (f_d.substParams (f_d.lifetimes.map some) τs) f_d.inputs[k].2) := fun k _ _ => by
    simp only [List.getElem_map]; exact .refl
  have hwυ : ∀ k (h : k < (f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs)).length),
      Ty.WellFormed D .empty (f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs))[k] :=
    fun k hk => by
      simp only [List.getElem_map]
      refine (hwfd.typesWf _ (List.mem_append_left _ (List.mem_map.2 ⟨f_d.inputs[k]'(by simpa using hk),
        List.mem_append_left _ (List.getElem_mem _), rfl⟩))).subst_ground PLDecls.wf hground
  have hsh : ι.layoutOf (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) =
      layoutOf (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) := by
    have hwo := (hwfd.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _))).subst_ground
      PLDecls.wf hground
    simp only [Interp.layoutOf, layoutOf, shapeOf_agree hA0 hwo, Ty.subst_id]
  obtain ⟨bs, hbl, hSe⟩ := allocFrame_env hA
  have hfr : FrameOn [] ((callVars f_d σ vs).map Prod.fst) S_e.env :=
    ⟨bs, by simpa using hbl, by rw [hSe, List.map_reverse]⟩
  have hP : RulesI.ownVsI (GF := GF) ((f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs)).map
      (shareIn ι)) vs ⊢@{T} iprop(RulesI.ownVsI (GF := GF) ((f_d.inputs.map fun q => q.2.subst
        (f_d.substParams (f_d.lifetimes.map some) τs)).map (shareIn ι)) vs ∗
        envOwnI GF D (envLoc []) ι ⟨[]⟩ ∗ emp) :=
    sep_emp.2.trans (sep_mono_right (emp_sep.2.trans (sep_mono_left .rfl)))
  iintro ⟨HC, Hcur, #HFL, Hcells, Hcl⟩
  ihave Hcl := clG_mono hP $$ Hcl
  iapply PL.Logic.wpB_post_state (top_exit (Γ := f_d.topCtx hc) hD ts ms hf hsh)
  iapply (call_body_viaAt (Δ := TyVarCtx.empty) (Ωm := ⟨[]⟩) (E := []) (σ := ⟨some, Ty.var⟩) (J := emp)
    hD ts hf (αs := f_d.lifetimes) rfl hαl hcons (by simp) hsub hwυ hA0 adm_emp hAf hvl hfr)
  iframe HC Hcur HFL Hcells Hcl

/-- What the closed theorem says at the exit of the top: it has returned, with an output value of the output type. -/
abbrev entryTPost (D : DeclCtx) (f : String) (τs : List Ty) (E : PL.Env) (res : Result) : IProp GF :=
  iprop(⌜res = .return⌝ ∗ ∃ (f_d : FunDecl) (v : PL.Value), ⌜D.HasFunDecl f f_d ∧
    OutVal D (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) v⌝ ∗ curEnv E ∗
      pointsTo (envLoc E outVar).kind (envLoc E outVar).path v)

end Entry

section Start

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

theorem DataVal.subst_congr {σ σ' : Subst} (he : σ.tyVars = σ'.tyVars) :
    ∀ (τ : Ty) {v : PL.Value}, DataVal D v (τ.subst σ) → DataVal D v (τ.subst σ') := by
  apply Ty.induct
  case lit => intro l v h; simpa [Ty.subst] using h
  case var => intro a v h; simpa [Ty.subst, he] using h
  case tuple =>
    intro τs ih v h
    simp only [Ty.subst] at h ⊢
    cases h with
    | tuple hl hi =>
      refine .tuple (by simpa using hl) fun i h₁ h₂ => ?_
      have := hi i h₁ (by simpa using h₂)
      simp only [List.getElem_map] at this ⊢
      exact ih _ (List.getElem_mem _) this
  all_goals intros; simp only [Ty.subst] at *; cases ‹DataVal _ _ _›

theorem callVars_cases {f_d : FunDecl} {σ : Subst} {vs : List PL.Value} (hin : vs.length = f_d.inputs.length) :
    ∀ q ∈ callVars f_d σ vs, q = (outVar, .bot (f_d.output.subst σ)) ∨
      (∃ k, ∃ hk : k < vs.length, q = ((f_d.inputs[k]'(by omega)).1, vs[k])) ∨
      (∃ r ∈ f_d.locals, q = (r.1, .bot (r.2.subst σ))) := by
  intro q hq
  simp only [callVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hq
  rcases hq with h | ⟨⟨a, b⟩, hab, rfl⟩ | ⟨r, hr, rfl⟩
  · exact .inl h
  · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hab
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inr (.inl ⟨k, by simp at hk; omega, rfl⟩)
  · exact .inr (.inr ⟨r, hr, rfl⟩)

theorem ProgramInitT.out_lookup {f : String} {τs : List Ty} {vs : List PL.Value} {S_e : PL.State} {b : Block}
    (hD : D.WellFormed) (h : ProgramInitT D f τs vs S_e b) : ∃ bo, S_e.env.lookup outVar = some bo := by
  cases h with
  | @init f_d σ hwf hf _ _ _ _ _ _ _ _ hvl _ hA _ =>
  obtain ⟨bs, hbl, hSe⟩ := allocFrame_env hA
  have hnd : ((callVars f_d σ vs).map Prod.fst).Nodup := (callVars_names' hvl) ▸ names_nodup (hD.funDecl hf)
  have hfr : FrameOn [] ((callVars f_d σ vs).map Prod.fst) S_e.env :=
    ⟨bs, by simpa using hbl, by rw [hSe, List.map_reverse]⟩
  exact Option.isSome_iff_exists.1 (frameOn_lookup hfr hnd (by rw [callVars_names' hvl]; exact List.mem_cons_self))

/-- The start of the top from the model: the registry, the first frame, the clock of the top with the inputs
    owned, and the contracts applied through the top caller. -/
theorem entryT_start [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap] (hD : D.WellFormed)
    (ts : TypeSound D) (ms : MoveSound D) {f : String} {τs : List Ty} {vs : List PL.Value} {S_e : PL.State}
    {b : Block} (hinit : ProgramInitT D f τs vs S_e b) :
    stateInterp D ⟨∅, []⟩ ∗ curEnv [] ⊢
      |==> ∃ R : Registry GF D, stateInterp D S_e ∗ (ContractsR R hD -∗ wpB D b (entryTPost (GF := GF) D f τs S_e.env)) := by
  cases hinit with
  | @init f_d σ hwf hf hτl hlive hwfτ hmove hcopy hforget hsy hσ hvl hdv hA hb =>
  subst hb
  set vars := callVars f_d σ vs with hvars
  have hwfd := hD.funDecl hf
  have hnd0 : (vars.map Prod.fst).Nodup := (callVars_names' hvl) ▸ names_nodup hwfd
  have hnd : (vars.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.2 hnd0
  have hgr : ∀ a ∈ f_d.tyVarCtx.names, (σ.tyVars a).WellFormed D .empty := fun a ha => by
    rw [hσ]
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (callSubst_tyVars_mem (αs := f_d.lifetimes.map some) hτl ha)
    rw [← e]
    exact hwfτ j hj
  have hwfo : (f_d.output.subst σ).WellFormed D .empty :=
    (hwfd.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _))).subst_ground PLDecls.wf hgr
  have hwfl : ∀ r ∈ f_d.locals, (r.2.subst σ).WellFormed D .empty := fun r hr =>
    (hwfd.typesWf _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hr)))).subst_ground
      PLDecls.wf hgr
  have hfit : ∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length),
      Fits D vs[k] (layoutOf (f_d.inputs[k].2.subst σ)) := fun k h₁ h₂ => (hdv k h₁ h₂).fits
  have hlay : ∀ q ∈ vars.reverse, ∃ τ, q.2.HasLayout D τ ∧ τ.WellFormed D .empty := by
    intro q hq
    rcases callVars_cases hvl q (List.mem_reverse.1 hq) with rfl | ⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfo⟩
    · exact Fits.hasLayout (hfit k hk (by omega))
    · exact ⟨_, by simp [PL.Value.HasLayout, PL.Value.layout], hwfl r hr⟩
  have hlaid : ∀ q ∈ vars.reverse, q.2.Laid D := by
    intro q hq
    rcases callVars_cases hvl q (List.mem_reverse.1 hq) with rfl | ⟨k, hk, rfl⟩ | ⟨r, hr, rfl⟩
    · exact .bot _
    · exact (hdv k hk (by omega)).laid
    · exact .bot _
  have hdv' : ∀ k (h₁ : k < vs.length) (h₂ : k < (f_d.inputs.map fun q => q.2.subst
      (f_d.substParams (f_d.lifetimes.map some) τs)).length),
      DataVal D vs[k] (f_d.inputs.map fun q => q.2.subst (f_d.substParams (f_d.lifetimes.map some) τs))[k] :=
    fun k h₁ h₂ => by
      simp only [List.getElem_map]
      exact DataVal.subst_congr hσ _ (hdv k h₁ (by simpa using h₂))
  have hfc : PL.Logic.frameCells (GF := GF) S_e.env vars.reverse ⊢
      [∗list] q ∈ vars.reverse, pointsTo (envLoc S_e.env q.1).kind (envLoc S_e.env q.1).path q.2 := by
    unfold PL.Logic.frameCells
    refine BigSepL.bigSepL_mono fun _ => ?_
    iintro ⟨%b, %hb, Hp⟩
    rw [envLoc_eq hb]
    iexact Hp
  have key : ∀ [RegG GF World CI] [Islands2.Lodger.RegLG GF CI] [RegExG GF CI], stateInterp D S_e ∗ curEnv S_e.env ∗ PL.Logic.frameCells S_e.env vars.reverse ∗
      ClStart (GF := GF) (D := D) ⊢
      |==> ∃ R : Registry GF D, stateInterp D S_e ∗
        (ContractsR R hD -∗ wpB D (Block.subst σ f_d.body) (entryTPost (GF := GF) D f τs S_e.env)) := by
    intro rg rl rex
    let _ : Islands2.RegXExtra GF World CI := Islands2.regXExtraEx
    let _ : IslandsExTok GF := Islands2.instIslandsExTokEx (C := CI)
    let _ : IslandsTokBind GF CI := instIslandsTokBindEx
    let _ : IslandsIdxTok0 GF CI := islandsIdxTok0LR
    let _ : Islands2.StoreBindReq GF World CI (ii (interpM (GF := GF) (D := D))) :=
      Islands2.storeBindReq_of_exBindInterp RawI.exBindInterpI
    let _ : IslandsG GF CI interpI := islandsModelLR (ireqI (GF := GF)) RawI.headReqI
    let _ : IslandsIdxTok GF CI interpI := islandsIdxTokLR (ireqI (GF := GF)) RawI.headReqI
    let _ : IslandsO GF CI interpI := islandsOModelLR (ireqI (GF := GF)) RawI.headReqI
    let _ : IslandsEx GF CI interpI := islandsExModelLR (ireqI (GF := GF)) RawI.headReqI RawI.exInterpI RawI.exBindInterpI
    let _ : IslandsOpenTriv GF CI interpI := RawI.islandsOpenTriv_of_ex
    let _ : IslandsFin GF CI interpI := islandsFinModelLR (ireqI (GF := GF)) RawI.headReqI
    iintro ⟨HS, Hcur, Hcells, Hst⟩
    imod bigSepL_spt (ℓ := fun q : String × PL.Value => envLoc S_e.env q.1) (g := Prod.snd) vars.reverse
      $$ [HS Hcells] with ⟨HS, Hcells⟩
    · iframe HS
      iapply hfc $$ Hcells
    icases (BigSepL.bigSepL_perm (List.reverse_perm vars)).1 $$ Hcells with Hcells
    ihave ⟨HS, Hcells, #HLc⟩ := bigSepL_laid_all (D := D) (S := S_e) (E_f := S_e.env) vars $$ [HS Hcells]
    · iframe
    ihave #HFL := frameLaid_of_cells (D := D) (σ := σ) (E_f := S_e.env) (Ω := f_d.env)
      (callVars_fits hvl hwfo hwfl hfit) $$ HLc
    ihave Hst := (show ClStart (GF := GF) (D := D) ⊢
      IslandsG.Cl (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) startW iprop(
        liftI (IslandsEx.StackTop (GF := GF) (C := CI)
          (interp := interpI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) 0 ∅ ∅ ∅ startW) ∗
        liftI (HiddenHalf (GF := GF) ∅) ∗ liftI (IslandsExTok.DeadEx 0) ∗ RdI)
        from .rfl) $$ Hst
    imod clG_top (GF := GF) hwfd.validLftCtx hwfd.1 $$ Hst with ⟨%ι, %hk, Hcl⟩
    ihave Hcl := clG_mono (dataVals_ownVsI (ι := ι) (by simpa using hvl) hdv') $$ Hcl
    imodintro
    iexists registryM (D := D)
    iframe HS
    iintro HC
    ihave HC := (show ContractsR (registryM (D := D)) hD ⊢ ContractsI GF D hD from .rfl) $$ HC
    iapply PL.Logic.wpB_wand $$ [HC Hcur Hcells Hcl]
    · iapply (entry_wp_gen hD ts ms hf hτl hlive hwfτ hmove hcopy hforget hsy hσ hvl hA hk)
      iframe HC Hcur HFL Hcells Hcl
    iintro %res ⟨%hres, %v, %hov, Hcur, Hpt⟩
    isplitr
    · ipureintro; exact hres
    iexists f_d, v
    iframe
    ipureintro
    exact ⟨hf, hov⟩
  iintro ⟨HS, Hcur⟩
  imod regLR_alloc (GF := GF) (C := CI) with ⟨%rg, %rl, Hauth⟩
  imod regEx_alloc_start (GF := GF) with ⟨%rex, Hex, HH, Htop, Hd0⟩
  imod (@clM_start _ GF _ D _ _ rg rl rex) $$ [Hauth Hex HH Htop Hd0] with Hauth
  · isplitl [Hauth]; · iexact Hauth
    isplitl [Hex]; · iexact Hex
    isplitl [HH]; · iexact HH
    isplitl [Htop]; · iexact Htop
    iexact Hd0
  imod (PL.Logic.allocFrame_law (GF := GF) (D := D) hA hnd hlay hlaid) $$ HS Hcur with ⟨HS, Hcur, Hcells⟩
  iapply (@key rg rl rex)
  iframe

end Start

/-- BC is sound from the general entry of the top. -/
theorem bc_sound_entryT_at {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D] [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (ExEntry CI) NMap]
    (hB : D.BorrowChecks) {f : String} {τs : List Ty} {vs : List PL.Value} {S_e : PL.State} {b : Block}
    (hinit : ProgramInitT D f τs vs S_e b) :
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ f_d v, D.HasFunDecl f f_d ∧ PL.EvalOp D S' (.move outPlace) v ∧
          OutVal D (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) v := by
  obtain ⟨hD, hB'⟩ := hB.named
  have T := sideT_closed hD
  have _ : PLDecls D := ⟨hD⟩
  obtain ⟨bo, hbo⟩ := hinit.out_lookup hD
  refine PL.Logic.wpB_safe (GF := GF) 0 ?_
  intro _ _
  iintro
  imod PL.Logic.heap_init_empty (GF := GF) (D := D) with ⟨%inst, HS, Hcur⟩
  imod (entryT_start hD T.typeSound T.moveSound hinit) $$ [HS Hcur] with ⟨%Rg, HS, Hwp⟩
  · iframe
  ihave HC := contractsR_closed Rg hD T hB'
  ispecialize Hwp $$ HC
  imodintro
  iexists inferInstance, _
  iframe HS Hwp
  iintro %res %S' HS ⟨%hres, %f_d, %v, %⟨hf, hov⟩, Hcur, Hpt⟩
  icases +keep PL.Logic.curEnv_agree $$ HS Hcur with %hE
  icases PL.Logic.pointsTo_readC $$ HS Hpt with %hrc
  ipureintro
  rw [envLoc_eq hbo] at hrc
  exact ⟨hres, f_d, v, hf, .move rfl (.base rfl (hE ▸ hbo) hrc.read (.base rfl rfl rfl)), hov⟩

omit [Adts] in
/-- THE GENERAL ENTRY: BC is sound, at `bcGF`, started at any function with closed BC type
    arguments, literal or tuple inputs, any output type. -/
theorem bc_sound_entryT_closed (D : DeclCtx) :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    D.BorrowChecks →
    ∀ {f : String} {τs : List Ty} {vs : List PL.Value} {S_e : PL.State} {b : Block}, ProgramInitT D f τs vs S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ f_d v, D.HasFunDecl f f_d ∧ PL.EvalOp D S' (.move outPlace) v ∧
          OutVal D (f_d.output.subst (f_d.substParams (f_d.lifetimes.map some) τs)) v :=
  fun hB _ _ _ _ _ hinit =>
    @bc_sound_entryT_at (Adts.ofDeclsNom D) bcGF D (AdtsDecls.ofDeclsNom D) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB _ _ _ _ _ hinit

theorem substParams_tyVars_nil {f_d : FunDecl} (h : f_d.typeVars = []) (αs : List (Option Lifetime)) :
    (f_d.substParams αs []).tyVars = Ty.var := by
  funext a
  simp [FunDecl.substParams, Subst.ofParams, h]

omit [Adts] in
/-- THE CONTRACT for every signature: every function of a program that borrow-checks meets `fnSpecI` (any
    substitution, interpretation and frame; inputs owned at the declared types; output `retOutB`). -/
theorem bc_contracts (D : DeclCtx) :
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    D.BorrowChecks →
    ∀ [PLHeapGS bcGF] [WpGS bcGF] [PLDecls D] (Rg : Registry bcGF D) (hD : D.WellFormed), ⊢ ContractsR Rg hD :=
  fun hB₀ _ _ _ Rg hD =>
    letI : Adts := Adts.ofDeclsNom D
    haveI : AdtsDecls D := AdtsDecls.ofDeclsNom D
    let ⟨_, hB⟩ := hB₀.named
    contractsR_closed Rg hD (sideT_closed hD) hB

end BorrowCheck.BL.AdequacyI

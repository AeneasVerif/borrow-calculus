module

public import BorrowCheck.BL.Typing.RuleRefWalkI
public import BorrowCheck.BL.Sem.LdFreshEnvLoc
public import BorrowCheck.BL.Typing.ClockPtrI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: `Rv-SharedBorrow-Fresh` at BC's place (`ld5d`): the address of the walk's base — the machine's place
    evaluation read off the cells the resource walk crossed (`MLeads`) is PL's (`Leads`, `AddrAt`). -/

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

/-- The root of a bound variable reads at its location. -/
theorem readsAt_root {S : PL.State} {E : PL.Env} {x : String} {b : PL.BlockId} (hb : E.lookup x = some b) :
    ReadsAt D S E ⟨x, []⟩ (envLoc E x) := fun v hr hE => by
  obtain ⟨v₀, hr₀, hpe⟩ := leads_nil (D := D) (S := S) (ℓ := envLoc E x) v hr
  have hp0 : (envLoc E x).path = ⟨b, []⟩ := by rw [envLoc_eq hb]
  rw [hp0] at hr₀ hpe ⊢
  exact .base rfl (hE ▸ hb) hr₀.read hpe

theorem envOwnI_eq {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} :
    envOwnI GF D η ι Ω = envOwnL (Val := PL.Value) η ι Ω := rfl

/-- The walk's evaluation along BC's projections: the constructors read are the place's. -/
inductive MLeadsP (S : PL.State) : PLoc → List Proj → PLoc → Prop
  | nil {ℓ : PLoc} : MLeadsP S ℓ [] ℓ
  | fld {ℓ ℓb : PLoc} {vs : List PL.Value} {i : Nat} {P : List Proj} :
      Mem.reads (GF := GF) (S : Mem.St GF) ℓ (Mem.tup (GF := GF) vs) → i < vs.length →
      MLeadsP S (LocGeom.field ℓ i) P ℓb → MLeadsP S ℓ (.tupleField i :: P) ℓb
  | cfld {ℓ ℓb : PLoc} {T : String} {n : Nat} {τs : List Ty} {bt : BC.Shape} {vs : List PL.Value} {i : Nat}
      {P : List Proj} : Mem.reads (GF := GF) (S : Mem.St GF) ℓ (.adt T n τs vs) →
      Mem.IsCon (GF := GF) (Loc := PLoc) (PL.Value.adt T n τs vs) bt n vs → i < vs.length →
      MLeadsP S (LocGeom.cfield ℓ n i) P ℓb → MLeadsP S ℓ (.consField T n i :: P) ℓb
  | deref {ℓ ℓ' ℓb : PLoc} {v : PL.Value} {bt : BC.Shape} {L : Layout BC.Shape} {P : List Proj} :
      Mem.reads (GF := GF) (S : Mem.St GF) ℓ v → Mem.IsPtr (GF := GF) v bt ℓ' L →
      (∀ v', Mem.reads (GF := GF) (S : Mem.St GF) ℓ' v' → Mem.Fits (GF := GF) (Loc := PLoc) v' L) →
      MLeadsP S ℓ' P ℓb → MLeadsP S ℓ (.deref :: P) ℓb

theorem MLeadsP.leads {S : PL.State} {ℓ ℓb : PLoc} {P : List Proj} (h : MLeadsP (GF := GF) S ℓ P ℓb) :
    Leads D S ℓ P ℓb := by
  induction h with
  | nil => exact leads_nil
  | fld h1 hi _ ih => exact leads_tuple (GF := GF) ⟨_, h1, rfl⟩ hi ih
  | @cfld _ _ T n τs _ vs _ _ h1 _ hi _ ih => exact leads_cons (GF := GF) ⟨_, τs, h1, rfl⟩ hi ih
  | deref h1 h2 h3 _ ih =>
    obtain ⟨τ, τ', hv, -, hp, hw, hL', -⟩ := h2
    subst hv
    exact leads_deref ⟨τ, τ', h1, hp, fun v_b hb => (h3 v_b hb).compatible hw hL'⟩ ih

theorem MLeadsP.read {S : PL.State} {ℓ ℓb : PLoc} {P : List Proj} (h : MLeadsP (GF := GF) S ℓ P ℓb)
    (hb : ∃ v, PL.Logic.StateReadC S ℓb.path ℓb.kind.tags v) : ∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v := by
  cases h with
  | nil => exact hb
  | fld h1 => exact ⟨_, h1⟩
  | cfld h1 => exact ⟨_, h1⟩
  | deref h1 => exact ⟨_, h1⟩

/-- The layout of BC's place at the end of the walk's evaluation, from the root's. -/
theorem laid_of_mleadsP {Γ : LftCtx} {ι : Interp CAtom} {S : PL.State} :
    ∀ {τ₀ : Ty} {P : List Proj} {k : Capa} {τ : Ty} {Pi : PathElems} {ℓ ℓb : PLoc},
      Ty.PlaceProj Γ τ₀ P k τ Pi → k = .noDerefShr → ShapeAgree D ι τ₀ → MLeadsP (GF := GF) S ℓ P ℓb →
      (∃ v, PL.Logic.StateReadC S ℓb.path ℓb.kind.tags v) →
      stateInterp D S ∗ Mem.laid (GF := GF) ℓ (ι.layoutOf τ₀) ⊢ stateInterp D S ∗ Mem.laid ℓb (ι.layoutOf τ) := by
  intro τ₀ P k τ Pi ℓ ℓb hp
  induction hp using Ty.PlaceProj.rec generalizing ℓ with
  | base h₁ _ =>
    subst h₁
    intro _ _ hm _
    cases hm
    iintro H; iexact H
  | derefBox h₁ h₂ _ _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | deref h1 h2 h3 hm =>
      have hsa' := hsa.mono D fun _ h => Ty.WellFormed.box_iff.mp h
      iintro ⟨HS, #HL⟩
      icases +keep laid_fits (D := D) (GF := GF) $$ HS HL with %hf
      obtain ⟨τq, τq', rfl, hF, -⟩ := h2
      have e := Fits.unique (hf _ h1) hF
      rw [← layout_shareIn] at e
      simp only [shareIn_box, Share.layout, layout_shareIn, Layout.ptr.injEq] at e
      obtain ⟨vb, hvb⟩ := hm.read hb
      icases laid_of_readC (D := D) (GF := GF) hvb (h3 vb hvb) $$ HS with ⟨HS, #HL'⟩
      iapply (ih hk hsa' hm hb)
      iframe HS
      rw [e.2]; iexact HL'
  | derefMutBorrow h₁ h₂ _ _ _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | deref h1 h2 h3 hm =>
      have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.mutBorrow_iff.mp h).2.2.1
      iintro ⟨HS, #HL⟩
      icases +keep laid_fits (D := D) (GF := GF) $$ HS HL with %hf
      obtain ⟨τq, τq', rfl, hF, -⟩ := h2
      have e := Fits.unique (hf _ h1) hF
      rw [← layout_shareIn] at e
      simp only [shareIn_mutBorrow, Share.layout, Layout.ptr.injEq] at e
      obtain ⟨vb, hvb⟩ := hm.read hb
      icases laid_of_readC (D := D) (GF := GF) hvb (h3 vb hvb) $$ HS with ⟨HS, #HL'⟩
      iapply (ih hk hsa' hm hb)
      iframe HS
      rw [e.2]; iexact HL'
  | derefShrBorrow _ _ _ _ hk => intro hk'; subst hk'; simp at hk
  | enterMutLoan h₁ _ _ _ ih =>
    subst h₁
    intro hk hsa hm hb
    have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.mutLoan_iff.mp h).1
    rw [layout_mutLoan_eq]
    exact ih hk hsa' hm hb
  | enterShrLoan h₁ _ _ _ ih =>
    subst h₁
    intro hk hsa hm hb
    have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.shrLoan_iff.mp h).1
    have e : ∀ {α : Option LftVar} {τ : Ty}, ι.layoutOf (.shrLoan α τ) = ι.layoutOf τ := by
      intros; simp [Interp.layoutOf, Interp.shapeOf, Ty.shape]
    rw [e]
    exact ih hk hsa' hm hb
  | enterResLoan h₁ _ _ _ _ ih =>
    subst h₁
    intro hk hsa hm hb
    have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.resLoan_iff.mp h).2.2.2.1
    have e : ∀ {α β : Option LftVar} {τp τc τf : Ty}, ι.layoutOf (.resLoan α τp τc β τf) = ι.layoutOf τc := by
      intros; simp [Interp.layoutOf, Interp.shapeOf, Ty.shape]
    rw [e]
    exact ih hk hsa' hm hb
  | @fieldTuple _ _ τs i _ _ _ _ _ h₁ h₂ _ hi _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | fld h1 hi' hm =>
      have hsa' := hsa.mono D fun _ h => Ty.WellFormed.tuple_iff.mp h _ (List.getElem_mem hi)
      have hL : ι.layoutOf (.tuple τs) = .tuple (τs.map (shareIn ι) |>.map Share.layout) := by
        rw [← layout_shareIn, shareIn_tuple, Share.layout_tuple]
      have hLi : (τs.map (shareIn ι) |>.map Share.layout)[i]'(by simpa using hi) = ι.layoutOf τs[i] := by
        simp [layout_shareIn]
      rw [hL]
      iintro ⟨HS, #HL⟩
      iapply (ih hk hsa' hm hb)
      iframe HS
      ihave HL := (Mem.laid_field (GF := GF) (Loc := PLoc) (ℓ := ℓ) (by simpa using hi)) $$ HL
      rw [hLi]
      iexact HL
  | @fieldCons _ _ T n τs υs f _ _ _ _ _ h₁ h₂ _ hf _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | cfld h1 hc hi' hm =>
      have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.cons_iff.mp h).2.2 _ (List.getElem_mem hf)
      obtain ⟨Δ, σ, hw, hsh⟩ := hsa
      have hL : ι.layoutOf (.cons T n τs υs) = .base (BC.Shape.adt T (τs.map ι.shapeOf)) := by
        rw [← layout_shareIn, shareIn_cons]; rfl
      rw [hL]
      iintro ⟨HS, #HL⟩
      iapply (ih hk hsa' hm hb)
      iframe HS
      ihave HL2 := (Mem.laid_cfield (GF := GF) (Loc := PLoc) (ℓ := ℓ) (conLay_cons (GF := GF) (D := D) hw hsh hf)) $$ HL
      iexact HL2

theorem mleads_read {S : PL.State} {ℓ ℓb : PLoc} {p : List ResCore.WStep}
    (h : MLeads (GF := GF) (Loc := PLoc) (S : Mem.St GF) ℓ p ℓb)
    (hb : ∃ v, PL.Logic.StateReadC S ℓb.path ℓb.kind.tags v) : ∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v := by
  cases h with
  | nil => exact hb
  | fld h1 => exact ⟨_, h1⟩
  | cfld h1 => exact ⟨_, h1⟩
  | deref h1 => exact ⟨_, h1⟩

/-- The constructors the walk reads are the place's: the read variant is the step's, the layout of the cell names
    the declared type. -/
theorem mleadsP_of_laid {Γ : LftCtx} {ι : Interp CAtom} {S : PL.State} :
    ∀ {τ₀ : Ty} {P : List Proj} {k : Capa} {τ : Ty} {Pi : PathElems} {ℓ ℓb : PLoc},
      Ty.PlaceProj Γ τ₀ P k τ Pi → k = .noDerefShr → ShapeAgree D ι τ₀ →
      MLeads (GF := GF) (Loc := PLoc) (S : Mem.St GF) ℓ (wpath P) ℓb →
      (∃ v, PL.Logic.StateReadC S ℓb.path ℓb.kind.tags v) →
      stateInterp D S ∗ Mem.laid (GF := GF) ℓ (ι.layoutOf τ₀) ⊢
        stateInterp D S ∗ ⌜MLeadsP (GF := GF) S ℓ P ℓb⌝ := by
  intro τ₀ P k τ Pi ℓ ℓb hp
  induction hp using Ty.PlaceProj.rec generalizing ℓ with
  | base h₁ _ =>
    subst h₁
    intro _ _ hm _
    cases hm
    iintro ⟨HS, -⟩; iframe HS; ipureintro; exact .nil
  | derefBox h₁ h₂ _ _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | deref h1 h2 h3 hm =>
      have hsa' := hsa.mono D fun _ h => Ty.WellFormed.box_iff.mp h
      iintro ⟨HS, #HL⟩
      icases +keep laid_fits (D := D) (GF := GF) $$ HS HL with %hf
      obtain ⟨τq, τq', hv, hF, -⟩ := id h2
      subst hv
      have e := Fits.unique (hf _ h1) hF
      rw [← layout_shareIn] at e
      simp only [shareIn_box, Share.layout, layout_shareIn, Layout.ptr.injEq] at e
      obtain ⟨vb, hvb⟩ := mleads_read hm hb
      icases laid_of_readC (D := D) (GF := GF) hvb (h3 vb hvb) $$ HS with ⟨HS, #HL'⟩
      icases (ih hk hsa' hm hb) $$ [HS] with ⟨HS, %hP⟩
      · iframe HS; rw [e.2]; iexact HL'
      iframe HS; ipureintro; exact .deref h1 h2 h3 hP
  | derefMutBorrow h₁ h₂ _ _ _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | deref h1 h2 h3 hm =>
      have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.mutBorrow_iff.mp h).2.2.1
      iintro ⟨HS, #HL⟩
      icases +keep laid_fits (D := D) (GF := GF) $$ HS HL with %hf
      obtain ⟨τq, τq', hv, hF, -⟩ := id h2
      subst hv
      have e := Fits.unique (hf _ h1) hF
      rw [← layout_shareIn] at e
      simp only [shareIn_mutBorrow, Share.layout, Layout.ptr.injEq] at e
      obtain ⟨vb, hvb⟩ := mleads_read hm hb
      icases laid_of_readC (D := D) (GF := GF) hvb (h3 vb hvb) $$ HS with ⟨HS, #HL'⟩
      icases (ih hk hsa' hm hb) $$ [HS] with ⟨HS, %hP⟩
      · iframe HS; rw [e.2]; iexact HL'
      iframe HS; ipureintro; exact .deref h1 h2 h3 hP
  | derefShrBorrow _ _ _ _ hk => intro hk'; subst hk'; simp at hk
  | enterMutLoan h₁ _ _ _ ih =>
    subst h₁
    intro hk hsa hm hb
    have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.mutLoan_iff.mp h).1
    rw [layout_mutLoan_eq]
    exact ih hk hsa' hm hb
  | enterShrLoan h₁ _ _ _ ih =>
    subst h₁
    intro hk hsa hm hb
    have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.shrLoan_iff.mp h).1
    have e : ∀ {α : Option LftVar} {τ : Ty}, ι.layoutOf (.shrLoan α τ) = ι.layoutOf τ := by
      intros; simp [Interp.layoutOf, Interp.shapeOf, Ty.shape]
    rw [e]
    exact ih hk hsa' hm hb
  | enterResLoan h₁ _ _ _ _ ih =>
    subst h₁
    intro hk hsa hm hb
    have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.resLoan_iff.mp h).2.2.2.1
    have e : ∀ {α β : Option LftVar} {τp τc τf : Ty}, ι.layoutOf (.resLoan α τp τc β τf) = ι.layoutOf τc := by
      intros; simp [Interp.layoutOf, Interp.shapeOf, Ty.shape]
    rw [e]
    exact ih hk hsa' hm hb
  | @fieldTuple _ _ τs i _ _ _ _ _ h₁ h₂ _ hi _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | fld h1 hi' hm =>
      have hsa' := hsa.mono D fun _ h => Ty.WellFormed.tuple_iff.mp h _ (List.getElem_mem hi)
      have hL : ι.layoutOf (.tuple τs) = .tuple (τs.map (shareIn ι) |>.map Share.layout) := by
        rw [← layout_shareIn, shareIn_tuple, Share.layout_tuple]
      have hLi : (τs.map (shareIn ι) |>.map Share.layout)[i]'(by simpa using hi) = ι.layoutOf τs[i] := by
        simp [layout_shareIn]
      rw [hL]
      iintro ⟨HS, #HL⟩
      ihave HL := (Mem.laid_field (GF := GF) (Loc := PLoc) (ℓ := ℓ) (by simpa using hi)) $$ HL
      rw [hLi]
      icases (ih hk hsa' hm hb) $$ [HS] with ⟨HS, %hP⟩
      · iframe HS; iexact HL
      iframe HS; ipureintro; exact .fld h1 hi' hP
  | @fieldCons _ _ T n τs υs f _ _ _ _ _ h₁ h₂ _ hf _ ih =>
    subst h₁ h₂
    intro hk hsa hm hb
    cases hm with
    | cfld h1 hc hi' hm =>
      have hsa' := hsa.mono D fun _ h => (Ty.WellFormed.cons_iff.mp h).2.2 _ (List.getElem_mem hf)
      obtain ⟨Δ, σ, hw, hsh⟩ := hsa
      have hL : ι.layoutOf (.cons T n τs υs) = .base (BC.Shape.adt T (τs.map ι.shapeOf)) := by
        rw [← layout_shareIn, shareIn_cons]; rfl
      rw [hL]
      iintro ⟨HS, #HL⟩
      icases +keep laid_fits (D := D) (GF := GF) $$ HS HL with %hfit
      obtain ⟨T', τs', hv, -⟩ := id hc
      subst hv
      obtain ⟨αs, e, -⟩ := (hfit _ h1).adt_inv
      have hT : T' = T := by
        simp [layoutOf, Ty.shape, Layout.ofShape] at e
        exact e.1.symm
      subst hT
      ihave HL2 := (Mem.laid_cfield (GF := GF) (Loc := PLoc) (ℓ := ℓ) (conLay_cons (GF := GF) (D := D) hw hsh hf)) $$ HL
      icases (ih hk hsa' hm hb) $$ [HS] with ⟨HS, %hP⟩
      · iframe HS; iexact HL2
      iframe HS; ipureintro; exact .cfld h1 hc hi' hP

/-- The walk at BC's place through the judgements' clock, at every interpretation agreeing with the frame. -/
def ShrWalk (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) (p : Place) (τ : Ty) (α : Lifetime) : Prop :=
  ∀ (ι : Interp CAtom) (σ : Subst) (F : Iface), AgreeI D Δ ι σ F → Env.Formed D Ω → Env.ValidLifetimes Γ Ω →
    ∀ (η : String → PLoc) (S : PL.State) (J : tProp GF CI),
      stateInterp D S ∗ ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢
        |==> ∃ ℓb : PLoc, ⌜MLeads (GF := GF) (Loc := PLoc) (S : Mem.St GF) (η p.var) (wpath p.projs) ℓb⌝ ∗
          stateInterp D S ∗
          ClG ι F Γ iprop(envOwnI GF D η ι Ω' ∗ shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗ J)

/-- `Rv-SharedBorrow-Fresh` at the level of values at BC's place, from the walk: the read at its base, the base's
    layout and address, the share shortened to `β`. -/
theorem semRvV_shrBorrowFresh_ofWalk
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α β : Lifetime}
    (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π) (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β))
    (hWk : ShrWalk (GF := GF) (D := D) Δ Γ Ω Ω' p τ α) :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some (LftVar.free β)) τ) Ω' := by
  intro E σ ι F J hA hJ hok hn S
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  have eB : shareIn ι (.shrBorrow (some (LftVar.free β)) τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))) := by
    rw [shareIn_shrBorrow]; rfl
  have hsub : (Rvalue.shrBorrow p).subst σ = .shrBorrow p := by simp [Rvalue.subst]
  obtain ⟨hpx, hπ, hpos, hlook, hP⟩ := hp
  rename_i x P i τx Pi
  subst hπ
  have hmem : (x, τx) ∈ Ω.bindings := List.mem_of_getElem? (binding_of_pos hpos hlook)
  obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (hn x τx hmem)
  have hlay₀ : layoutOf (τx.subst σ) = ι.layoutOf τx := by
    rw [Interp.layoutOf, shapeOf_agree hA (hok.wf x τx hmem)]; rfl
  have hF : frameLaid (GF := GF) D σ E Ω ⊢ Mem.laid (GF := GF) (envLoc E x) (ι.layoutOf τx) := by
    unfold frameLaid
    rw [← hlay₀]
    iintro #H
    iapply H; ipureintro; exact hmem
  have hsa : ShapeAgree D ι τx := ⟨Δ, σ, hok.wf x τx hmem, hA.shape⟩
  have hnb : NoBusyT (GF := GF) iprop(envOwnI GF D (envLoc E) ι Ω' ∗ J) := noBusyT_sep envOwnI_noBusy hJ
  rw [hsub]
  iintro ⟨#HF, HS, Hcur, Hcl⟩
  icases +keep (BorrowCheck.PL.Logic.curEnv_agree (D := D)) $$ HS Hcur with %henv
  ihave #HL0 := hF $$ HF
  imod (hWk ι σ F hA hok.2.1 hok.1 (envLoc E) S J)
    $$ [HS Hcl] with ⟨%ℓb, %hm, HS, Hcl⟩
  · iframe
  subst hpx
  ihave Hcl := clG_mono (Q := iprop(shrI (shareIn ι τ) (ι.lft (some α)).atom ℓb ∗
      (envOwnI GF D (envLoc E) ι Ω' ∗ J))) (by iintro ⟨HE, Hs, HJ⟩; iframe) $$ Hcl
  imod (clG_shr_reads hα hnb) $$ [HS Hcl] with ⟨%hr, HS, Hcl⟩
  · iframe HS Hcl
  icases (mleadsP_of_laid (D := D) (Γ := Γ) (ι := ι) (S := S) hP rfl hsa hm hr) $$ [HS] with ⟨HS, %hmP⟩
  · iframe HS; iexact HL0
  have hlaid := laid_of_mleadsP (D := D) (Γ := Γ) (ι := ι) (S := S) hP rfl hsa hmP hr
  icases hlaid $$ [HS] with ⟨HS, #HLd⟩
  · iframe HS; iexact HL0
  obtain ⟨v', hr'⟩ := hr
  icases +keep (laid_fits (D := D) (S := S) (ℓ := ℓb) (L := ι.layoutOf τ)) $$ HS HLd with %hfits
  have haddr : AddrAt D S ⟨x, P⟩ (ι.layoutOf τ) ℓb :=
    addrAt_of_leads (p := ⟨x, []⟩) (readsAt_root hbx) henv hmP.leads hr' (hfits v' hr')
  obtain ⟨⟨v₀, hpl₀⟩, haddr⟩ := haddr
  obtain ⟨-, hfit₀⟩ := haddr v₀ _ hpl₀
  obtain ⟨τ₁, ⟨τ₀, h0, -⟩, -, -⟩ := hfit₀
  ihave Hcl := clG_incl hβ hl $$ Hcl
  ihave Hcl := clG_mono (Q := iprop(shrI (shareIn ι τ) (ι.lft (some β)).atom ℓb ∗
      (envOwnI GF D (envLoc E) ι Ω' ∗ J))) (by
    iintro ⟨#Hi, #Hs, HR⟩
    iframe HR
    iapply (shrI_shorten (GF := GF) (U := shareIn ι τ) (a := ι.lft (some α)) (b' := ι.lft (some β)) (ℓ := ℓb))
    isplitl []; iexact Hi; iexact Hs) $$ Hcl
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
    have hF : Fits D (.ptr ℓb.path (.shrBorrow none τ₃))
        (.ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ)) := by
      have e : layoutOf (.shrBorrow none τ₃) = .ptr (.shrBorrow (ι.shapeOf τ)) (ι.layoutOf τ) := by
        rw [← hlay', ← hsh₃]; simp [layoutOf, Ty.shape, Layout.ofShape]
      exact e ▸ fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) (.shrBorrow (α := none) rfl hwf)
    have hPt : Mem.laid (GF := GF) ℓb (ι.layoutOf τ) ⊢@{IProp GF} iprop(⌜Mem.IsPtr (GF := GF) (Loc := PLoc)
        (PL.Value.ptr ℓb.path (.shrBorrow none τ₃)) (.shrBorrow (ι.shapeOf τ)) ℓb
        (Share.life (.read (shareIn ι τ)) (ι.lft (some β)) (.none (ι.layoutOf τ))).layout⌝ ∗
        Mem.laid (GF := GF) ℓb (Share.life (.read (shareIn ι τ)) (ι.lft (some β))
          (.none (ι.layoutOf τ)) : Share CAtom BCK BC.Shape).layout) := by
      simp only [Share.layout]
      iintro #Hl
      isplitr
      · ipureintro; exact ⟨.shrBorrow none τ₃, τ₃, rfl, hF, .inr (.inl ⟨none, .refl⟩), hwf, hlay', fun _ h => by cases h⟩
      · iexact Hl
    ihave Hcl := (clG_embed (R := Mem.laid (GF := GF) ℓb (ι.layoutOf τ))).mpr $$ [HLd Hcl]
    · isplitl []; iexact HLd; iexact Hcl
    ihave Hcl := clG_mono (Q := iprop(ownVI (GF := GF) (shareIn ι (.shrBorrow (some (LftVar.free β)) τ))
        (.ptr ℓb.path (.shrBorrow none τ₃)) ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J)) (by
      iintro ⟨#HLd, #Hsh, HE, HJ⟩
      ihave HK := ownP_read_intro (GF := GF) (U := shareIn ι τ) (a := ι.lft (some β)) (L := ι.layoutOf τ)
        (ℓ := ℓb) $$ Hsh
      iframe HE HJ
      rw [eB]
      iapply (ptr_val_intro (GF := GF) (τ := .life (.read (shareIn ι τ)) (ι.lft (some β))
        (.none (ι.layoutOf τ))) (b := .shrBorrow (ι.shapeOf τ)) (ℓ' := ℓb) rfl)
      isplitl []
      · iapply (Timed.liftI_mono hPt : Timed.liftI _ ⊢@{tProp GF CI} Timed.liftI _); iexact HLd
      isplitl []
      · iapply (boxTok_ref (GF := GF) (K := BCK) (ℓ' := ℓb) (by simp)); iempintro
      · iapply (ownP_weaken (GF := GF) (Loc := PLoc) (K := BCK) (ℓ := ℓb)); iexact HK) $$ Hcl
    imodintro
    iframe
  | _ => simp_all

end BorrowCheck.BL.RulesI

module

public import BorrowCheck.BL.Typing.InvWf

public import BorrowCheck.BL.Typing.RuleEnvI
public import BorrowCheck.BL.Sem.ValueFitsI
public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.PL.Logic.Free
public import BorrowCheck.BL.Sem.ForgetRLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the assignment. The value-level meaning of an rvalue (`SemRvVI`), and the TAIL shared by every rvalue
    field: a value of the rvalue's type, written at the destination, gives BC's `Eval-Assign`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp stateInterp curEnv pointsTo)
open Iris Iris.BI

section Defs

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- The clock lets an existential out (a corollary of `clG_exists`). -/
def ClGExists : Prop := ∀ (A : Type) (ι : Interp CAtom) (F : Iface) (Γ : LftCtx) (P : A → tProp GF CI),
  ClG ι F Γ iprop(∃ a, P a) ⊢ ∃ a, ClG ι F Γ (P a)

/-- BC's `Forgettable` read on the clock (a corollary of `clG_forget`). -/
def ForgetFact : Prop := ∀ {Δ : TyVarCtx} {Γ : LftCtx} {ι : Interp CAtom} {s : Subst} {F : Iface} {P : tProp GF CI},
  AgreeI D Δ ι s F → ClG ι F Γ P ⊢ ClG ι F Γ iprop(□ (∀ (x : Ty × PLoc), ⌜Forgettable D Δ Γ ∅ false x.1 ∧
    x.1.WellFormed D Δ⌝ →
    leF (shareIn ι x.1, x.2) (.empty (shareIn ι x.1).layout, x.2)) ∗ P)

/-- An rvalue at the level of values: in any PL state it aborts or evaluates; every evaluation gives a value
    owned at the share of its type, the environment becoming `Ω₁`. -/
def SemRvVI (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (rv : Rvalue) (τ : Ty) (Ω₁ : Env) : Prop :=
  ∀ (E : PL.Env) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → EnvInv D Δ Γ Ω → (∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) →
    ∀ S : PL.State, stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> (⌜PL.EvalRvAbort D S (rv.subst σ) ∨ ∃ v S₁, PL.EvalRv D S (rv.subst σ) v S₁⌝ ∗
        ∀ v S₁, ⌜PL.EvalRv D S (rv.subst σ) v S₁⌝ -∗ |==> (stateInterp D S₁ ∗ curEnv E ∗
          ClG ι F Γ iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J)))

/-- `SemRvVI` given the frame's layouts and a frame with no busy end. -/
def SemRvVFI (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (rv : Rvalue) (τ : Ty) (Ω₁ : Env) : Prop :=
  ∀ (E : PL.Env) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → NoBusyT J → EnvInv D Δ Γ Ω → (∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) →
    ∀ S : PL.State, frameLaid D σ E Ω ∗ stateInterp D S ∗ curEnv E ∗
      ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> (⌜PL.EvalRvAbort D S (rv.subst σ) ∨ ∃ v S₁, PL.EvalRv D S (rv.subst σ) v S₁⌝ ∗
        ∀ v S₁, ⌜PL.EvalRv D S (rv.subst σ) v S₁⌝ -∗ |==> (stateInterp D S₁ ∗ curEnv E ∗
          ClG ι F Γ iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J)))

theorem SemRvVI.toF {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₁ : Env}
    (h : SemRvVI GF D Δ Γ Ω rv τ Ω₁) : SemRvVFI GF D Δ Γ Ω rv τ Ω₁ :=
  fun E σ ι F J hA _ hok hn S => sep_elim_right.trans (h E σ ι F J hA hok hn S)

end Defs

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

/-- The meaning of a destination the oracle derives. -/
theorem envFocusAt (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .mut τ π) : EnvFocusAt GF D Γ Ω p τ π := by
  intro hok _ hn _ _ _ hs hsh
  exact env_focusI O hp hok hn hs hsh


theorem clGExists_of (hX : ClExists GF CI interpI) : ClGExists GF D := fun _ _ _ _ _ => clG_exists hX

theorem forgetFact_of (ts : TypeSound D) : ForgetFact GF D := fun hA => clG_forget ts hA

/-- A pure consequence of what the clock holds comes out. -/
theorem clG_pure {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {P : T} {φ : Prop} (h : P ⊢ ⌜φ⌝) :
    ClG ι F Γ P ⊢ ⌜φ⌝ ∗ ClG ι F Γ P := by
  refine (clG_mono (P := P) (Q := iprop(Timed.liftI iprop(⌜φ⌝) ∗ P)) ?_).trans clG_embed.mp
  refine (and_intro h .rfl).trans (pure_elim_left fun hφ => emp_sep.2.trans (sep_mono_left ?_))
  exact (Timed.liftI_mono (pure_intro hφ : (emp : IProp GF) ⊢ ⌜φ⌝) : Timed.liftI (emp : IProp GF) ⊢@{T} _)

/-- What is left in the clock once the destination's cell and what is crossed are out: the way back, the
    value, the frame. -/
def restA (E : PL.Env) (ι : Interp CAtom) (Ω₁ : Env) (π : Path) (τ τv : Ty) (v : PL.Value) (J : T)
    (g : Option ℚ) (a : PLoc × IProp GF) : T :=
  iprop((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω₁ π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧
      τn.shape = τ.shape⌝ → Timed.liftI a.2 -∗ RawI.ownO g (shareIn ι τn) a.1 -∗
        upd (envOwnI GF D (envLoc E) ι Ω')) ∗
    ownVI (GF := GF) (shareIn ι τv) v ∗ J)

/-- PL evaluates the place `p` to the location of `a`, given what is crossed. -/
def PlaceFact (E : PL.Env) (p : Place) (a : PLoc × IProp GF) : Prop :=
  ∀ S v, ⊢ stateInterp D S -∗ curEnv E -∗ a.2 -∗ pointsTo a.1.kind a.1.path v -∗ ⌜PL.Place D S p v a.1.path⌝

/-- THE TAIL: a value-level rvalue gives BC's assignment at every destination. -/
theorem assign_tailF [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (hX₀ : ClExists GF CI interpI) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₁ : Env}
    (hev : EvalRv D Δ Γ Ω rv τ Ω₁) (hrv : SemRvVFI GF D Δ Γ Ω rv τ Ω₁) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₁ := by
  have hX : ClGExists GF D := clGExists_of hX₀
  have hF : ForgetFact GF D := forgetFact_of ts
  intro p τd π Ω₂ hp hfa hfg hc hw E σ ι F J hA hJ hok
  have hw₁ : Env.WellFormed D Δ Ω₁ := Inv.evalRv_wf hD hev hok.wf
  have hwd : τd.WellFormed D Δ := Inv.placeProj_wf hw₁ hp
  have hw₂ : Env.WellFormed D Δ Ω₂ := Inv.write_wf hD hw₁ hp hc hw
  obtain ⟨hv₁, hτv⟩ := Inv.evalRv_valid hD hev hok.1
  have hok₁ : EnvOk D Γ Ω₁ := ⟨hv₁, (Inv.evalRv_formed hD hev hok.2.1).1⟩
  have hok₂ : EnvOk D Γ Ω₂ := ⟨Inv.envAll_write hv₁ hτv hw, Inv.write_formed hD hok₁.2 hp hc hw⟩
  have hsh : τ.shape = τd.shape := hc.toShape
  have hly : ι.layoutOf τ = ι.layoutOf τd := by simp [Interp.layoutOf, Interp.shapeOf, hsh]
  have hnm : ∀ {Ω' : Env}, Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst →
      ∀ x τ', (x, τ') ∈ Ω'.bindings → ∃ τ, (x, τ) ∈ Ω.bindings := fun {Ω'} he x τ' hx => by
    have : x ∈ Ω.bindings.map Prod.fst := he ▸ List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨y, τ⟩, hy, rfl⟩ := List.mem_map.1 this
    exact ⟨τ, hy⟩
  have hn₁e := Inv.evalRv_names hev
  have hn₂e : Ω₂.bindings.map Prod.fst = Ω.bindings.map Prod.fst := (Inv.write_names hw).trans hn₁e
  simp only [Statement.subst]
  unfold plFrame
  iintro ⟨-, ⟨Hcur, %hn, #HL⟩, Hcl⟩
  have hsh₂ : Ω.SameShapes Ω₂ := Inv.sameShapes_trans (Inv.evalRv_shapes hev) (Inv.write_shapes hp hsh hw)
  have hn₁ : ∀ x τ', (x, τ') ∈ Ω₁.bindings → (E.lookup x).isSome := fun x τ' hx =>
    let ⟨τ, h⟩ := hnm hn₁e x τ' hx; hn x τ h
  have hn₂ : ∀ x τ', (x, τ') ∈ Ω₂.bindings → (E.lookup x).isSome := fun x τ' hx =>
    let ⟨τ, h⟩ := hnm hn₂e x τ' hx; hn x τ h
  let Q : IProp GF := iprop(∃ (a : PLoc × IProp GF) (g : Option ℚ) (v : PL.Value), pointsTo a.1.kind a.1.path v ∗
    a.2 ∗ curEnv E ∗ ClG ι F Γ (restA (GF := GF) (D := D) E ι Ω₁ π τd τ v J g a))
  have hacc : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ iprop(frameLaid D σ E Ω ∗ curEnv E ∗
      ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J)) -∗
      (|={⊤}=> ⌜PL.EvalRvAbort D S (rv.subst σ) ∨ ∃ v S₁, PL.EvalRv D S (rv.subst σ) v S₁⌝) ∧
      ∀ v_rv S₁, ⌜PL.EvalRv D S (rv.subst σ) v_rv S₁⌝ ={⊤}=∗ ∃ v_dest k π',
        ⌜PL.Place D S₁ p v_dest π' ∧ PL.ValuesCompatible D v_rv v_dest⌝ ∗
        stateInterp D S₁ ∗ pointsTo k π' v_dest ∗ (pointsTo k π' v_rv -∗ Q) := by
    intro S
    iintro HS ⟨#HF, Hcur, Hcl⟩
    ihave H := hrv E σ ι F J hA (adm_noBusy hJ) hok hn S $$ [HS Hcur Hcl]
    · iframe HS Hcur Hcl; iexact HF
    isplit
    · imod H with ⟨%ha, -⟩
      imodintro; ipureintro; exact ha
    · iintro %v %S₁ %hv
      imod H with ⟨-, W⟩
      imod W $$ %v %S₁ %hv with ⟨HS, Hcur, Hcl⟩
      icases clG_pure (P := iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J))
        ((sep_mono_left (ownVI_fits (GF := GF) (Loc := PLoc))).trans sep_elim_left) $$ Hcl with ⟨%hfv, Hcl⟩
      ihave Hcl := clG_mono (P := iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J))
        (Q := iprop(envOwnI GF D (envLoc E) ι Ω₁ ∗ (ownVI (GF := GF) (shareIn ι τ) v ∗ J))) (by
          iintro ⟨Hv, He, Hj⟩; iframe) $$ Hcl
      imod (hfa hok₁ hn₁ (envSolid_of_agree hA Ω₁) (envShapes_of_agree hA hw₁)) $$ Hcl with Hcl
      ihave Hcl := hF hA $$ Hcl
      ihave Hcl := clG_mono (Q := upd iprop(∃ (a : PLoc × IProp GF) (g : Option ℚ),
          Timed.liftI iprop(⌜PlaceFact (GF := GF) (D := D) E p a⌝) ∗ Timed.liftI a.2 ∗
            Timed.liftI (Mem.cell a.1 (shareIn ι τd).layout) ∗
          restA (GF := GF) (D := D) E ι Ω₁ π τd τ v J g a)) (by
          iintro ⟨#HFg, ⟨%ℓ', %X, %g, %hpl, HX, HO, HB⟩, Hv, Hj⟩
          ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (τ := shareIn ι τd) (ℓ := ℓ') $$ HO
          ihave #Hle := HFg $$ %(τd, ℓ') %(And.intro hfg hwd)
          ihave HC := forget (GF := GF) (τ := shareIn ι τd) (ℓ := ℓ') $$ [HO]
          · isplitl []; iexact Hle; iexact HO
          imod HC
          imodintro
          iexists (ℓ', X), g
          isplitl []
          · iapply (Timed.liftI_mono (pure_intro (φ := PlaceFact (GF := GF) (D := D) E p (ℓ', X)) hpl :
              (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
            iempintro
          isplitl [HX]
          · iexact HX
          isplitl [HC]
          · iexact HC
          · unfold restA; iframe) $$ Hcl
      imod clG_run $$ Hcl with Hcl
      ihave ⟨%a, Hcl⟩ := hX _ ι F Γ _ $$ Hcl
      ihave ⟨%g, Hcl⟩ := hX _ ι F Γ _ $$ Hcl
      icases clG_embed.mp $$ Hcl with ⟨Hpl, Hcl⟩
      icases clG_embed.mp $$ Hcl with ⟨HX, Hcl⟩
      icases clG_embed.mp $$ Hcl with ⟨Hcell, Hcl⟩
      icases Hpl with %hpl
      imod cell_pointsTo (D := D) $$ [HS Hcell] with ⟨HS, %vd, Hpt, %hfd⟩
      · iframe
      icases +keep (hpl S₁ vd) $$ HS Hcur HX Hpt with %hplace
      imodintro
      iexists vd, a.1.kind, a.1.path
      isplitr
      · ipureintro
        refine ⟨hplace, Fits.valuesCompatible ?_ hfd⟩
        have e : (shareIn ι τ).layout = (shareIn ι τd).layout := by rw [layout_shareIn, layout_shareIn, hly]
        exact e ▸ hfv
      iframe HS Hpt
      iintro Hpt
      iexists a, g, v
      iframe
  have hpost : ∀ res S, stateInterp D S ∗ iprop(⌜res = .unit⌝ ∗ frameLaid D σ E Ω₂ ∗ Q) ⊢
      |={⊤}=> (stateInterp D S ∗ postI GF D σ E F ι J {.state .unit Γ Ω₂} res) := by
    intro res S
    iintro ⟨HS, %hr, #HL, %a, %g, %v, Hpt, HX, Hcur, Hcl⟩
    subst hr
    imod pointsTo_spt (D := D) v a.1.path $$ [HS Hpt] with ⟨HS, Hpt⟩
    · iframe
    ihave Hcl := (clG_embed (R := a.2)).mpr $$ [HX Hcl]
    · isplitl [HX]; iexact HX; iexact Hcl
    ihave Hcl := (clG_embed (R := Mem.pt (GF := GF) a.1 v)).mpr $$ [Hpt Hcl]
    · isplitl [Hpt]; iexact Hpt; iexact Hcl
    ihave Hcl := clG_mono (Q := upd iprop(envOwnI GF D (envLoc E) ι Ω₂ ∗ J)) (by
      unfold restA
      iintro ⟨Hp, HX, HB, Hv, Hj⟩
      ihave HO := RawI.ownO_put (GF := GF) (g := g) (τ := shareIn ι τ) (ℓ := a.1) (v := v) $$ [Hp Hv]
      · isplitl [Hp]; iexact Hp; iexact Hv
      ihave HE := HB $$ %τ %Ω₂ %⟨hw, hly, hsh⟩ HX HO
      imod HE
      imodintro
      iframe) $$ Hcl
    imod clG_run $$ Hcl with Hcl
    imodintro
    iframe HS
    iapply (postI_intro (GF := GF) (D := D) (Γ := Γ) (Ω := Ω₂) rfl Iface.Keeps.refl hok₂)
    unfold plFrame
    iframe
    isplitr
    · ipureintro
      exact hn₂
    · iexact HL
  ihave #HL₂ := frameLaid_mono hsh₂ $$ HL
  iapply (BorrowCheck.PL.Logic.wp_post_state (Φ := fun r => iprop(⌜r = .unit⌝ ∗ frameLaid D σ E Ω₂ ∗ Q)) hpost)
  iapply (BorrowCheck.PL.Logic.wp_assign_acc (Q := Q) hacc)
  isplitl [Hcur Hcl]
  · iframe Hcur Hcl; iexact HL
  · iintro HQ; isplitr; ipureintro; rfl; iframe HQ HL₂

theorem assign_tail [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (hX₀ : ClExists GF CI interpI) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₁ : Env}
    (hev : EvalRv D Δ Γ Ω rv τ Ω₁) (hrv : SemRvVI GF D Δ Γ Ω rv τ Ω₁) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₁ :=
  assign_tailF hD hX₀ ts hev hrv.toF

/-- The destination of a write: from a value of `τ`, the cell of the place `p` comes out with PL's place fact,
    and writing the value there gives the environment written by BC back. -/
theorem dest_write [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (O : PlaceOracle GF D) (hX₀ : ClExists GF CI interpI) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω₁ Ω₂ : Env} {p : Place} {τ τd : Ty} {π : Path}
    (hp : O.ok Γ Ω₁ p .mut τd π) (hfg : Forgettable D Δ Γ ∅ false τd) (hc : Compat D τ τd)
    (hw : Env.Write Ω₁ π τ Ω₂) (hwd : τd.WellFormed D Δ)
    {E : PL.Env} {σ : Subst} {ι : Interp CAtom}
    {F : Iface} {J : T}
    (hA : AgreeI D Δ ι σ F) (hok₁ : EnvInv D Δ Γ Ω₁) (hn₁ : ∀ x τ', (x, τ') ∈ Ω₁.bindings → (E.lookup x).isSome)
    {v : PL.Value} :
    ClG ι F Γ iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J) ⊢
      |==> ∃ (ℓp : PLoc) (Lp : Layout BC.Shape) (Rp : IProp GF),
        ⌜Fits D v Lp ∧ ∀ S v', ⊢ stateInterp D S -∗ curEnv E -∗ Rp -∗ pointsTo ℓp.kind ℓp.path v' -∗
          ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗ Rp ∗ Mem.cell (GF := GF) ℓp Lp ∗
        (Rp -∗ Mem.pt (GF := GF) ℓp v -∗ |==> ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω₂ ∗ J)) := by
  have hsh : τ.shape = τd.shape := hc.toShape
  have hly : ι.layoutOf τ = ι.layoutOf τd := by simp [Interp.layoutOf, Interp.shapeOf, hsh]
  iintro Hcl
  icases clG_pure (P := iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J))
    ((sep_mono_left (ownVI_fits (GF := GF) (Loc := PLoc))).trans sep_elim_left) $$ Hcl with ⟨%hfv, Hcl⟩
  ihave Hcl := clG_mono (P := iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω₁ ∗ J))
    (Q := iprop(envOwnI GF D (envLoc E) ι Ω₁ ∗ (ownVI (GF := GF) (shareIn ι τ) v ∗ J))) (by
      iintro ⟨Hv, He, Hj⟩; iframe) $$ Hcl
  imod (env_focusI O hp hok₁.ok hn₁ (envSolid_of_agree hA Ω₁) (envShapes_of_agree hA hok₁.wf)) $$ Hcl with Hcl
  ihave Hcl := clG_forget ts hA $$ Hcl
  ihave Hcl := clG_mono (Q := upd iprop(∃ (a : PLoc × IProp GF) (g : Option ℚ),
      Timed.liftI iprop(⌜PlaceFact (GF := GF) (D := D) E p a⌝) ∗ Timed.liftI a.2 ∗
        Timed.liftI (Mem.cell a.1 (shareIn ι τd).layout) ∗
      restA (GF := GF) (D := D) E ι Ω₁ π τd τ v J g a)) (by
      iintro ⟨#HFg, ⟨%ℓ', %X, %g, %hpl, HX, HO, HB⟩, Hv, Hj⟩
      ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (τ := shareIn ι τd) (ℓ := ℓ') $$ HO
      ihave #Hle := HFg $$ %(τd, ℓ') %(And.intro hfg hwd)
      ihave HC := forget (GF := GF) (τ := shareIn ι τd) (ℓ := ℓ') $$ [HO]
      · isplitl []; iexact Hle; iexact HO
      imod HC
      imodintro
      iexists (ℓ', X), g
      isplitl []
      · iapply (Timed.liftI_mono (pure_intro (φ := PlaceFact (GF := GF) (D := D) E p (ℓ', X)) hpl :
          (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
        iempintro
      isplitl [HX]
      · iexact HX
      isplitl [HC]
      · iexact HC
      · unfold restA; iframe) $$ Hcl
  imod clG_run $$ Hcl with Hcl
  ihave ⟨%a, Hcl⟩ := clG_exists hX₀ $$ Hcl
  ihave ⟨%g, Hcl⟩ := clG_exists hX₀ $$ Hcl
  icases clG_embed.mp $$ Hcl with ⟨Hpl, Hcl⟩
  icases clG_embed.mp $$ Hcl with ⟨HX, Hcl⟩
  icases clG_embed.mp $$ Hcl with ⟨Hcell, Hcl⟩
  icases Hpl with %hpl
  imodintro
  iexists a.1, (shareIn ι τd).layout, a.2
  isplitr [HX Hcell Hcl]
  · ipureintro
    refine ⟨?_, hpl⟩
    have e : (shareIn ι τ).layout = (shareIn ι τd).layout := by rw [layout_shareIn, layout_shareIn, hly]
    exact e ▸ hfv
  iframe HX Hcell
  iintro HX Hp
  ihave Hcl := (clG_embed (R := a.2)).mpr $$ [HX Hcl]
  · isplitl [HX]; iexact HX; iexact Hcl
  ihave Hcl := (clG_embed (R := Mem.pt (GF := GF) a.1 v)).mpr $$ [Hp Hcl]
  · isplitl [Hp]; iexact Hp; iexact Hcl
  ihave Hcl := clG_mono (Q := upd iprop(envOwnI GF D (envLoc E) ι Ω₂ ∗ J)) (by
    unfold restA
    iintro ⟨Hp, HX, HB, Hv, Hj⟩
    ihave HO := RawI.ownO_put (GF := GF) (g := g) (τ := shareIn ι τ) (ℓ := a.1) (v := v) $$ [Hp Hv]
    · isplitl [Hp]; iexact Hp; iexact Hv
    ihave HE := HB $$ %τ %Ω₂ %⟨hw, hly, hsh⟩ HX HO
    imod HE
    imodintro
    iframe) $$ Hcl
  iapply clG_run
  iexact Hcl

/-- `Eval-Assign`: the rvalue's meaning is at the level of the assignment. -/
theorem stmt_assign (hD : D.WellFormed) (O : PlaceOracle GF D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement}
    {Out : Set Outcome} {p : Place} {rv : Rvalue} {τ_rv : Ty} {Ω₁ : Env} {τ_dest : Ty} {π_dest : Path} {Ω₂ : Env}
    (e : s = .assign p rv) (_ : EvalRv D Δ Γ Ω rv τ_rv Ω₁) (hp : O.ok Γ Ω₁ p .mut τ_dest π_dest)
    (hfg : Forgettable D Δ Γ ∅ false τ_dest) (hc : Compat D τ_rv τ_dest) (hw : Env.Write Ω₁ π_dest τ_rv Ω₂)
    (eo : Out = {.state .unit Γ Ω₂}) (hrv : SemRvI GF D hD Δ Γ Ω rv τ_rv Ω₁) : SemSI GF D hD Δ Γ Ω s Out := by
  subst e eo
  exact hrv p τ_dest π_dest Ω₂ (O.toBC hp) (envFocusAt O hp) hfg hc hw

end BorrowCheck.BL.RulesI

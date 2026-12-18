module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleAssignI
public import BorrowCheck.BL.Sem.BoxFreeI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: `free`: the pointee is forgotten by the order, its block freed, the place left as `bot`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp stateInterp curEnv pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

/-- What is left in the clock once the pointer cell, the pointee's cell and what is crossed are out. -/
def restF (E : PL.Env) (ι : Interp CAtom) (Ω : Env) (π : Path) (τ : Ty) (J : T) (g : Option ℚ) (ℓ' : PLoc)
    (X : IProp GF) : T :=
  iprop((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf (.box τ) ∧
      τn.shape = (Ty.box τ).shape⌝ → Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗
        upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)

theorem stmt_free [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (hX : ClExists GF CI interpI) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place} {τ : Ty}
    {π : Path} {τ_b : Ty} {Ω' : Env}
    (e : s = .free p) (hp : O.ok Γ Ω p .mut (.box τ) π) (hfg : Forgettable D Δ Γ ∅ false τ)
    (hc : Compat D τ_b (.box τ)) (hw : Env.Write Ω π (.bot τ_b) Ω')
    (eo : Out = {.state .unit Γ Ω'}) (hwτ : τ.WellFormed D Δ) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst e eo
  intro E σ ι F J hA hJ hok
  have hok' : EnvOk D Γ Ω' := ⟨Inv.envAll_write hok.1 (by simp [Ty.allLifetimes]) hw,
    Inv.write_formed hD hok.2.1 (O.toBC hp) (.bot rfl hc) hw⟩
  have hnm := Inv.write_names hw
  have hsh : τ_b.shape = (Ty.box τ).shape := hc.toShape
  have hsh' : (Ty.bot τ_b).shape = (Ty.box τ).shape := by simpa [Ty.shape] using hsh
  have hly : ι.layoutOf (.bot τ_b) = ι.layoutOf (.box τ) := layoutOf_eq hsh'
  have hL : shareIn ι (.bot τ_b) = .empty (.ptr (.box (ι.shapeOf τ)) (shareIn ι τ).layout) := by
    rw [shareIn_bot, layoutOf_eq (ι := ι) hsh, ← layout_shareIn, shareIn_box]; rfl
  simp only [Statement.subst]
  unfold plFrame
  iintro ⟨-, ⟨Hcur, %hn, #HLf⟩, Hcl⟩
  have hn' : ∀ x τ', (x, τ') ∈ Ω'.bindings → (E.lookup x).isSome := fun x τ' hx => by
    have : x ∈ Ω.bindings.map Prod.fst := hnm ▸ List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨y, τ₀⟩, hy, rfl⟩ := List.mem_map.1 this
    exact hn _ τ₀ hy
  iapply (BorrowCheck.PL.Logic.wp_free_tracked (Q := iprop(curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω' ∗ J))) (P := iprop(curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J))))
  · intro S
    iintro HS ⟨Hcur, Hcl⟩
    imod (envFocusAt O hp hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ Hcl with Hcl
    ihave Hcl := forgetFact_of ts hA $$ Hcl
    have hbx : RawI.ownI (shareIn ι (.box τ)) = RawI.ownI (GF := GF) (.ptr (.box (ι.shapeOf τ)) (shareIn ι τ)) := by
      rw [shareIn_box]
    ihave Hcl := clG_mono (Q := upd iprop(∃ (a : PLoc × IProp GF × PLoc) (g : Option ℚ),
        Timed.liftI iprop(⌜PlaceFact (GF := GF) (D := D) E p (a.1, a.2.1)⌝) ∗ Timed.liftI a.2.1 ∗
        Timed.liftI (Mem.ptr a.1 (.box (ι.shapeOf τ)) a.2.2 (shareIn ι τ).layout) ∗
        Timed.liftI (Mem.blk a.2.2) ∗
        Timed.liftI (Mem.cell a.2.2 (shareIn ι τ).layout) ∗ restF (GF := GF) (D := D) E ι Ω π τ J g a.1 a.2.1)) (by
        iintro ⟨#HFg, ⟨%ℓ', %X, %g, %hpl, HX, HO, HB⟩, HJ⟩
        ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (τ := shareIn ι (.box τ)) (ℓ := ℓ') $$ HO
        ihave #Hle := HFg $$ %(τ, ℓ') %(And.intro hfg hwτ)
        rw [hbx]
        ihave H := free_ptr (GF := GF) (σ := shareIn ι τ) (ℓ := ℓ') (ℓ' := ℓ') (b := .box (ι.shapeOf τ)) $$ [HO]
        · isplitl []; iexact Hle; iexact HO
        imod H with ⟨%ℓ₁, Hp, Htk, Hc⟩
        ihave Htk := (show boxTok (GF := GF) (K := BCK) (.box (ι.shapeOf τ)) ℓ₁ ⊢@{T} Timed.liftI (Mem.blk ℓ₁) by
          unfold boxTok; rw [ite_eq_right (by simp)]) $$ Htk
        imodintro
        iexists (ℓ', X, ℓ₁), g
        isplitl []
        · iapply (Timed.liftI_mono (pure_intro (φ := PlaceFact (GF := GF) (D := D) E p (ℓ', X)) hpl :
            (emp : IProp GF) ⊢ _) : Timed.liftI (emp : IProp GF) ⊢@{T} _)
          iempintro
        isplitl [HX]; iexact HX
        isplitl [Hp]; iexact Hp
        isplitl [Htk]; iexact Htk
        isplitl [Hc]; iexact Hc
        unfold restF; iframe) $$ Hcl
    imod clG_run $$ Hcl with Hcl
    ihave ⟨%a, Hcl⟩ := clG_exists hX $$ Hcl
    ihave ⟨%g, Hcl⟩ := clG_exists hX $$ Hcl
    obtain ⟨ℓ', X, ℓ₁⟩ := a
    icases clG_embed.mp $$ Hcl with ⟨Hpl, Hcl⟩
    icases clG_embed.mp $$ Hcl with ⟨HX, Hcl⟩
    icases clG_embed.mp $$ Hcl with ⟨Hp, Hcl⟩
    icases clG_embed.mp $$ Hcl with ⟨Htk, Hcl⟩
    icases clG_embed.mp $$ Hcl with ⟨Hc, Hcl⟩
    ihave Htk := (show Mem.blk (GF := GF) ℓ₁ ⊢@{IProp GF} BorrowCheck.PL.Logic.allocTok ℓ₁.path.id_block from
      sep_elim_right) $$ Htk
    icases Hpl with %hpl
    imod cell_pointsTo (D := D) $$ [HS Hc] with ⟨HS, %vb, Hb, -⟩
    · iframe
    icases ptr_iff.1 $$ Hp with ⟨%τP, %τ', Hpt, %hfacts, #Hl⟩
    obtain ⟨hfit, hpo, hwf, hlay, hroot⟩ := hfacts
    obtain ⟨hk, hpr⟩ := hroot _ rfl
    obtain ⟨k₁, ⟨id₁, pr₁⟩⟩ := ℓ₁
    simp only at hk hpr
    subst hk hpr
    icases +keep (hpl S _) $$ HS Hcur HX Hpt with %hplace
    ihave Hp := ptr_iff.2 $$ [Hpt]
    · iexists τP, τ'
      iframe Hpt
      isplitr
      · ipureintro; exact ⟨hfit, hpo, hwf, hlay, fun _ _ => ⟨rfl, rfl⟩⟩
      · iexact Hl
    ihave Hc := Mem.ptr_cell $$ Hp
    ihave Hcl := (clG_embed (R := iprop(X ∗ Mem.cell ℓ' (.ptr (.box (ι.shapeOf τ)) (shareIn ι τ).layout)))).mpr
      $$ [HX Hc Hcl]
    · isplitl [HX Hc]
      · iframe
      · iexact Hcl
    ihave Hcl := clG_mono (Q := upd iprop(envOwnI GF D (envLoc E) ι Ω' ∗ J)) (by
      unfold restF
      iintro ⟨HXC, HB, HJ⟩
      ihave ⟨HX, Hc⟩ := (Timed.liftI_sep : Timed.liftI iprop(X ∗ Mem.cell ℓ' (.ptr (.box (ι.shapeOf τ))
        (shareIn ι τ).layout)) ⊣⊢@{T} _).mp $$ HXC
      ihave HO : RawI.ownO g (shareIn ι (.bot τ_b)) ℓ' $$ [Hc]
      · rw [hL]
        iapply (RawI.ownO_cell (GF := GF) (g := g) (σ := .empty (.ptr (.box (ι.shapeOf τ)) (shareIn ι τ).layout))
          (τ := .empty (.ptr (.box (ι.shapeOf τ)) (shareIn ι τ).layout)) (ℓ := ℓ') (.empty _) : _ ⊢@{T} _)
        isplitl []
        · iapply (IslandsI.leF_refl (GF := GF) (c := ((Share.empty (.ptr (.box (ι.shapeOf τ)) (shareIn ι τ).layout) :
            Share CAtom BCK BC.Shape), ℓ'))); iempintro
        rw [rawI]; iexact Hc
      ihave H := HB $$ %(.bot τ_b) %Ω' %⟨hw, hly, hsh'⟩ HX HO
      iapply (IslandsG.upd_frame_r (interp := interpI) (P := envOwnI GF D (envLoc E) ι Ω') (Q := J))
      isplitl [H]; iexact H; iexact HJ) $$ Hcl
    imod clG_run $$ Hcl with Hcl
    imodintro
    iexists id₁, τP, ℓ'.path, vb
    isplitr
    · ipureintro; exact hplace
    iframe HS Hb Htk Hcur Hcl
  · isplitl [Hcur Hcl]
    · iframe
    · iintro ⟨Hcur, Hcl⟩
      iapply (postI_intro (GF := GF) (D := D) (Γ := Γ) (Ω := Ω') rfl Iface.Keeps.refl hok')
      unfold plFrame
      iframe
      isplitr
      · ipureintro
        exact hn'
      · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) hsh' hw)) $$ HLf

end BorrowCheck.BL.RulesI

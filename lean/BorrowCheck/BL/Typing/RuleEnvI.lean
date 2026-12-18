module

public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Typing.PlaceOracleI
public import BorrowCheck.BL.Typing.CrossedPL
public import BorrowCheck.BL.Spec.SolidIn
public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BL.Typing.RuleReorgI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the environment-level focus at the mutable capability, from the place fields. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv pointsTo)
open Iris Iris.BI

theorem binding_of_pos {Ω : Env} {x : String} {i : Nat} {τ : Ty} (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some τ) : Ω.bindings[i]? = some (x, τ) := by
  obtain ⟨hi, hn, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hx
  simp only [Env.lookup, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hl
  rw [List.getElem?_eq_getElem hi, Option.some.injEq]
  rcases h : Ω.bindings[i] with ⟨y, τ'⟩
  rw [h] at hn hl
  simp only [beq_iff_eq] at hn
  simp_all

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- Every binding's boxes point to shares solid at the end. -/
def EnvSolid (ι : Interp CAtom) (Ω : Env) : Prop := ∀ x τ, (x, τ) ∈ Ω.bindings → BoxSolid ι τ

theorem boxSolid_of_args {ι : Interp CAtom} (hty : ∀ a, (ι.args.ty a).silent (fun _ => true) = false) :
    ∀ τ : Ty, BoxSolid ι τ
  | .box τ => .box (shareIn_solid ι hty τ) (boxSolid_of_args hty τ)
  | .tuple τs => .tuple fun τ h => have := List.sizeOf_lt_of_mem h; boxSolid_of_args hty τ
  | .cons _ _ _ υs => .cons fun υ h => have := List.sizeOf_lt_of_mem h; boxSolid_of_args hty υ
  | .mutLoan _ τ => .mutLoan (boxSolid_of_args hty τ)
  | .shrLoan _ τ => .shrLoan (boxSolid_of_args hty τ)
  | .resLoan _ _ τ_c _ _ => .resLoan (boxSolid_of_args hty τ_c)
  | .mutBorrow _ _ τ_c => .mutBorrow (boxSolid_of_args hty τ_c)
  | .shrBorrow _ τ => .shrBorrow (boxSolid_of_args hty τ)
  | .lit _ => .lit
  | .var _ => .var
  | .symbolic _ _ => .symbolic
  | .ifThenElse _ _ _ => .ifThenElse
  | .bot _ => .bot
  | .adt _ _ _ => .adt
  | .variants _ _ _ => .variants
  | .fnPtr _ _ _ _ => .fnPtr
  | .resBorrow _ _ _ _ => .resBorrow

theorem boxSolid_of_agree {Δ : TyVarCtx} {ι : Interp CAtom} {σ : Subst} {F : Iface} (hA : AgreeI D Δ ι σ F)
    (τ : Ty) : BoxSolid ι τ :=
  boxSolid_of_args hA.solid τ

theorem envSolid_of_agree {Δ : TyVarCtx} {ι : Interp CAtom} {σ : Subst} {F : Iface} (hA : AgreeI D Δ ι σ F)
    (Ω : Env) : EnvSolid ι Ω :=
  fun _ τ _ => boxSolid_of_agree hA τ

/-- Every variable's type is well formed in a context `ι` reads at the shapes of a ground instance. -/
def EnvShapes (ι : Interp CAtom) (Ω : Env) : Prop := ∀ x τ, (x, τ) ∈ Ω.bindings → ShapeAgree D ι τ

theorem envShapes_of_agree {Δ : TyVarCtx} {ι : Interp CAtom} {σ : Subst} {F : Iface} (hA : AgreeI D Δ ι σ F)
    {Ω : Env} (hw : Env.WellFormed D Δ Ω) : EnvShapes (D := D) ι Ω :=
  fun x τ h => ⟨Δ, σ, hw x τ h, hA.shape⟩

/-- The place `p` of the environment at the mutable capability, at any location map `η`: the place is owned at
    its type at the location reached along what is crossed, and writing any type there restores the environment
    written by BC; at `noDerefShr`, whose meaning is the mutable focus, the same. -/
theorem env_focusG_kR (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path} {k : Capa}
    (hk : k = .mut ∨ k = .noDerefShr) (hp : O.ok Γ Ω p k τ π) (hok : EnvOk D Γ Ω) {η : String → PLoc} {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) (hsh : EnvShapes (D := D) ι Ω) {F : Iface} {J : tProp GF CI} :
    ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜(X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ') ∧
        ∀ τx, Ω.lookup π.pos = some τx → (X ∗ Mem.laid (η p.var) (ι.layoutOf τx) ⊢ Mem.laid ℓ' (ι.layoutOf τ))⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
      IslandsI.quietBy (RdBy GF D X) g iprop(∀ (τn : Ty) (Ω' : Env),
        ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
        Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗ upd (envOwnI GF D η ι Ω')))) ∗
      J) := by
  rcases hk with rfl | rfl <;> (
    obtain ⟨x, P, i, τx, Pi, e₁, e₂, hx, hl, htp, hsem⟩ := O.sound hp hok.2
    subst e₁ e₂
    have hb := binding_of_pos hx hl
    have hv : PathElem.deref ∈ Pi → τx.ValidLifetimes Γ ∧ BoxSolid ι τx := fun _ =>
      ⟨hok.1 x τx (List.mem_of_getElem? hb), hbs x τx (List.mem_of_getElem? hb)⟩
    obtain ⟨l⟩ := Ω
    have hacc := BigSepL.bigSepL_insert_acc (PROP := tProp GF CI)
      (Φ := fun _ q => RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1)) hb
    have hacc' := (envOwnI_noBusy (GF := GF) (D := D) (η := η) (ι := ι) (l := l)).trans
      ((Timed.only_mono hacc).trans RawI.only_peel)
    have hfoc := hsem ι F (η x) iprop(IslandsI.noBusyOnly iprop(∀ y : String × Ty,
      RawI.ownI (GF := GF) (shareIn ι y.2) (η y.1) -∗
        [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (η z.1)) ∗ J) none
      (hsh x τx (List.mem_of_getElem? hb)) hv
    simp only [ownO_none] at hfoc
    refine (clG_mono ((sep_mono_left hacc').trans sep_assoc.mp)).trans <| hfoc.trans (BIUpdate.mono (clG_mono ?_))
    iintro ⟨H, HA, HJ⟩
    icases H with ⟨%ℓ', %X, %g, %hX, HX, HO, HB⟩
    iframe HJ
    iexists ℓ', X, g
    iapply (pure_andI ⟨hX.1, fun τ' hl' => by
        have e' : τ' = τx := Option.some.inj (hl'.symm.trans hl)
        subst e'; exact hX.2.1⟩)
    isplitl [HX]
    · iexact HX
    isplitl [HO]
    · iexact HO
    iapply (quietBy_close_only (fun _ h => h) ?_) $$ HB HA
    iintro ⟨HB, HA⟩ %τn %Ω' %⟨hw, hly, hsh⟩ HX HN
    obtain ⟨e, eΩ, hl', hw'⟩ := hw
    rename_i i' Pi' τx' τo
    simp only [Path.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    subst eΩ
    rw [hl] at hl'
    cases hl'
    ihave HBo := HB $$ %τn %τo %⟨hw', hly, hsh⟩ HX HN
    imod HBo
    imodintro
    have hu : (Env.update ⟨l⟩ i τo) = ⟨l.set i (x, τo)⟩ := by simp [Env.update, hb]
    rw [hu]
    unfold envOwnI
    ispecialize HA $$ %(x, τo) HBo
    iexact HA)

theorem env_focusG_k (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path} {k : Capa}
    (hk : k = .mut ∨ k = .noDerefShr) (hp : O.ok Γ Ω p k τ π) (hok : EnvOk D Γ Ω) {η : String → PLoc} {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) (hsh : EnvShapes (D := D) ι Ω) {F : Iface} {J : tProp GF CI} :
    ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ'⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
      ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
        Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗ upd (envOwnI GF D η ι Ω'))) ∗ J) :=
  (env_focusG_kR O hk hp hok hbs hsh).trans (BIUpdate.mono (clG_mono (sep_mono_left (exists_mono fun _ =>
    exists_mono fun _ => exists_mono fun _ => and_mono (pure_mono And.left)
      (sep_mono_right (sep_mono_right IslandsI.quietBy_elim))))))

theorem env_focusG (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .mut τ π) (hok : EnvOk D Γ Ω) {η : String → PLoc} {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) (hsh : EnvShapes (D := D) ι Ω) {F : Iface} {J : tProp GF CI} :
    ClG ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ'⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
      ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
        Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗ upd (envOwnI GF D η ι Ω'))) ∗ J) :=
  env_focusG_k O (.inl rfl) hp hok hbs hsh

/-- The place `p` of the environment at the mutable capability: PL evaluates it to the location reached along
    what is crossed, the place is owned at its type, and writing any type there restores the environment
    written by BC. `env_focusG` at `envLoc E`, with PL's place evaluation. -/
theorem env_focusI (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .mut τ π) (hok : EnvOk D Γ Ω) {E : PL.Env}
    (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) (hsh : EnvShapes (D := D) ι Ω) {F : Iface} {J : tProp GF CI} :
    ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜∀ S v, ⊢ stateInterp D S -∗ curEnv E -∗ X -∗ pointsTo ℓ'.kind ℓ'.path v -∗ ⌜PL.Place D S p v ℓ'.path⌝⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
      ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
        Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗
          upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J) := by
  have hp' := O.toBC hp
  obtain ⟨e₁, -, hx, hl, -⟩ := hp'
  subst e₁
  rename_i x P i τx Pi
  obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (hn x τx (List.mem_of_getElem? (binding_of_pos hx hl)))
  refine (env_focusG O hp hok hbs hsh).trans (BIUpdate.mono (clG_mono ?_))
  iintro ⟨⟨%ℓ', %X, %g, %hX, HX, HO, HB⟩, HJ⟩
  iframe HJ
  iexists ℓ', X, g
  iapply (pure_andI (by
    intro S v
    have hX' : X ⊢ crossed (GF := GF) (⟨.stack, ⟨b, []⟩⟩ : PLoc) P ℓ' := by
      rw [← envLoc_eq hbx]; exact hX
    iintro HS Hc HXX Hpt
    ihave Hcr := hX' $$ HXX
    iapply (place_crossed (GF := GF) (D := D) (S := S) (v := v) hbx) $$ HS Hc Hcr Hpt))
  iframe

end BorrowCheck.BL.RulesI

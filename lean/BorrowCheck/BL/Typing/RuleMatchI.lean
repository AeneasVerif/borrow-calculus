module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleCopyI
public import BorrowCheck.BL.Typing.InvWf
public import BorrowCheck.BL.Typing.FieldsILeaf
public import BorrowCheck.BL.Sem.ValueLitI
public import BorrowCheck.PL.Logic.Switch
public import BorrowCheck.PL.Logic.Match
public import BorrowCheck.BL.Sem.OpenAdtI
public import BorrowCheck.BL.Typing.InvFormed

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the discriminant statements. A place is looked at by the reading of `immut`: a literal by `seen_val`, a
    constructor by its head cell (`seen_tag`); the state then tells what `switch` / `match` read. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv pointsTo wp wpB)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

/-- A look at a place seen in the state `S`: `φ` observed at the place, the place still seen. -/
def LookS (D : DeclCtx) (S : PL.State) (φ : PLoc → Prop) (τ : Share CAtom BCK BC.Shape) : Prop :=
  ∀ (Bk : tProp GF CI) (ℓ : PLoc), Timed.liftI (stateInterp D S) ∗ RawI.seenI Bk τ ℓ ⊢ upd (interp := interpI)
    iprop(∃ _ : {_u : Unit // φ ℓ}, Timed.liftI (stateInterp D S) ∗ RawI.seenI Bk τ ℓ)

/-- A look at the place `p` of the environment at `immut`: what a look at the place seen tells, the environment
    and the clock unchanged. -/
theorem env_lookI (O : PlaceOracle GF D) (hE : ClExists GF CI interpI) {Γ : LftCtx} {Ω : Env} {p : Place}
    {τ : Ty} {π : Path} (hp : O.ok Γ Ω p .immut τ π) (hok : EnvOk D Γ Ω) {E : PL.Env}
    (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) {ι : Interp CAtom} (hbs : EnvSolid ι Ω)
    {F : Iface} {J : tProp GF CI} (S : PL.State) {φ : PLoc → Prop} (hlook : LookS (GF := GF) D S φ (shareIn ι τ)) :
    stateInterp D S ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> (⌜∃ ℓ', ReadsAt D S E p ℓ' ∧ φ ℓ'⌝ ∗ stateInterp D S ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J)) := by
  iintro ⟨HS, HCl⟩
  imod (env_seenI O hp hok hn hbs S) $$ [HS HCl] with ⟨HS, %Bk, HCl⟩
  · iframe
  ihave HCl := clGo_embed.2 $$ [HS HCl]
  · iframe HS; iexact HCl
  have hA1 : iprop(Timed.liftI (stateInterp D S) ∗ ((∃ z : {ℓ' : PLoc // ReadsAt D S E p ℓ'},
      RawI.seenI Bk (shareIn ι τ) z.1) ∗ ((Bk -∗ iprop(RdI ∗ envOwnI GF D (envLoc E) ι Ω)) ∗ J))) ⊢
      ∃ z : {ℓ' : PLoc // ReadsAt D S E p ℓ'}, upd (interp := interpI) iprop((∃ _ : {_u : Unit // φ z.1},
        Timed.liftI (stateInterp D S) ∗ RawI.seenI Bk (shareIn ι τ) z.1) ∗
        ((Bk -∗ iprop(RdI ∗ envOwnI GF D (envLoc E) ι Ω)) ∗ J)) := by
    iintro ⟨HS, ⟨%z, Hz⟩, HW⟩
    iexists z
    imod (hlook Bk z.1) $$ [HS Hz] with H
    · iframe HS Hz
    imodintro
    iframe
  ihave HCl := clGo_mono hA1 $$ HCl
  icases clGo_exists hE $$ HCl with ⟨%z, HCl⟩
  imod clGo_run $$ HCl with HCl
  ihave HCl := clGo_mono sep_exists_right.1 $$ HCl
  icases clGo_exists hE $$ HCl with ⟨%u, HCl⟩
  ihave HCl := clGo_mono sep_assoc.1 $$ HCl
  icases clGo_embed.1 $$ HCl with ⟨HS, HCl⟩
  have hfin : iprop(RawI.seenI Bk (shareIn ι τ) z.1 ∗
      ((Bk -∗ iprop(RdI ∗ envOwnI GF D (envLoc E) ι Ω)) ∗ J)) ⊢
      upd (interp := interpI) iprop(RdI ∗ (envOwnI GF D (envLoc E) ι Ω ∗ J)) := by
    iintro ⟨Hs, HB, HJ⟩
    ihave Hbk := seen_end (GF := GF) (Loc := PLoc) (Bk := Bk) (σ := shareIn ι τ) (ℓ := z.1) $$ Hs
    imod Hbk
    ihave ⟨HR, Henv⟩ := HB $$ Hbk
    imodintro
    iframe
  ihave HCl := clGo_mono hfin $$ HCl
  imod clGo_run $$ HCl with HCl
  imodintro
  isplitr
  · ipureintro; exact ⟨z.1, z.2, u.2⟩
  iframe HS
  iapply clG_open.2
  iexact HCl

theorem cnode_def {ℓ : PLoc} {b : BC.Shape} {n m : Nat} :
    Mem.cnode (GF := GF) ℓ b n m = iprop(∃ T τs, ⌜IsConOf D b n T τs⌝ ∗
      PL.Logic.shapeAt ℓ.kind ℓ.path (.adt T n τs m)) := rfl

theorem hasType_of_leAll {l l' : Literal.Ty} {c : Literal.Val} (h : BCLeaf.leAll (.lit l') (.lit l))
    (hc : c.HasType (.lit l')) : c.HasType (.lit l) := by
  rcases h with rfl | ⟨c₀, rfl, rfl⟩
  · exact hc
  · rcases hc with e | e
    · simp only [Literal.Val.toType, Ty.lit.injEq] at e
      cases c <;> simp [Literal.Val.ty] at e
    · simp only [Ty.lit.injEq, Literal.Ty.val.injEq] at e
      subst e; exact .inl rfl

/-- At BC's leaf the facts of a literal type grow along the order of leaves. -/
theorem leaf_mono [LeafValI GF D] {l : Literal.Ty} {v : PL.Value} (k' : BCK)
    (h : RawI.leafLeE (B := BC.Shape) k' (.lit l)) :
    LeafI.interp (GF := GF) PLoc BC.Shape k' v ⊢ LeafI.interp (GF := GF) PLoc BC.Shape (.lit l : BCK) v := by
  obtain ⟨_, h⟩ := h
  cases k' with
  | lit l' =>
    refine (LeafValI.lit (GF := GF) (D := D) l' v).1.trans ((pure_mono ?_).trans (LeafValI.lit (GF := GF) (D := D) l v).2)
    exact fun ⟨c, e, hc⟩ => ⟨c, e, hasType_of_leAll h hc⟩
  | fn _ | item _ _ | ty _ | args _ => exact h.elim

/-- A literal seen: its value observed in the state, a literal of the type. -/
theorem seen_look_lit [LeafValI GF D] {l : Literal.Ty} (S : PL.State) :
    LookS (GF := GF) D S (fun ℓ => ∃ c, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.lit c) ∧ c.HasType (.lit l))
      (.val (.lit l : BCK)) := by
  intro Bk ℓ
  iintro ⟨HS, H⟩
  imod (seen_val (GF := GF) (Loc := PLoc) (σ := .val (.lit l : BCK)) (σc := .val (.lit l : BCK)) (Bk := Bk) (ℓ := ℓ)
    (S := S) (Share.Dup.val _)) $$ [HS H] with ⟨%v, %hr, HS, HV, H⟩
  · iframe HS H; isplitl []
    · iapply (ResCore.lerF_reflR (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (ρ := .val (.lit l : BCK)) (x := ℓ))
      iempintro
    · iapply (copyLiveN_none (GF := GF) (Loc := PLoc) (σc := (.val (.lit l : BCK) : Share CAtom BCK BC.Shape))
        fun b hb => by cases hb)
      iempintro
  ihave HV := ownVI_val (GF := GF) (Loc := PLoc) (B := BC.Shape) (k := (.lit l : BCK)) (v := v)
    (fun k' h => leaf_mono (D := D) k' h) $$ HV
  ihave %hv := (Timed.liftI_mono (LeafValI.lit (GF := GF) (D := D) l v).1).trans
    (RawI.liftI_pure (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) $$ HV
  imodintro
  iexists ⟨(), let ⟨c, e, hc⟩ := hv; ⟨c, by subst e; exact hr, hc⟩⟩
  iframe

/-- A constructor seen: its head observed in the state. -/
theorem seen_look_con {b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)} (S : PL.State) :
    LookS (GF := GF) D S (fun ℓ => ∃ T τs vs, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.adt T n τs vs))
      (.variant b [(n, σs)]) := by
  intro Bk ℓ
  iintro ⟨HS, H⟩
  imod (seen_tag (GF := GF) (Loc := PLoc) (Bk := Bk) (b := b) (alts := [(n, σs)]) (ℓ := ℓ)) $$ H with
    ⟨%n', %τs', %hm, Hc, Hback⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  ihave ⟨%hc, HS, Hc⟩ := obs_and (K := BCK) (B := BC.Shape) (obs_cnode (K := BCK) (B := BC.Shape) (ℓ := ℓ) (S := S)
    (b := b) (n := n') (m := τs'.length)) $$ [HS Hc]
  · iframe HS Hc
  obtain ⟨v, vs, -, ⟨T, τs, rfl, -⟩, hr⟩ := hc
  ihave H := Hback $$ Hc
  imodintro
  iexists ⟨(), T, τs, vs, hr⟩
  iframe

variable {hD : D.WellFormed}

theorem substLitBranches_mem' {σ : Subst} {bs : PartialMap Literal.Val Block} {lv : Literal.Val} :
    lv ∈ Statement.substLitBranches σ bs ↔ lv ∈ bs := by
  obtain ⟨dom, get⟩ := bs; rfl

theorem substLitBranches_get' {σ : Subst} {bs : PartialMap Literal.Val Block} {lv : Literal.Val}
    (h : lv ∈ Statement.substLitBranches σ bs) :
    (Statement.substLitBranches σ bs)[lv] = Block.subst σ (bs[lv]'(substLitBranches_mem'.mp h)) := by
  obtain ⟨dom, get⟩ := bs; rfl

theorem substCtorBranches_get?' {σ : Subst} {bs : PartialMap Nat Block} {n : Nat} (h : n ∈ bs) :
    (Statement.substCtorBranches σ bs)[n]? = some (Block.subst σ bs[n]) := by
  obtain ⟨dom, get⟩ := bs
  change (if h' : n ∈ dom then some (Block.subst σ (get n h')) else none) = _
  have hn : n ∈ dom := h
  simp [hn]
  rfl

/-- `Eval-Switch`. -/
theorem stmtI_switch [LeafValI GF D] (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome}
    {p : Place} {π : Path} {τ_lit : Ty} {branches : PartialMap Literal.Val Block} {b_other : Option Block}
    {Outs : (lit : Literal.Val) → lit ∈ branches → Set Outcome} {Out_other : Set Outcome}
    (h₁ : s = .switch p branches b_other) (hp : O.ok Γ Ω p .immut τ_lit π) (hlt : τ_lit.IsLitType)
    (hcov : b_other = none → ∀ v_lit : Literal.Val, v_lit.HasType τ_lit → v_lit ∈ branches)
    (hsub : ∀ lit (hlit : lit ∈ branches), Outs lit hlit ⊆ Out)
    (hsubo : ∀ b, b_other = some b → Out_other ⊆ Out)
    (hb : ∀ lit (hlit : lit ∈ branches), SemBI GF D hD Δ Γ Ω branches[lit] (Outs lit hlit))
    (hbo : ∀ b, b_other = some b → SemBI GF D hD Δ Γ Ω b Out_other) : SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁
  obtain ⟨l, rfl⟩ : ∃ l, τ_lit = .lit l := by
    cases τ_lit with
    | lit l => exact ⟨l, rfl⟩
    | _ => exact hlt.elim
  intro E σ ι F J hA hAdm hok
  simp only [Statement.subst]
  refine PL.Logic.wp_switch (Lv := fun lv => lv.HasType (.lit l)) (fun S => ?_) (fun lv h hl => ?_)
    (fun lv b hl hnm hfb => ?_) (fun lv hl => ?_)
  · unfold plFrame
    iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
    imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      rw [shareIn_lit]; exact seen_look_lit (GF := GF) (D := D) S)) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
    · iframe
    icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
    imodintro
    isplitr
    · ipureintro
      obtain ⟨ℓ', hR, c, hc, ht⟩ := hr
      exact ⟨c, ℓ'.path, hR _ hc hEnv, ht⟩
    iframe
    isplitr
    · ipureintro; exact hn
    · iexact HLf
  · rw [substLitBranches_get' h]
    exact (hb lv _ E σ ι F J hA hAdm hok).trans (wpB_monoI (postI_mono (hsub lv _)))
  · cases hbo' : b_other with
    | none => rw [hbo'] at hfb; cases hfb
    | some b₀ =>
      rw [hbo'] at hfb
      simp only [Statement.substFallback, Option.some.injEq] at hfb
      subst hfb
      exact (hbo b₀ hbo' E σ ι F J hA hAdm hok).trans (wpB_monoI (postI_mono (hsubo b₀ hbo')))
  · cases hbo' : b_other with
    | none => exact .inl (substLitBranches_mem'.mpr (hcov hbo' lv hl))
    | some b₀ => exact .inr (by simp [Statement.substFallback])

/-- `Eval-Match` at a constructor type. -/
theorem stmtI_matchCons (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place} {π : Path}
    {T : String} {n : Nat} {τs υs : List Ty} {branches : PartialMap Nat Block} {b_l : Block}
    {Out_l : Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.cons T n τs υs) π) (hn : n ∈ branches)
    (hbl : branches[n] = b_l) (hsub : Out_l ⊆ Out) (hb : SemBI GF D hD Δ Γ Ω b_l Out_l) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ hbl
  intro E σ ι F J hA hAdm hok
  simp only [Statement.subst]
  refine PL.Logic.wp_match (Cn := fun c => c = n) (fun S => ?_) (fun c b hc hbc => ?_) (fun c hc => ?_)
  · unfold plFrame
    iintro HS ⟨HC, ⟨Hc, %hn', #HLf⟩, HCl⟩
    imod (env_lookI O hE hp hok.ok hn' (envSolid_of_agree hA Ω) S (by
      rw [shareIn_cons]; exact seen_look_con (GF := GF) (D := D) S)) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
    · iframe
    icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
    imodintro
    isplitr
    · ipureintro
      obtain ⟨ℓ', hR, T', τs', vs, hc⟩ := hr
      exact ⟨T', n, τs', vs, ℓ'.path, hR _ hc hEnv, rfl⟩
    iframe
    isplitr
    · ipureintro; exact hn'
    · iexact HLf
  · subst hc
    rw [substCtorBranches_get?' hn, Option.some.injEq] at hbc
    subst hbc
    exact (hb E σ ι F J hA hAdm hok).trans (wpB_monoI (postI_mono hsub))
  · subst hc; exact ⟨_, substCtorBranches_get?' hn⟩

/-! ## Match at a declared type: the environment refined to the constructor read -/

/-- `X` leads from the environment `E` along `p` to `ℓ'`: what the state reads at `ℓ'` is the value of `p`. -/
def LeadsTo (D : DeclCtx) (E : PL.Env) (p : Place) (ℓ' : PLoc) (X : IProp GF) : Prop :=
  ∀ (S : PL.State) (Y : IProp GF) (φ : PL.Value → Prop),
    (⊢ stateInterp D S -∗ Y -∗ ⌜∃ v, PL.Logic.StateReadC S ℓ'.path ℓ'.kind.tags v ∧ φ v⌝) →
    ⊢ stateInterp D S -∗ curEnv E -∗ X -∗ Y -∗ ⌜∃ v, PL.Place D S p v ℓ'.path ∧ φ v⌝

theorem place_crossed_with {S : PL.State} {E : PL.Env} {x : String} {b : PL.BlockId} {P : List Proj}
    {ℓ' : PLoc} {Y : IProp GF} {φ : PL.Value → Prop} (hb : E.lookup x = some b)
    (hY : ⊢ stateInterp D S -∗ Y -∗ ⌜∃ v, PL.Logic.StateReadC S ℓ'.path ℓ'.kind.tags v ∧ φ v⌝) :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ crossed (GF := GF) (⟨.stack, ⟨b, []⟩⟩ : PLoc) P ℓ' -∗ Y -∗
      ⌜∃ v, PL.Place D S ⟨x, P⟩ v ℓ'.path ∧ φ v⌝ := by
  iintro HS Hcur Hc HY
  icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hcur with %henv
  icases crossed_eval_with hY $$ HS Hc HY with %h
  ipureintro
  obtain ⟨v₀, v, hr, he, hφ⟩ := h
  exact ⟨v, .base rfl (henv ▸ hb) hr.read he, hφ⟩

/-- `env_focusI`, the place reached told by any resource that tells what the state reads there. -/
theorem env_focusI_with (O : PlaceOracle GF D) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : O.ok Γ Ω p .mut τ π) (hok : EnvOk D Γ Ω) {E : PL.Env}
    (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) {ι : Interp CAtom}
    (hbs : EnvSolid ι Ω) (hsh : EnvShapes (D := D) ι Ω) {F : Iface} {J : tProp GF CI} :
    ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢ |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜LeadsTo D E p ℓ' X⌝ ∧ (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
      ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf τ ∧ τn.shape = τ.shape⌝ →
        Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J) := by
  obtain ⟨x, P, i, τx, Pi, e₁, e₂, hx, hl, htp, hsem⟩ := O.sound hp hok.2
  subst e₁ e₂
  have hb := binding_of_pos hx hl
  obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (hn x τx (List.mem_of_getElem? hb))
  have hv : PathElem.deref ∈ Pi → τx.ValidLifetimes Γ ∧ BoxSolid ι τx := fun _ =>
    ⟨hok.1 x τx (List.mem_of_getElem? hb), hbs x τx (List.mem_of_getElem? hb)⟩
  obtain ⟨l⟩ := Ω
  have hacc := BigSepL.bigSepL_insert_acc (PROP := tProp GF CI)
    (Φ := fun _ q => RawI.ownI (GF := GF) (shareIn ι q.2) (envLoc E q.1)) hb
  have hfoc := hsem ι F (envLoc E x) iprop((∀ y : String × Ty,
    RawI.ownI (GF := GF) (shareIn ι y.2) (envLoc E y.1) -∗
      [∗list] k ↦ z ∈ l.set i y, RawI.ownI (GF := GF) (shareIn ι z.2) (envLoc E z.1)) ∗ J) none
    (hsh x τx (List.mem_of_getElem? hb)) hv
  simp only [ownO_none] at hfoc
  replace hfoc := hfoc.trans (BIUpdate.mono (clG_mono (sep_mono_left (exists_mono fun _ => exists_mono fun _ =>
    exists_mono fun _ => and_mono .rfl (sep_mono_right (sep_mono_right IslandsI.quietBy_elim))))))
  refine (clG_mono ((sep_mono_left hacc).trans sep_assoc.mp)).trans <| hfoc.trans (BIUpdate.mono (clG_mono ?_))
  iintro ⟨H, HA, HJ⟩
  icases H with ⟨%ℓ', %X, %g, %⟨hX, -⟩, HX, HO, HB⟩
  iframe HJ
  iexists ℓ', X, g
  iapply (pure_andI (by
    intro S Y φ hY
    rw [envLoc_eq hbx] at hX
    iintro HS Hc HXX HY
    ihave Hcr := hX $$ HXX
    iapply (place_crossed_with (D := D) hbx hY) $$ HS Hc Hcr HY))
  isplitl [HX]
  · iexact HX
  isplitl [HO]
  · iexact HO
  iintro %τn %Ω' %⟨hw, hly, hsh⟩ HX HN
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
  iexact HA

/-- The head cell of a constructor: the state reads a value of that constructor there. -/
theorem cnode_read {S : PL.State} {ℓ : PLoc} {b : BC.Shape} {n m : Nat} :
    ⊢@{IProp GF} stateInterp D S -∗ Mem.cnode (GF := GF) ℓ b n m -∗
      ⌜∃ v, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags v ∧ ∃ T τs vs, v = .adt T n τs vs⌝ := by
  rw [cnode_def (D := D)]
  iintro HS ⟨%T, %τs, %_, Hsh⟩
  icases PL.Logic.shapeAt_readC (D := D) $$ HS Hsh with %hr
  ipureintro
  obtain ⟨v, hv, hs⟩ := hr
  obtain ⟨vs, rfl, -⟩ := PL.Logic.shapeOf_eq_some hs
  exact ⟨_, hv, T, τs, vs, rfl⟩

/-- `Eval-Match` at a declared type (with arbitrary existential constructors), on a path that crosses no
    shared reference or shared loan (`Env.NoShrAt`): the place is focused via `env_focus_share`, its witness
    narrowed via `own_adt_narrowO_ex`, fresh existential lifetimes bound via `clG_unfold`, and the refined
    environment written back under the extended naming. -/
theorem stmtI_matchAdt (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {γs : Nat → List Lifetime} {Γs : Nat → LftCtx} {σs : Nat → Subst}
    {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T T_d) (hcov : ∀ n < T_d.constructors.length, n ∈ branches)
    (hfr : ∀ k ∈ branches, Fresh (T_d.ctorExists k).length (γs k) Γ.lifetimes)
    (hΓ : ∀ k ∈ branches, Γs k = Γ.extend (γs k) [])
    (hσ : ∀ k ∈ branches, σs k = T_d.substParamsExists k αs τs ((γs k).map some))
    (hw : ∀ k (hk : k ∈ branches),
      Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (σs k)))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ (Γs k) (Ωs k hk) branches[k] (Outs k hk))
    (hns : Env.NoShrAt Ω π)
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁
  intro E σ' ι F J hA hAdm hok
  have hwf_adt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ := Inv.placeProj_wf hok.wf (O.toBC hp)
  obtain ⟨hαs_len, hlen⟩ : αs.length = T_d.lifetimes.length ∧ τs.length = T_d.typeVars.length := by
    obtain ⟨⟨T_d', hT', hα, hτ⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hwf_adt
    obtain rfl := hT.unique hT'
    exact ⟨by simpa using hα.symm, hτ.symm⟩
  simp only [Statement.subst]
  have hpm : Env.PlaceProj Γ Ω p .mut (.adt T (αs.map LftVar.ofOpt) τs) π :=
    envPlaceProj_mut_of_immut (O.toBC hp) hns
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ (hc : c ∈ branches) (ι' : Interp CAtom), ⌜F.Keeps ι ι'⌝ ∗
      ▷ ContractsI GF D hD ∗ plFrame D σ' E (Ωs c hc) ∗
      ClG ι' F (Γs c) iprop(envOwnI GF D (envLoc E) ι' (Ωs c hc) ∗ J))) (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, %ι', %hk, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    have hΓc : Γs c = Γ.extend (γs c) [] := hΓ c hc
    have hσc : σs c = T_d.substParamsExists c αs τs ((γs c).map some) := hσ c hc
    have hval_ext : Env.ValidLifetimes (Γs c) Ω := by
      rw [hΓc]
      intro y υ hy
      exact Ty.ValidLifetimes.mono
        (fun α hα => by simp only [LftLive, Inv.extend_nil_live]; exact Finset.mem_union_left _ hα)
        (hok.1 y υ hy)
    have hval_c : Env.ValidLifetimes (Γs c) (Ωs c hc) :=
      Inv.envAll_write hval_ext
        (by rw [hΓc, hσc]; exact Inv.matchConsExists_valid (Inv.envAll_placeProj hok.1 (O.toBC hp)))
        (hw c hc)
    have hform_c : Env.Formed D (Ωs c hc) := by
      have hwc := hw c hc; rw [hσc] at hwc
      exact Inv.matchConsExists_formed hD hok.2.1 (O.toBC hp) hT hwc
    exact (hb c hc E σ' ι' F J (hA.keeps hk) hAdm ⟨hval_c, hform_c, hwf c hc⟩).trans
      (wpB_monoI (postI_keeps hk (hsub c hc)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  have ⟨e₁, _, hx, hl, _⟩ := hpm
  have hbx_ex : (E.lookup p.var).isSome := by
    have hb_pos := binding_of_pos hx hl
    rw [e₁]
    exact hn _ _ (List.mem_of_getElem? hb_pos)
  obtain ⟨b_loc, hbx⟩ := Option.isSome_iff_exists.1 hbx_ex
  imod (env_focus_share (η := envLoc E) hpm hok.ok) $$ HCl with HCl
  have hA1 : iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜X ⊢ crossed (GF := GF) (envLoc E p.var) p.projs ℓ'⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) ℓ' ∗
      Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
        ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
          (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Env.Write Ω π τn Ω' ∧ τn.shape = (Ty.adt T (αs.map LftVar.ofOpt) τs).shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
        Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ' -∗
          upd (interp := interpI) (envOwnI GF D (envLoc E) { ι with lft := ρ } Ω')))) ∗ J) ⊢
      ∃ (g : Option ℚ) (z : {z : PLoc × IProp GF // LeadsTo D E p z.1 z.2}), upd (interp := interpI) iprop(
        ∃ nm : {nm : Nat × Nat × List CAtom // nm.1 < T_d.constructors.length ∧ nm.2.2.length = (T_d.ctorExists nm.1).length},
        Timed.liftI z.1.2 ∗ (Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) ∗
          ((Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) -∗
            ([∗list] a ∈ nm.1.2.2, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
            RawI.ownCell_at (GF := GF) (nm.1.2.2.map (·.atom)).toFinset (.variant (.adt T (τs.map ι.shapeOf))
              [(nm.1.1, (T_d.ctor nm.1.1).types.map
                (shareIn (declInterpExists ι T_d (T_d.ctor nm.1.1) αs τs
                  (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)))))]) z.1.1) ∗
          (Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
            ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
              (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
              Env.Write Ω π τn Ω' ∧ τn.shape = (Ty.adt T (αs.map LftVar.ofOpt) τs).shape⌝ →
            Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
            Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) z.1.1 -∗
              upd (interp := interpI) (envOwnI GF D (envLoc E) { ι with lft := ρ } Ω')) ∗ J)))) := by
    iintro ⟨⟨%ℓ', %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    have hLeads : LeadsTo D E p ℓ' X := by
      intro S' Y φ hY
      rw [envLoc_eq hbx] at hX
      iintro HS' Hc' HXX HY
      ihave Hcr := hX $$ HXX
      iapply (place_crossed_with (D := D) hbx hY) $$ HS' Hc' Hcr HY
    iexists g, ⟨(ℓ', X), hLeads⟩
    imod (RawI.own_adt_narrowO_ex (GF := GF) (Loc := PLoc) (ι := ι) (ℓ := ℓ') (g := g) hD hT hlen) $$ HO
      with ⟨%n, %m, %ats, %⟨hn_lt, hlen_ats⟩, Hn, Hcont⟩
    imodintro
    iexists ⟨(n, m, ats), ⟨hn_lt, hlen_ats⟩⟩
    iframe HX Hn HW HJ
    iintro Hn'
    iapply Hcont $$ Hn' %hlen_ats
  ihave HCl := clG_mono hA1 $$ HCl
  icases clG_exists hE $$ HCl with ⟨%g, HCl⟩
  icases clG_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clG_run $$ HCl with HCl
  icases clG_exists hE $$ HCl with ⟨%nm, HCl⟩
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  icases clG_embed.1 $$ HCl with ⟨Hn, HCl⟩
  icases +keep (z.2 S _ _ (cnode_read (D := D))) $$ HS Hc HX Hn with %hpl
  have hc : nm.1.1 ∈ branches := hcov _ nm.2.1
  ihave HCl := clG_embed.2 $$ [Hn HCl]
  · isplitl [Hn]; iexact Hn; iexact HCl
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]; iexact HX; iexact HCl
  have hunpack : iprop(Timed.liftI z.1.2 ∗ (Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) ∗
      ((Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) -∗
        ([∗list] a ∈ nm.1.2.2, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
        RawI.ownCell_at (GF := GF) (nm.1.2.2.map (·.atom)).toFinset (.variant (.adt T (τs.map ι.shapeOf))
          [(nm.1.1, (T_d.ctor nm.1.1).types.map
            (shareIn (declInterpExists ι T_d (T_d.ctor nm.1.1) αs τs
              (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)))))]) z.1.1) ∗
      (Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
        ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
          (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Env.Write Ω π τn Ω' ∧ τn.shape = (Ty.adt T (αs.map LftVar.ofOpt) τs).shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
        Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) z.1.1 -∗
          upd (interp := interpI) (envOwnI GF D (envLoc E) { ι with lft := ρ } Ω')) ∗ J)))) ⊢
      ([∗list] a ∈ nm.1.2.2, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
      RawI.ownCell_at (GF := GF) (nm.1.2.2.map (·.atom)).toFinset (.variant (.adt T (τs.map ι.shapeOf))
        [(nm.1.1, (T_d.ctor nm.1.1).types.map
          (shareIn (declInterpExists ι T_d (T_d.ctor nm.1.1) αs τs
            (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)))))]) z.1.1 ∗
      (Timed.liftI z.1.2 ∗
        Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
          ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
            (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
            Env.Write Ω π τn Ω' ∧ τn.shape = (Ty.adt T (αs.map LftVar.ofOpt) τs).shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
          Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) z.1.1 -∗
            upd (interp := interpI) (envOwnI GF D (envLoc E) { ι with lft := ρ } Ω')) ∗ J) := by
    iintro ⟨HX, Hn, Hcont, HW, HJ⟩
    ihave ⟨Hats, HO⟩ := Hcont $$ Hn
    iframe
  ihave HCl := clG_mono hunpack $$ HCl
  have hfr_n := hfr _ hc
  have hfr_not : ∀ γ ∈ γs nm.1.1, γ ∉ Γ.lifetimes := fun γ hγ hΓm =>
    Finset.notMem_empty γ (hfr_n.2.2 ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩)
  have hlen_γ : (γs nm.1.1).length = nm.1.2.2.length := hfr_n.1.trans nm.2.2.symm
  have hγnd : (γs nm.1.1).Nodup := hfr_n.2.1
  have hγfr : ∀ γ ∈ γs nm.1.1, γ ∉ Γ.live := fun γ hγ hl => hfr_not γ hγ (Finset.mem_union_left _ hl)
  have hP_st : Timed.Stable iprop(Timed.liftI z.1.2 ∗
      Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
        ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
          (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Env.Write Ω π τn Ω' ∧ τn.shape = (Ty.adt T (αs.map LftVar.ofOpt) τs).shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
        Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) z.1.1 -∗
          upd (interp := interpI) (envOwnI GF D (envLoc E) { ι with lft := ρ } Ω')) ∗ J) :=
    Timed.stable_sep Timed.stable_liftI (Timed.stable_sep Timed.stable_hence hAdm.1)
  imod (clG_unfold_cell (g := g) hlen_γ hγnd hγfr hP_st) $$ HCl with ⟨%hk, HCl⟩
  set ρ := updateList ι.lft (γs nm.1.1) nm.1.2.2
  set ι' : Interp CAtom := { ι with lft := ρ }
  have hΓsub : Γ.live ⊆ (Γ.extend (γs nm.1.1) []).live := by
    intro α hα
    rw [(extend_nil_fields Γ (γs nm.1.1)).1]
    exact Finset.mem_union_left _ hα
  have hρ0 : ρ none = ι.lft none := updateList_none (γs nm.1.1) nm.1.2.2
  have hρΩ : ∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α) := by
    intro x υ hm α hα
    have hαΓ : α ∈ Γ.lifetimes := Finset.mem_union_left _ (Ty.lifetimes_of_validLifetimes (hok.1 x υ hm) α hα)
    exact updateList_of_not_mem fun hαγ => hfr_not α hαγ hαΓ
  have hγ_map : ((γs nm.1.1).map some).map ι'.lft = nm.1.2.2 := by
    refine List.ext_getElem (by simp [hlen_γ]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, ι', ρ]
    exact updateList_getElem hlen_γ hγnd (by simpa using h₁)
  have hfields : (T_d.ctor nm.1.1).types.map
      (shareIn (declInterpExists ι T_d (T_d.ctor nm.1.1) αs τs (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)))) =
      ((T_d.ctor nm.1.1).types.map (Ty.subst (σs nm.1.1))).map (shareIn ι') := by
    rw [hσ _ hc]
    have hadt_eq : shareIn ι' (.adt T (αs.map LftVar.ofOpt) τs) =
        shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
      have hv_adt : (Ty.adt T (αs.map LftVar.ofOpt) τs).ValidLifetimes Γ := Inv.envAll_placeProj hok.1 (O.toBC hp)
      exact shareIn_lft_congr_all hρ0 fun α hα =>
        updateList_of_not_mem fun hαγ => hfr_not α hαγ (Finset.mem_union_left _ (Ty.lifetimes_of_validLifetimes hv_adt α hα))
    rw [shareIn_adt', shareIn_adt'] at hadt_eq
    obtain ⟨-, -, hcats, hctys⟩ := Share.nom.inj hadt_eq
    have hats_eq : αs.map ι'.lft ++ ι'.argAtoms τs = αs.map ι.lft ++ ι.argAtoms τs := (List.cons.inj hcats).2
    rw [List.map_map]
    refine List.map_congr_left fun υ hυ => ?_
    rw [← declFieldExists_interp hD hT hlen (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)) hυ]
    rw [← hρ0, ← hats_eq, ← hctys]
    exact (declFieldExists_interp (ι := ι') hD hT hlen (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)) hυ).trans
      (RawI.declInterpExists_eq_subst hD hT hlen hαs_len nm.2.2 hγ_map hυ)
  ihave HCl := clG_lives $$ HCl
  have hfin : iprop(Lives (GF := GF) (C := CI) ι' (Γ.extend (γs nm.1.1) []) ∗
      RawI.ownO g (.variant (.adt T (τs.map ι.shapeOf))
        [(nm.1.1, (T_d.ctor nm.1.1).types.map
          (shareIn (declInterpExists ι T_d (T_d.ctor nm.1.1) αs τs
            (fun i => nm.1.2.2[i.1]'(nm.2.2.symm ▸ i.2)))))]) z.1.1 ∗
      (Timed.liftI z.1.2 ∗
        Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ' : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
          ⌜Γ.live ⊆ Γ₁.live ∧ ρ' none = ι.lft none ∧
            (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ' (some α) = ι.lft (some α)) ∧
            Env.Write Ω π τn Ω' ∧ τn.shape = (Ty.adt T (αs.map LftVar.ofOpt) τs).shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ' } Γ₁ -∗
          Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn { ι with lft := ρ' } τn) z.1.1 -∗
            upd (interp := interpI) (envOwnI GF D (envLoc E) { ι with lft := ρ' } Ω')) ∗ J)) ⊢
      upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι' (Ωs nm.1.1 hc) ∗ J) := by
    iintro ⟨#HL', HO, HX, HW, HJ⟩
    rw [hfields]
    have hcons : shareIn ι' (.cons T nm.1.1 τs ((T_d.ctor nm.1.1).types.map (Ty.subst (σs nm.1.1)))) =
        .variant (.adt T (τs.map ι.shapeOf))
          [(nm.1.1, ((T_d.ctor nm.1.1).types.map (Ty.subst (σs nm.1.1))).map (shareIn ι'))] := by
      rw [shareIn_cons]; rfl
    rw [← hcons]
    ihave HW := (Timed.hence_elim : _ ⊢@{tProp GF CI} _) $$ HW
    ihave HE := HW $$ %(Γ.extend (γs nm.1.1) []) %ρ %_ %(Ωs nm.1.1 hc)
      %⟨hΓsub, hρ0, hρΩ, hw _ hc, by simp [Ty.shape]⟩ HL' HX HO
    imod HE
    imodintro
    iframe
  ihave HCl := clG_mono hfin $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists nm.1.1
  isplitr
  · ipureintro
    obtain ⟨v, hpv, T', τs', vs, rfl⟩ := hpl
    exact ⟨⟨T', τs', vs, _, hpv⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc, ι'
  isplitr
  · ipureintro; exact hk
  rw [hΓ _ hc]
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx' : x ∈ (Ωs nm.1.1 hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc)] at hx'
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx'
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc))) $$ HLf

end BorrowCheck.BL.RulesI

module

public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.BL.Typing.RuleEnvI
public import BorrowCheck.BL.Typing.InvWf
public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Typing.ClockCsqI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: operands on the new stack. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand}

/-- What the literals of PL are, at the value types: a literal is a value of every literal type it has. -/
class LeafLitI (GF : BundledGFunctors) [PLHeapGS GF] (D : DeclCtx) [PLDecls D] [LeafI GF BCK] :
    Prop where
  lit : ∀ (c : BC.Literal.Val) (l : BC.Literal.Ty), c.HasType (.lit l) →
    ⊢ LeafI.interp (GF := GF) PLoc BC.Shape (.lit l : BCK) (PL.Value.lit c)

variable [LeafLitI GF D]

theorem ownVI_lit {c : BC.Literal.Val} {l : BC.Literal.Ty} (h : c.HasType (.lit l)) :
    emp ⊢@{tProp GF CI} RawI.ownVI (GF := GF) (.val (.lit l : BCK)) (PL.Value.lit c) := by
  have hv : emp ⊢@{tProp GF CI} valI (GF := GF) (Share.val (.lit l : BCK)) (PL.Value.lit c) := by
    rw [valI]; exact Timed.liftI_mono (LeafLitI.lit (GF := GF) (D := D) c l h)
  exact (emp_sep.2.trans (sep_mono ((leS_refl (GF := GF) (Loc := PLoc)).trans leS_satV) hv)).trans ownVI_mk

theorem opI_lit {c : BC.Literal.Val} {l : BC.Literal.Ty} {τ : Ty} (h₁ : op = .lit c) (hτ : shareIn ι τ = .val (.lit l : BCK))
    (h : c.HasType (.lit l)) : ∀ (E : PL.Env) (σ : Subst) (F : Iface) (J : tProp GF CI) (S : PL.State),
    stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> ∃ v, ⌜PL.EvalOp D S (op.subst σ) v⌝ ∗ stateInterp D S ∗ curEnv E ∗
        ClG ι F Γ iprop(RawI.ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω ∗ J) := by
  subst h₁
  intro E σ F J S
  rw [hτ]
  iintro ⟨HS, Hc, HCl⟩
  ihave HCl := clG_mono (emp_sep.2.trans (sep_mono_left (ownVI_lit (D := D) h))) $$ HCl
  imodintro
  iexists PL.Value.lit c
  isplitr
  · ipureintro; exact .literal (by simp [Operand.subst]) rfl
  iframe

/-- Op-Literal. -/
theorem opI_literal {τ_lit : Ty} {lit : BC.Literal.Val} (h₁ : op = .lit lit) (h₂ : τ_lit = lit.toType) :
    SemOpI GF D Δ Γ Ω op τ_lit Ω := by
  subst h₂
  intro E σ ι F J _ _ _ S
  exact opI_lit (ι := ι) h₁ rfl (.inl rfl) E σ F J S

/-- Op-Literal-Value. -/
theorem opI_literalValue {τ : Ty} {lit : BC.Literal.Val} (h₁ : op = .lit lit) (h₂ : τ = .lit (.val lit)) :
    SemOpI GF D Δ Γ Ω op τ Ω := by
  subst h₂
  intro E σ ι F J _ _ _ S
  exact opI_lit (ι := ι) h₁ rfl (.inr rfl) E σ F J S

omit [LeafLitI GF D] in
/-- The values of a list of operands: fresh values of the shares of their types. -/
abbrev ownVsI (σs : List (Share CAtom BCK BC.Shape)) (vs : List PL.Value) : tProp GF CI :=
  RawI.ownVsI (GF := GF) σs vs

omit [LeafLitI GF D] in
theorem ownVsI_nil : emp ⊢ ownVsI (GF := GF) [] [] := by
  have hv : (iprop(emp) : tProp GF CI) ⊢ valsI (GF := GF) ([] : List (Share CAtom BCK BC.Shape))
      ([] : List PL.Value) := by rw [valsI]
  refine (emp_sep.2.trans (sep_mono ?_ hv)).trans (RawI.ownVsI_mk (ρs := []))
  exact BigSepL2.bigSepL2_nil.2

omit [LeafLitI GF D] in
theorem ownVsI_cons {σ : Share CAtom BCK BC.Shape} {σs : List (Share CAtom BCK BC.Shape)}
    {v : PL.Value} {vs : List PL.Value} :
    RawI.ownVI (GF := GF) σ v ∗ ownVsI (GF := GF) σs vs ⊢ ownVsI (GF := GF) (σ :: σs) (v :: vs) := by
  unfold ownVsI RawI.ownVsI RawI.ownVI
  iintro ⟨⟨%σ', Hl, Hv⟩, ⟨%σs', Hls, Hvs⟩⟩
  iexists σ' :: σs'
  isplitl [Hl Hls]
  · iapply (BigSepL2.bigSepL2_cons (Φ := fun _ ρ τ => SatV (GF := GF) (Loc := PLoc) ρ τ)).2
    isplitl [Hl] <;> iassumption
  · rw [valsI]; isplitl [Hv] <;> iassumption

omit [LeafLitI GF D] in
theorem ownVsI_tuple {σs : List (Share CAtom BCK BC.Shape)} {vs : List PL.Value} :
    ownVsI (GF := GF) σs vs ⊢ RawI.ownVI (GF := GF) (.tuple σs) (PL.Value.tuple vs) := by
  unfold ownVsI RawI.ownVsI RawI.ownVI
  iintro ⟨%σs', Hl, Hv⟩
  iexists .tuple σs'
  isplitl [Hl]
  · iapply (satV_tuple (GF := GF) (Loc := PLoc) (σs := σs') (τs := σs)); iexact Hl
  · rw [valI]
    iexists vs
    isplit
    · ipureintro; rfl
    · iexact Hv

private theorem names_of_eval {Ω₀ Ω₁ : Env} {o : Operand} {τ : Ty} {E : PL.Env} (h : EvalOp D Δ Γ Ω₀ o τ Ω₁)
    (hn : ∀ x τ, (x, τ) ∈ Ω₀.bindings → (E.lookup x).isSome) : ∀ x τ, (x, τ) ∈ Ω₁.bindings → (E.lookup x).isSome :=
  fun x τ hx => by
    have : x ∈ Ω₁.bindings.map Prod.fst := List.mem_map.mpr ⟨(x, τ), hx, rfl⟩
    rw [Inv.evalOp_names h] at this
    obtain ⟨⟨y, τ'⟩, hy, rfl⟩ := List.mem_map.mp this
    exact hn y τ' hy

omit [LeafLitI GF D] in
/-- Operands evaluated one after another, in one state of PL: their values, owned at the shares of their types. -/
theorem opsI_chain : ∀ {ops : List Operand} {τs : List Ty} {Ωs : List Env} (_hτ : τs.length = ops.length)
    (hΩ : Ωs.length = ops.length + 1),
    (∀ i (hi : i < ops.length), EvalOp D Δ Γ (Ωs[i]'(by omega)) ops[i] (τs[i]'(by omega)) (Ωs[i + 1]'(by omega))) →
    (∀ i (hi : i < ops.length), SemOpI GF D Δ Γ (Ωs[i]'(by omega)) ops[i] (τs[i]'(by omega)) (Ωs[i + 1]'(by omega))) →
    ∀ (E : PL.Env) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
    AgreeI D Δ ι σ F → EnvInv D Δ Γ (Ωs[0]'(by omega)) →
    (∀ x τ, (x, τ) ∈ (Ωs[0]'(by omega)).bindings → (E.lookup x).isSome) →
    ∀ S : PL.State, stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs[0]'(by omega)) ∗ J) ⊢
      |==> ∃ vs : List PL.Value, ⌜List.Forall₂ (PL.EvalOp D S) (ops.map (Operand.subst σ)) vs⌝ ∗
        stateInterp D S ∗ curEnv E ∗
        ClG ι F Γ iprop(ownVsI (GF := GF) (τs.map (shareIn ι)) vs ∗
          envOwnI GF D (envLoc E) ι (Ωs[ops.length]'(by omega)) ∗ J)
  | [], [], [Ω₀], _, _, _, _, E, σ, ι, F, J, _, _, _, S => by
    simp only [List.map_nil, List.length_nil]
    iintro ⟨HS, Hc, HCl⟩
    imodintro
    iexists []
    isplitr
    · ipureintro; exact .nil
    iframe HS Hc
    iapply (clG_mono (emp_sep.2.trans (sep_mono_left ownVsI_nil)))
    iexact HCl
  | o :: ops, τ :: τs, Ω₀ :: Ω₁ :: Ωs, hτ, hΩ, hev, hsem, E, σ, ι, F, J, hA, hok, hn, S => by
    have h0 : EvalOp D Δ Γ Ω₀ o τ Ω₁ := hev 0 (by simp)
    have h0s : SemOpI GF D Δ Γ Ω₀ o τ Ω₁ := hsem 0 (by simp)
    have hok' : EnvInv D Δ Γ Ω₀ := hok
    have hn' : ∀ x τ, (x, τ) ∈ Ω₀.bindings → (E.lookup x).isSome := hn
    have hIH := fun v : PL.Value => opsI_chain (ops := ops) (τs := τs) (Ωs := Ω₁ :: Ωs) (by simpa using hτ)
      (by simpa using hΩ) (fun i hi => hev (i + 1) (by simpa using hi)) (fun i hi => hsem (i + 1) (by simpa using hi))
      E σ ι F iprop(RawI.ownVI (GF := GF) (shareIn ι τ) v ∗ J) hA ⟨(Inv.evalOp_valid h0 hok'.1).1, (Inv.evalOp_formed h0 hok'.2.1).1, Inv.evalOp_wf PLDecls.wf h0 hok'.2.2⟩
      (names_of_eval h0 hn') S
    simp only [List.getElem_cons_zero] at hIH
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.length_cons]
    iintro ⟨HS, Hc, HCl⟩
    imod (h0s E σ ι F J hA hok' hn' S) $$ [HS Hc HCl] with ⟨%v, %hv, HS, Hc, HCl⟩
    · iframe
    ihave HCl := clG_mono sep_left_comm.1 $$ HCl
    imod (hIH v) $$ [HS Hc HCl] with ⟨%vs, %hvs, HS, Hc, HCl⟩
    · iframe HS Hc; iexact HCl
    imodintro
    iexists v :: vs
    isplitr
    · ipureintro; exact .cons hv hvs
    iframe HS Hc
    have hk : iprop(ownVsI (GF := GF) (τs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι ((Ω₁ :: Ωs)[ops.length]'(by simp at hΩ ⊢; omega)) ∗
        (RawI.ownVI (GF := GF) (shareIn ι τ) v ∗ J)) ⊢ iprop(ownVsI (GF := GF) (shareIn ι τ :: τs.map (shareIn ι)) (v :: vs) ∗
        envOwnI GF D (envLoc E) ι ((Ω₁ :: Ωs)[ops.length]'(by simp at hΩ ⊢; omega)) ∗ J) := by
      iintro ⟨Hvs, Henv, Hv, HJ⟩
      isplitl [Hvs Hv]
      · iapply ownVsI_cons; iframe
      · isplitl [Henv]
        · iexact Henv
        · iexact HJ
    iapply (clG_mono hk)
    iexact HCl

omit [LeafLitI GF D] in
/-- Op-Tuple. -/
theorem opI_tuple {τ : Ty} {Ω' : Env} {n : Nat} {ops : List Operand} {τs : List Ty} {Ωs : List Env}
    (h₁ : op = .tuple ops) (h₂ : τ = .tuple τs) (hops : ops.length = n) (hτs : τs.length = n)
    (hΩs : Ωs.length = n + 1) (h0 : Ωs[0] = Ω) (hn : Ωs[n] = Ω')
    (hev : ∀ i (hi : i < n), EvalOp D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1])
    (hsem : ∀ i (hi : i < n), SemOpI GF D Δ Γ Ωs[i] ops[i] τs[i] Ωs[i + 1]) : SemOpI GF D Δ Γ Ω op τ Ω' := by
  subst h₁ h₂ hops h0 hn
  intro E σ ι F J hA hok hnm S
  iintro H
  imod (opsI_chain (GF := GF) hτs hΩs hev hsem E σ ι F J hA hok hnm S) $$ H with ⟨%vs, %hvs, HS, Hc, HCl⟩
  imodintro
  iexists PL.Value.tuple vs
  isplitr
  · ipureintro
    have hl := hvs.length_eq
    simp only [List.length_map] at hl
    refine .tuple (ops := ops.map (Operand.subst σ)) (vs := vs) (m := ops.length) (by simp [Operand.subst]) rfl
      (by simp) (by simp [hl]) fun i hi => ?_
    have k := (List.forall₂_iff_get.1 hvs).2 i (by simpa using hi) (by omega)
    simpa using k
  iframe HS Hc
  rw [shareIn_tuple]
  iapply (clG_mono (sep_mono_left ownVsI_tuple))
  iexact HCl

/-- What a move leaves, under any guard: the cell, empty of type. -/
theorem moved_emptyO {g : Option ℚ} {τ : Share CAtom BCK BC.Shape} {ℓ : PLoc} {v : PL.Value} :
    Timed.liftI (Mem.pt (GF := GF) ℓ v) ∗ RawI.ownVI (GF := GF) τ v ⊢@{tProp GF CI}
      RawI.ownO g (.empty τ.layout) ℓ ∗ RawI.ownVI (GF := GF) τ v := by
  iintro ⟨Hp, HV⟩
  ihave %h := RawI.ownVI_fits (GF := GF) (τ := τ) (v := v) $$ HV
  have hc : Timed.liftI (Mem.pt (GF := GF) ℓ v) ⊢@{tProp GF CI} RawI.ownO g (.empty τ.layout) ℓ := by
    refine Entails.trans ?_ ((emp_sep.2.trans (sep_mono_left (IslandsI.leF_refl (GF := GF)
      (c := ((Share.empty τ.layout : Share CAtom BCK BC.Shape), ℓ))))).trans
      (RawI.ownO_cell (GF := GF) (g := g) (σ := .empty τ.layout) (τ := .empty τ.layout) (ℓ := ℓ) (.empty _)))
    rw [RawI.rawI]
    exact Timed.liftI_mono ((sep_emp.2.trans (sep_mono_right (pure_intro h))).trans
      (exists_intro (Ψ := fun v' => iprop(Mem.pt (GF := GF) ℓ v' ∗ ⌜Mem.Fits (GF := GF) (Loc := PLoc) v' τ.layout⌝)) v))
  iframe HV
  iapply hc
  iexact Hp

/-- Op-Move, given the boxes of the environment solid at the end (the side condition of `derefBox`). -/
theorem opI_move [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (O : PlaceOracle GF D) (ms : MoveSound D) (hE : ClExists GF CI interpI)
    {τ : Ty} {Ω' : Env} {p : Place} {π : Path}
    (h₁ : op = .move p) (hp : O.ok Γ Ω p .mut τ π) (hm : τ.Moveable D Δ)
    (hw : Env.Write Ω π (.bot τ) Ω') :
    SemOpI GF D Δ Γ Ω op τ Ω' := by
  subst h₁
  intro E σ ι F J hA hok hn S
  have hb : (shareIn ι (.bot τ)) = .empty (shareIn ι τ).layout := by rw [shareIn_bot, layout_shareIn]
  iintro ⟨HS, Hc, HCl⟩
  imod (env_focusI (J := J) O hp hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_complete ms hA hm $$ HCl
  imod clG_updEOut2 hE (X := {q : PLoc × IProp GF // ∀ S v, ⊢ stateInterp D S -∗ curEnv E -∗ q.2 -∗
      PL.Logic.pointsTo q.1.kind q.1.path v -∗ ⌜PL.Place D S p v q.1.path⌝} × Option ℚ × PL.Value)
      (R₁ := fun x => x.1.1.2) (R₂ := fun x => Mem.pt x.1.1.1 x.2.2) (Q := fun x => iprop(RawI.ownVI (GF := GF) (shareIn ι τ) x.2.2 ∗
        (Timed.liftI x.1.1.2 -∗ RawI.ownO x.2.1 (shareIn ι (.bot τ)) x.1.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J))
      ?_ $$ HCl with ⟨%x, HX, Hp, HCl⟩
  · iintro ⟨#HC, ⟨%ℓ', %X, %g, %hX, HX, HO, HB⟩, HJ⟩
    ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (τ := shareIn ι τ) (ℓ := ℓ') $$ HO
    imod RawI.move (GF := GF) (τ := shareIn ι τ) (ℓ := ℓ') $$ [HO] with ⟨%v, Hp, HV⟩
    · isplitl []; iexact HC; iexact HO
    imodintro
    iexists ⟨⟨(ℓ', X), hX⟩, g, v⟩
    iframe HX Hp HV HJ
    iintro HX HN
    iapply HB $$ %(.bot τ) %Ω' %⟨hw, by simp [Interp.layoutOf, Interp.shapeOf, Ty.shape],
      by simp [Ty.shape]⟩ HX HN
  obtain ⟨z, g, v⟩ := x
  imod spt_pointsTo (D := D) v z.1.1.path $$ [HS Hp] with ⟨HS, Hp⟩
  · iframe
  icases +keep (z.2 S v) $$ HS Hc HX Hp with %hpl
  imod pointsTo_spt (D := D) v z.1.1.path $$ [HS Hp] with ⟨HS, Hp⟩
  · iframe
  imod clG_updIn2 (Q := iprop(RawI.ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J)) ?_
    $$ HX Hp HCl with HCl
  · iintro ⟨HX, Hp, HV, HB, HJ⟩
    ihave ⟨HE, HV⟩ := moved_emptyO (GF := GF) (D := D) (g := g) (τ := shareIn ι τ) (ℓ := z.1.1) (v := v) $$ [Hp HV]
    · iframe Hp HV
    rw [hb]
    imod HB $$ HX HE with HB
    imodintro
    iframe HV HB HJ
  imodintro
  iexists v
  isplitr
  · ipureintro; exact .move (by simp [Operand.subst]) hpl
  iframe HS Hc HCl

end BorrowCheck.BL.RulesI

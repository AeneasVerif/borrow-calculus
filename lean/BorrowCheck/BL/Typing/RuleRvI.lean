module

public import BorrowCheck.BL.Typing.RuleAssignI
public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Sem.ValueLitI
public import BorrowCheck.PL.Proofs.Determinism.Rvalue

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the rvalue fields, each from its operands' meanings and the tail `assign_tail`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp curEnv)
open Iris Iris.BI

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] in
/-- The class `LeafValI`, unfolded. -/
abbrev LeafLit : Prop := ∀ (k : BC.Literal.Ty) (v : PL.Value),
  LeafI.interp (GF := GF) PLoc BC.Shape (.lit k : BCK) v ⊣⊢ ⌜∃ c : BC.Literal.Val, v = .lit c ∧ c.HasType (.lit k)⌝

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

local notation "T" => tProp GF CI

theorem lit_int_inv {c : Literal.Val} {τ : IntTy} (h : c.HasType (.lit (.int τ))) : ∃ n, c = .int τ n := by
  rcases h with h | h
  · cases c with
    | bool _ => simp [Literal.Val.toType, Literal.Val.ty] at h
    | int τ' n =>
      simp only [Literal.Val.toType, Literal.Val.ty, Ty.lit.injEq, Literal.Ty.int.injEq] at h
      subst h; exact ⟨n, rfl⟩
  · simp at h

theorem lit_bool_inv {c : Literal.Val} (h : c.HasType (.lit .bool)) : ∃ b, c = .bool b := by
  rcases h with h | h
  · cases c with
    | bool b => exact ⟨b, rfl⟩
    | int _ _ => simp [Literal.Val.toType, Literal.Val.ty] at h
  · simp at h

/-- A value of a literal type is a literal of that type, and holds nothing. -/
theorem ownV_lit (hL : LeafLit GF D) {ι : Interp CAtom} {k : Literal.Ty} {v : PL.Value} :
    ownVI (GF := GF) (shareIn ι (.lit k)) v ⊢@{T} Timed.liftI iprop(⌜∃ c : Literal.Val, v = .lit c ∧ c.HasType (.lit k)⌝) := by
  refine (ownVI_val_elim (GF := GF) (Loc := PLoc) (k := (.lit k : BCK)) (v := v)).trans (exists_elim fun k' =>
    pure_elim_left fun ⟨w, hk⟩ => ?_)
  cases k' with
  | fn _ | item _ _ | ty _ | args _ => exact hk.elim
  | lit k' =>
  refine Timed.liftI_mono ((hL k' v).1.trans (pure_mono fun ⟨c, hv, hc⟩ => ⟨c, hv, ?_⟩))
  rcases (hk : k' = k ∨ ∃ c' : Literal.Val, k' = .val c' ∧ k = c'.ty) with rfl | ⟨c', rfl, rfl⟩
  · exact hc
  · obtain rfl := hasType_of_le hc
    exact .inl rfl

/-- A literal of a literal type makes a value of it. -/
theorem ownV_lit_intro (hL : LeafLit GF D) {ι : Interp CAtom} {k : Literal.Ty} {c : Literal.Val}
    (hc : c.HasType (.lit k)) : (emp : T) ⊢ ownVI (GF := GF) (shareIn ι (.lit k)) (.lit c) :=
  (Timed.liftI_mono ((pure_intro ⟨c, rfl, hc⟩).trans (hL k (.lit c)).2) :
    Timed.liftI (emp : IProp GF) ⊢@{T} _).trans (ownVI_val_intro (GF := GF) (Loc := PLoc))

/-- Take a literal operand out of the clock. -/
theorem clG_lit (hL : LeafLit GF D) {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {k : Literal.Ty} {v : PL.Value}
    {R : T} : ClG ι F Γ iprop(ownVI (GF := GF) (shareIn ι (.lit k)) v ∗ R) ⊢
      ⌜∃ c : Literal.Val, v = .lit c ∧ c.HasType (.lit k)⌝ ∗ ClG ι F Γ R :=
  (clG_mono (sep_mono_left (ownV_lit hL))).trans clG_embed.mp

theorem names_sub {Ω Ω' : Env} {E : PL.Env} (he : Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst)
    (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome) : ∀ x τ, (x, τ) ∈ Ω'.bindings → (E.lookup x).isSome :=
  fun x τ' hx => by
    have : x ∈ Ω.bindings.map Prod.fst := he ▸ List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨y, τ⟩, hy, rfl⟩ := List.mem_map.1 this
    exact hn _ τ hy

/-- An operand is an rvalue. -/
theorem semRvV_op {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env}
    (h : SemOpI GF D Δ Γ Ω op τ Ω') : SemRvVI GF D Δ Γ Ω (.op op) τ Ω' := by
  intro E σ ι F J hA hok hn S
  iintro H
  imod h E σ ι F J hA hok hn S $$ H with ⟨%v, %hv, HS, Hcur, Hcl⟩
  have h0 : PL.EvalRv D S ((Rvalue.op op).subst σ) v S := .operand rfl hv rfl
  imodintro
  isplitr
  · ipureintro; exact .inr ⟨v, S, h0⟩
  · iintro %v' %S₁ %hv'
    obtain ⟨rfl, rfl⟩ := PL.EvalRv.deterministic (fun _ h => by cases h) h0 hv'
    imodintro; iframe

/-- One literal operand, an operator that never aborts. -/
theorem semRvV_un (hL : LeafLit GF D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ : Env} {op : Operand} {rv : Rvalue}
    {k₁ kr : Literal.Ty} (h₁ : SemOpI GF D Δ Γ Ω op (.lit k₁) Ω₁)
    (hpl : ∀ σ S c₁, c₁.HasType (.lit k₁) → PL.EvalOp D S (op.subst σ) (.lit c₁) →
      ∃ c, c.HasType (.lit kr) ∧ PL.EvalRv D S (rv.subst σ) (.lit c) S)
    (hnn : ∀ σ op', rv.subst σ ≠ .new op') : SemRvVI GF D Δ Γ Ω rv (.lit kr) Ω₁ := by
  intro E σ ι F J hA hok hn S
  iintro H
  imod h₁ E σ ι F J hA hok hn S $$ H with ⟨%v₁, %hv₁, HS, Hcur, Hcl⟩
  icases clG_lit hL $$ Hcl with ⟨%hc₁, Hcl⟩
  obtain ⟨c₁, rfl, hc₁⟩ := hc₁
  obtain ⟨c, hc, h0⟩ := hpl σ S c₁ hc₁ hv₁
  imodintro
  isplitr
  · ipureintro; exact .inr ⟨_, _, h0⟩
  · iintro %v %S₁ %hv
    obtain ⟨rfl, rfl⟩ := PL.EvalRv.deterministic (hnn σ) h0 hv
    imodintro
    iframe HS Hcur
    iapply (clG_mono (P := iprop(envOwnI GF D (envLoc E) ι Ω₁ ∗ J))
      (emp_sep.2.trans (sep_mono_left (ownV_lit_intro hL hc))))
    iexact Hcl

/-- Two literal operands, an operator that may abort only by `EvalRvAbort`. -/
theorem semRvV_bin (hL : LeafLit GF D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {op₁ op₂ : Operand}
    {rv : Rvalue} {k₁ k₂ kr : Literal.Ty} (he₁ : EvalOp D Δ Γ Ω op₁ (.lit k₁) Ω₁)
    (h₁ : SemOpI GF D Δ Γ Ω op₁ (.lit k₁) Ω₁) (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (.lit k₂) Ω₂)
    (hpl : ∀ σ S c₁ c₂, c₁.HasType (.lit k₁) → c₂.HasType (.lit k₂) → PL.EvalOp D S (op₁.subst σ) (.lit c₁) →
      PL.EvalOp D S (op₂.subst σ) (.lit c₂) →
      (PL.EvalRvAbort D S (rv.subst σ) ∨ ∃ v S₁, PL.EvalRv D S (rv.subst σ) v S₁) ∧
      ∀ v S₁, PL.EvalRv D S (rv.subst σ) v S₁ → S₁ = S ∧ ∃ c, v = .lit c ∧ c.HasType (.lit kr)) :
    SemRvVI GF D Δ Γ Ω rv (.lit kr) Ω₂ := by
  intro E σ ι F J hA hok hn S
  have hok₁ : EnvInv D Δ Γ Ω₁ := ⟨(Inv.evalOp_valid he₁ hok.1).1, (Inv.evalOp_formed he₁ hok.2.1).1, Inv.evalOp_wf PLDecls.wf he₁ hok.2.2⟩
  have hn₁ := names_sub (Inv.evalOp_names he₁) hn
  iintro H
  imod h₁ E σ ι F J hA hok hn S $$ H with ⟨%v₁, %hv₁, HS, Hcur, Hcl⟩
  icases clG_lit hL $$ Hcl with ⟨%hc₁, Hcl⟩
  imod h₂ E σ ι F J hA hok₁ hn₁ S $$ [HS Hcur Hcl] with ⟨%v₂, %hv₂, HS, Hcur, Hcl⟩
  · iframe
  icases clG_lit hL $$ Hcl with ⟨%hc₂, Hcl⟩
  obtain ⟨c₁, rfl, hc₁⟩ := hc₁
  obtain ⟨c₂, rfl, hc₂⟩ := hc₂
  have hP := hpl σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂
  imodintro
  isplitr
  · ipureintro; exact hP.1
  · iintro %v %S₁ %hv
    obtain ⟨rfl, c, rfl, hc⟩ := hP.2 v S₁ hv
    imodintro
    iframe HS Hcur
    iapply (clG_mono (P := iprop(envOwnI GF D (envLoc E) ι Ω₂ ∗ J))
      (emp_sep.2.trans (sep_mono_left (ownV_lit_intro hL hc))))
    iexact Hcl

/-- Two literal operands, an operator that never aborts. -/
theorem semRvV_bin' (hL : LeafLit GF D) {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {op₁ op₂ : Operand}
    {rv : Rvalue} {k₁ k₂ kr : Literal.Ty} (he₁ : EvalOp D Δ Γ Ω op₁ (.lit k₁) Ω₁)
    (h₁ : SemOpI GF D Δ Γ Ω op₁ (.lit k₁) Ω₁) (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (.lit k₂) Ω₂)
    (hpl : ∀ σ S c₁ c₂, c₁.HasType (.lit k₁) → c₂.HasType (.lit k₂) → PL.EvalOp D S (op₁.subst σ) (.lit c₁) →
      PL.EvalOp D S (op₂.subst σ) (.lit c₂) → ∃ c, c.HasType (.lit kr) ∧ PL.EvalRv D S (rv.subst σ) (.lit c) S)
    (hnn : ∀ σ op', rv.subst σ ≠ .new op') : SemRvVI GF D Δ Γ Ω rv (.lit kr) Ω₂ :=
  semRvV_bin hL he₁ h₁ h₂ fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ =>
    let ⟨c, hc, h0⟩ := hpl σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂
    ⟨.inr ⟨_, _, h0⟩, fun _ _ hv => let ⟨e₁, e₂⟩ := PL.EvalRv.deterministic (hnn σ) h0 hv; ⟨e₂, c, e₁, hc⟩⟩

theorem hasType_of_ty {c : Literal.Val} {k : Literal.Ty} (h : c.ty = k) : c.HasType (.lit k) :=
  .inl (by rw [Literal.Val.toType, h])

theorem leafLit [LeafValI GF D] : LeafLit GF D := LeafValI.lit

/-- A literal is a value: the operand rules' class, from the rules' class. -/
instance leafLitI_of_val [LeafValI GF D] : LeafLitI GF D :=
  ⟨fun c l h => (pure_intro ⟨c, rfl, h⟩).trans (LeafValI.lit (GF := GF) (D := D) l (.lit c)).2⟩

/-- A fresh heap block holding a value of `τ` makes a value of `box τ`. -/
theorem new_ownV {ι : Interp CAtom} {τ τ_op : Ty} {b : PL.BlockId} {v : PL.Value}
    (hv : Fits D v (ι.layoutOf τ)) (hl : v.HasLayout D τ_op) :
    Timed.liftI iprop(Mem.pt (GF := GF) (⟨.tracked, ⟨b, []⟩⟩ : PLoc) v ∗ PL.Logic.blockLayout b τ_op ∗
      PL.Logic.allocTok b) ∗ ownVI (GF := GF) (shareIn ι τ) v ⊢@{T} ownVI (GF := GF) (shareIn ι (.box τ)) (.ptr ⟨b, []⟩ (.box τ_op)) := by
  obtain ⟨τ₁, ⟨τ₀, h0, hc⟩, hw, hL⟩ := hv
  obtain rfl : τ₀ = τ_op := Option.some.inj (h0.symm.trans hl)
  have hwf := Compat.wf_bwd hc PLDecls.wf hw
  have hlay : layoutOf τ₀ = ι.layoutOf τ := (layoutOf_eq_of_compat hc).trans hL
  have hsh : τ₀.shape = ι.shapeOf τ := Layout.ofShape_injective hlay
  have hF : Fits D (.ptr ⟨b, []⟩ (.box τ₀)) (.ptr (.box (ι.shapeOf τ)) (ι.layoutOf τ)) := by
    have e : layoutOf (.box τ₀) = .ptr (.box (ι.shapeOf τ)) (ι.layoutOf τ) := by
      rw [← hlay, ← hsh]; simp [layoutOf, Ty.shape, Layout.ofShape]
    exact e ▸ fits_of_hasLayout (by simp [PL.Value.HasLayout, PL.Value.layout]) (.box rfl hwf)
  have hP : PL.Logic.blockLayout b τ₀ ⊢@{IProp GF} iprop(⌜Mem.IsPtr (GF := GF) (Loc := PLoc)
      (PL.Value.ptr ⟨b, []⟩ (.box τ₀)) (.box (ι.shapeOf τ)) (⟨.tracked, ⟨b, []⟩⟩ : PLoc) (shareIn ι τ).layout⌝ ∗
      Mem.laid (GF := GF) (⟨.tracked, ⟨b, []⟩⟩ : PLoc) (shareIn ι τ).layout) := by
    rw [layout_shareIn, plMem_laid]
    iintro #Hb
    isplitr
    · ipureintro; exact ⟨.box τ₀, τ₀, rfl, hF, .inr (.inr (.inr .refl)), hwf, hlay, fun _ _ => ⟨rfl, rfl⟩⟩
    · iexists τ₀; isplitl []; iexact Hb
      ipureintro; rw [← hlay]; exact .nil
  have hT : PL.Logic.allocTok (GF := GF) b ⊢@{IProp GF} Mem.blk (GF := GF) (⟨.tracked, ⟨b, []⟩⟩ : PLoc) :=
    emp_sep.2.trans (sep_mono_left (pure_intro (PROP := IProp GF)
      (⟨rfl, rfl⟩ : PL.Logic.CellKind.tracked = PL.Logic.CellKind.tracked ∧ ([] : List PL.PathElem) = [])))
  rw [shareIn_box]
  iintro ⟨HL, HV⟩
  ihave ⟨Hp, HL⟩ := ((Timed.liftI_sep : Timed.liftI iprop(Mem.pt (GF := GF) (⟨.tracked, ⟨b, []⟩⟩ : PLoc) v ∗
    (PL.Logic.blockLayout b τ₀ ∗ PL.Logic.allocTok b)) ⊣⊢@{T} _).mp) $$ HL
  ihave ⟨Hb, Ht⟩ := ((Timed.liftI_sep : Timed.liftI iprop(PL.Logic.blockLayout b τ₀ ∗ PL.Logic.allocTok (GF := GF) b)
    ⊣⊢@{T} _).mp) $$ HL
  iapply (ptr_val_intro (GF := GF) (τ := shareIn ι τ) (b := .box (ι.shapeOf τ))
    (ℓ' := (⟨.tracked, ⟨b, []⟩⟩ : PLoc)) (over_shareIn ι τ).pinOf)
  isplitl [Hb]
  · iapply (Timed.liftI_mono hP : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact Hb
  isplitl [Ht]
  · unfold boxTok; rw [ite_eq_right (by simp [Leaf.isRef])]
    iapply (Timed.liftI_mono hT : Timed.liftI _ ⊢@{T} Timed.liftI _); iexact Ht
  · iapply (ownP_false (GF := GF) (Loc := PLoc) (K := BCK) (τ := shareIn ι τ))
    iapply (own_put (GF := GF) (τ := shareIn ι τ) (ℓ := (⟨.tracked, ⟨b, []⟩⟩ : PLoc)) (v := v))
    isplitl [Hp]; iexact Hp; iexact HV

/-- `Rv-New`: the operand's value goes into a fresh heap block. -/
theorem semRvV_new {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env}
    (h : SemOpI GF D Δ Γ Ω op τ Ω') : SemRvVI GF D Δ Γ Ω (.new op) (.box τ) Ω' := by
  intro E σ ι F J hA hok hn S
  iintro H
  imod h E σ ι F J hA hok hn S $$ H with ⟨%v, %hv, HS, Hcur, Hcl⟩
  icases clG_pure (P := iprop(ownVI (GF := GF) (shareIn ι τ) v ∗ envOwnI GF D (envLoc E) ι Ω' ∗ J))
    ((sep_mono_left (ownVI_fits (GF := GF) (Loc := PLoc))).trans sep_elim_left) $$ Hcl with ⟨%hfv, Hcl⟩
  icases +keep (PL.Logic.stateInterp_laid (D := D) (S := S)) $$ HS with %hS
  have hfv' : Fits D v (ι.layoutOf τ) := layout_shareIn ι τ ▸ hfv
  obtain ⟨τ₁, ⟨τ₀, h0, hc⟩, hw, -⟩ := id hfv'
  have hwf := Compat.wf_bwd hc PLDecls.wf hw
  imodintro
  isplitr
  · ipureintro
    obtain ⟨b, hb⟩ := PL.Logic.exists_fresh_block S
    exact .inr ⟨_, _, .new rfl hv hb rfl h0 rfl rfl rfl⟩
  · iintro %v_rv %S₁ %hev
    cases hev with
    | @new op' v_op b' π' τ' τ_op' hrv hev' hfresh hπ hlay hτ hS₁ hvr =>
      simp only [Rvalue.subst, Rvalue.new.injEq] at hrv
      subst hrv
      obtain rfl := PL.EvalOp.deterministic hv _ hev'
      obtain rfl : τ₀ = τ_op' := Option.some.inj (h0.symm.trans hlay)
      subst hπ hτ hS₁ hvr
      imod PL.Logic.pointsTo_alloc_tracked (D := D) hfresh hlay hwf (hS.evalOp hv) $$ HS with ⟨HS, Hpt, Hl, Htk⟩
      imod pointsTo_spt (D := D) v _ $$ [HS Hpt] with ⟨HS, Hpt⟩
      · iframe
      imodintro
      iframe HS Hcur
      ihave Hcl := (clG_embed (R := iprop(Mem.pt (GF := GF) (⟨.tracked, ⟨b', []⟩⟩ : PLoc) v ∗
        PL.Logic.blockLayout b' τ₀ ∗ PL.Logic.allocTok b'))).mpr $$ [Hpt Hl Htk Hcl]
      · isplitl [Hpt Hl Htk]
        · iframe
        · iexact Hcl
      iapply (clG_mono (P := iprop(Timed.liftI iprop(Mem.pt (GF := GF) (⟨.tracked, ⟨b', []⟩⟩ : PLoc) v ∗
          PL.Logic.blockLayout b' τ₀ ∗ PL.Logic.allocTok b') ∗ (ownVI (GF := GF) (shareIn ι τ) v ∗
            envOwnI GF D (envLoc E) ι Ω' ∗ J)))
        (Q := iprop(ownVI (GF := GF) (shareIn ι (.box τ)) (.ptr ⟨b', []⟩ (.box τ₀)) ∗
          envOwnI GF D (envLoc E) ι Ω' ∗ J))
        (by
          iintro ⟨HR, HV, HE⟩
          iframe HE
          iapply (new_ownV (GF := GF) (D := D) hfv' hlay)
          isplitl [HR] <;> iassumption))
      iexact Hcl
    | _ => simp_all [Rvalue.subst]

section Fields

variable (hD : D.WellFormed) (hX : ClExists GF CI interpI) (ts : TypeSound D)
include hX ts

theorem rv_op [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand}
    (e : rv = .op op) (hop : EvalOp D Δ Γ Ω op τ Ω') (h : SemOpI GF D Δ Γ Ω op τ Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e; exact assign_tail hD hX ts (.op rfl hop) (semRvV_op h)

variable [LeafValI GF D]

theorem rv_boolNot [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand}
    (e : rv = .unOp .not op) (hop : EvalOp D Δ Γ Ω op (Ty.lit .bool) Ω') (eτ : τ = Ty.lit .bool)
    (h : SemOpI GF D Δ Γ Ω op (Ty.lit .bool) Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  refine assign_tail hD hX ts (.boolNot rfl hop rfl) (semRvV_un leafLit h (fun σ S c₁ hc₁ hv₁ => ?_) fun _ _ h => by cases h)
  obtain ⟨b, rfl⟩ := lit_bool_inv hc₁
  exact ⟨_, .inl rfl, .boolNot rfl hv₁ rfl rfl⟩

theorem rv_intNot [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand}
    {τ_int : IntTy} (e : rv = .unOp .not op) (hop : EvalOp D Δ Γ Ω op (Ty.lit (.int τ_int)) Ω')
    (eτ : τ = Ty.lit (.int τ_int)) (h : SemOpI GF D Δ Γ Ω op (Ty.lit (.int τ_int)) Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  refine assign_tail hD hX ts (.intNot rfl hop rfl) (semRvV_un leafLit h (fun σ S c₁ hc₁ hv₁ => ?_) fun _ _ h => by cases h)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  exact ⟨_, .inl rfl, .intNot rfl hv₁ rfl rfl⟩

theorem rv_intNeg [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand}
    {τ_int : IntTy} (e : rv = .unOp .neg op) (hop : EvalOp D Δ Γ Ω op (Ty.lit (.int τ_int)) Ω')
    (hs : τ_int.signed = true) (eτ : τ = Ty.lit (.int τ_int)) (h : SemOpI GF D Δ Γ Ω op (Ty.lit (.int τ_int)) Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  refine assign_tail hD hX ts (.intNeg rfl hop hs rfl) (semRvV_un leafLit h (fun σ S c₁ hc₁ hv₁ => ?_)
    fun _ _ h => by cases h)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  exact ⟨_, .inl rfl, .intNeg rfl hv₁ hs rfl rfl⟩

theorem rv_intCast [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand}
    {τ_int τ'_int : IntTy} (e : rv = .cast op τ_int) (hop : EvalOp D Δ Γ Ω op (Ty.lit (.int τ'_int)) Ω')
    (eτ : τ = Ty.lit (.int τ_int)) (h : SemOpI GF D Δ Γ Ω op (Ty.lit (.int τ'_int)) Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  refine assign_tail hD hX ts (.intCast rfl hop rfl) (semRvV_un leafLit h (fun σ S c₁ hc₁ hv₁ => ?_)
    fun _ _ h => by cases h)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  exact ⟨_, .inl rfl, .intCast rfl hv₁ rfl rfl⟩

theorem rv_boolCast [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω' : Env} {op : Operand}
    {τ_int : IntTy} (e : rv = .cast op τ_int) (hop : EvalOp D Δ Γ Ω op (Ty.lit .bool) Ω')
    (eτ : τ = Ty.lit (.int τ_int)) (h : SemOpI GF D Δ Γ Ω op (Ty.lit .bool) Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ Ω' := by
  subst e eτ
  refine assign_tail hD hX ts (.boolCast rfl hop rfl) (semRvV_un leafLit h (fun σ S c₁ hc₁ hv₁ => ?_)
    fun _ _ h => by cases h)
  obtain ⟨b, rfl⟩ := lit_bool_inv hc₁
  exact ⟨_, .inl (by cases b <;> rfl), .boolCast rfl hv₁ rfl rfl⟩

theorem rv_binOpCmp [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand}
    {Ω₁ : Env} {o : CmpOp} {τ_int : IntTy} (e : rv = .binOp (.cmp o) op₁ op₂)
    (he₁ : EvalOp D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁) (he₂ : EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (.int τ_int)) Ω₂)
    (eτ : τ = Ty.lit .bool) (h₁ : SemOpI GF D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁)
    (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (.int τ_int)) Ω₂) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₂ := by
  subst e eτ
  refine assign_tail hD hX ts (.binOpCmp rfl he₁ he₂ rfl)
    (semRvV_bin' leafLit he₁ h₁ h₂ (fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ => ?_) fun _ _ h => by cases h)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  obtain ⟨m, rfl⟩ := lit_int_inv hc₂
  exact ⟨_, .inl rfl, .binOpCmp rfl hv₁ hv₂ rfl rfl⟩

theorem rv_binOpBoolCmp [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env}
    {op₁ op₂ : Operand} {Ω₁ : Env} {o : CmpOp} (e : rv = .binOp (.cmp o) op₁ op₂)
    (he₁ : EvalOp D Δ Γ Ω op₁ (Ty.lit .bool) Ω₁) (he₂ : EvalOp D Δ Γ Ω₁ op₂ (Ty.lit .bool) Ω₂)
    (eτ : τ = Ty.lit .bool) (h₁ : SemOpI GF D Δ Γ Ω op₁ (Ty.lit .bool) Ω₁)
    (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit .bool) Ω₂) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₂ := by
  subst e eτ
  refine assign_tail hD hX ts (.binOpBoolCmp rfl he₁ he₂ rfl)
    (semRvV_bin' leafLit he₁ h₁ h₂ (fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ => ?_) fun _ _ h => by cases h)
  obtain ⟨b, rfl⟩ := lit_bool_inv hc₁
  obtain ⟨b', rfl⟩ := lit_bool_inv hc₂
  exact ⟨_, .inl rfl, .binOpBoolCmp rfl hv₁ hv₂ rfl rfl⟩

theorem rv_binOpBit [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env} {op₁ op₂ : Operand}
    {Ω₁ : Env} {o : BitOp} {τ_int : IntTy} (e : rv = .binOp (.bit o) op₁ op₂)
    (he₁ : EvalOp D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁) (he₂ : EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (.int τ_int)) Ω₂)
    (eτ : τ = Ty.lit (.int τ_int)) (h₁ : SemOpI GF D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁)
    (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (.int τ_int)) Ω₂) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₂ := by
  subst e eτ
  refine assign_tail hD hX ts (.binOpBit rfl he₁ he₂ rfl)
    (semRvV_bin' leafLit he₁ h₁ h₂ (fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ => ?_) fun _ _ h => by cases h)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  obtain ⟨m, rfl⟩ := lit_int_inv hc₂
  exact ⟨_, hasType_of_ty (c := Literal.bit o τ_int n m) (by cases o <;> rfl), .binOpBit rfl hv₁ hv₂ rfl rfl⟩

theorem rv_binOpBoolBit [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env}
    {op₁ op₂ : Operand} {Ω₁ : Env} {o : BitOp} (e : rv = .binOp (.bit o) op₁ op₂)
    (he₁ : EvalOp D Δ Γ Ω op₁ (Ty.lit .bool) Ω₁) (he₂ : EvalOp D Δ Γ Ω₁ op₂ (Ty.lit .bool) Ω₂)
    (eτ : τ = Ty.lit .bool) (h₁ : SemOpI GF D Δ Γ Ω op₁ (Ty.lit .bool) Ω₁)
    (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit .bool) Ω₂) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₂ := by
  subst e eτ
  refine assign_tail hD hX ts (.binOpBoolBit rfl he₁ he₂ rfl)
    (semRvV_bin' leafLit he₁ h₁ h₂ (fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ => ?_) fun _ _ h => by cases h)
  obtain ⟨b, rfl⟩ := lit_bool_inv hc₁
  obtain ⟨b', rfl⟩ := lit_bool_inv hc₂
  exact ⟨_, .inl rfl, .binOpBoolBit rfl hv₁ hv₂ rfl rfl⟩

theorem rv_binOpShift [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env}
    {op₁ op₂ : Operand} {Ω₁ : Env} {o : ShiftOp} {τ_int τ'_int : IntTy} (e : rv = .binOp (.shift o) op₁ op₂)
    (he₁ : EvalOp D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁) (he₂ : EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (.int τ'_int)) Ω₂)
    (eτ : τ = Ty.lit (.int τ_int)) (h₁ : SemOpI GF D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁)
    (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (.int τ'_int)) Ω₂) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₂ := by
  subst e eτ
  refine assign_tail hD hX ts (.binOpShift rfl he₁ he₂ rfl)
    (semRvV_bin' leafLit he₁ h₁ h₂ (fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ => ?_) fun _ _ h => by cases h)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  obtain ⟨m, rfl⟩ := lit_int_inv hc₂
  exact ⟨_, hasType_of_ty (c := Literal.shift o τ_int n τ'_int m) (by cases o <;> rfl), .binOpShift rfl hv₁ hv₂ rfl rfl⟩

theorem rv_binOpArith [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ : Ty} {Ω₂ : Env}
    {op₁ op₂ : Operand} {Ω₁ : Env} {o : ArithOp} {τ_int : IntTy} (e : rv = .binOp (.arith o) op₁ op₂)
    (he₁ : EvalOp D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁) (he₂ : EvalOp D Δ Γ Ω₁ op₂ (Ty.lit (.int τ_int)) Ω₂)
    (eτ : τ = Ty.lit (.int τ_int)) (h₁ : SemOpI GF D Δ Γ Ω op₁ (Ty.lit (.int τ_int)) Ω₁)
    (h₂ : SemOpI GF D Δ Γ Ω₁ op₂ (Ty.lit (.int τ_int)) Ω₂) :
    SemRvI GF D hD Δ Γ Ω rv τ Ω₂ := by
  subst e eτ
  refine assign_tail hD hX ts (.binOpArith rfl he₁ he₂ rfl)
    (semRvV_bin leafLit he₁ h₁ h₂ fun σ S c₁ c₂ hc₁ hc₂ hv₁ hv₂ => ?_)
  obtain ⟨n, rfl⟩ := lit_int_inv hc₁
  obtain ⟨m, rfl⟩ := lit_int_inv hc₂
  refine ⟨?_, fun v S₁ hv => ?_⟩
  · by_cases hab : Literal.arithAbort o τ_int n m
    · exact .inl (.binOpAbort rfl hv₁ hv₂ hab)
    · exact .inr ⟨_, _, .binOpArith rfl hv₁ hv₂ hab rfl rfl⟩
  · generalize hrv : (Rvalue.binOp (.arith o) op₁ op₂).subst σ = r at hv
    cases hv with
    | binOpArith hr h₁' _ _ hv' hS' =>
      subst hr
      simp only [Rvalue.subst, Rvalue.binOp.injEq, BinOp.arith.injEq] at hrv
      obtain ⟨rfl, rfl, rfl⟩ := hrv
      have he := PL.EvalOp.deterministic hv₁ _ h₁'
      simp only [PL.Value.lit.injEq, Literal.Val.int.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨hS', _, hv', hasType_of_ty (by cases o <;> rfl)⟩
    | _ => simp_all [Rvalue.subst]

theorem rv_new [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {τ_rv : Ty} {Ω' : Env} {op : Operand} {τ : Ty}
    (e : rv = .new op) (hop : EvalOp D Δ Γ Ω op τ Ω') (eτ : τ_rv = .box τ) (h : SemOpI GF D Δ Γ Ω op τ Ω') :
    SemRvI GF D hD Δ Γ Ω rv τ_rv Ω' := by
  subst e eτ; exact assign_tail hD hX ts (.new rfl hop rfl) (semRvV_new h)

end Fields

end BorrowCheck.BL.RulesI

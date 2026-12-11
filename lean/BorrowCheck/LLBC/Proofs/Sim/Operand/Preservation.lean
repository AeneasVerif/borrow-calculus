module

public import BorrowCheck.LLBC.Proofs.Sim.Operand.Copy
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Moveable
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Values
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.CopyableCycle
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph
import all BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
import all BorrowCheck.LLBC.Proofs.Sim.Operand.Moveable
public import BorrowCheck.BC.Proofs.Basic
@[expose] public section

namespace BorrowCheck.LLBCA

open private literal_layout_compat from BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
open private wrapperSafe from BorrowCheck.LLBC.Proofs.Sim.Operand.Moveable

/-- Missing constructor lifetime metadata uses the declaration's empty layout
vector. The undeclared fallback is excluded by `OperandPreservation.Declared`. -/
def Value.operandLifetimes (D : BC.DeclCtx) (T : String)
    (αs : Option LLBCA.AdtHeader) : List (Option Lifetime) :=
  (αs.map Prod.fst).getD (List.replicate (((D.types.find? (·.name = T)).map (fun Td => Td.lifetimes.length)).getD 0) none)

/-- A proof-only layout expression, not a choice of an erased runtime value. -/
def Value.operandLayout (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → BC.Ty
  | .lit _ lv => lv.lit.toType
  | .ifThenElse _ _ v _ _ => v.operandLayout D Δ
  | .var _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v => v.operandLayout D Δ
  | .tuple vs => .tuple (vs.map (Value.operandLayout D Δ))
  | .mutLoan _ _ _ _ τ _ | .cyclicMutLoan _ _ _ _ τ _ => τ.subst Δ.layoutSubst
  | .resBorrow _ _ _ _ τ _ _ _ _ _ | .cyclicResBorrow _ _ _ _ _ _ τ _ =>
      .mutBorrow none (τ.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst)
  | .resLoan _ _ _ _ _ _ _ _ _ τ _ | .cyclicResLoan _ _ _ _ _ τ _ _ =>
      τ.subst Δ.layoutSubst
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v =>
      v.operandLayout D Δ
  | .mutBorrow _ _ _ _ _ v => .mutBorrow none (v.operandLayout D Δ) (v.operandLayout D Δ)
  | .pinnedMutBorrow _ _ _ _ _ _ v => .mutBorrow none (v.operandLayout D Δ) (v.operandLayout D Δ)
  | .cyclicMutBorrow _ _ α _ τ_p _ τ_c _ =>
      (BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst
  | .deadMutBorrow α _ τ_p _ τ_c none =>
      (BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst
  | .deadShrBorrow α _ τ none => (BC.Ty.shrBorrow α τ).subst Δ.layoutSubst
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .bot (some v) _ => v.operandLayout D Δ
  | .shrBorrow _ _ _ _ τ => .shrBorrow none (τ.subst Δ.layoutSubst)
  | .box v => .box (v.operandLayout D Δ)
  | .adt T _ _ αs τs _ _ _ _ => (BC.Ty.adt T (Value.operandLifetimes D T αs) τs).subst Δ.layoutSubst
  | .variants T _ τs _ _ =>
      (BC.Ty.adt T (Value.operandLifetimes D T none) τs).subst Δ.layoutSubst
  | .bot none τ => τ.subst Δ.layoutSubst
  | .fnPtr _ _ τ_fn _ => τ_fn.subst Δ.layoutSubst
termination_by v => sizeOf v

namespace OperandPreservation

private theorem coeLfts_eq_map (as : List (Option Lifetime)) :
    (do let a ← as; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) =
      as.map BC.LftVar.ofOpt := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

private def bcAdtArity (D : BC.DeclCtx) : BC.Ty → Option (String × Nat)
  | .ifThenElse _ left _ => bcAdtArity D left
  | .adt T αs _ => some (T, αs.length)
  | .cons T _ _ _ => (D.types.find? (·.name = T)).map (fun Td => (T, Td.lifetimes.length))
  | .variants T _ _ => (D.types.find? (·.name = T)).map (fun Td => (T, Td.lifetimes.length))
  | .mutLoan _ v | .shrLoan _ v | .bot v => bcAdtArity D v
  | .resLoan _ _ v _ _ => bcAdtArity D v
  | _ => none

private theorem bcAdtArity_compat {D : BC.DeclCtx} {v w : BC.Ty}
    (h : BC.Compat D v w) : bcAdtArity D v = bcAdtArity D w := by
  induction h with
  | literalValue hv hw =>
      simp only [hv, hw, BC.Literal.Val.toType, bcAdtArity]
  | symbolic hv hi ih => simpa only [hv, bcAdtArity] using ih
  | ifThenElse hv hl hr ihl ihr => simpa only [hv, bcAdtArity] using ihl
  | refl he => rw [he]
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple hv hw hlen hs ih | mutBorrow hv hw hp hc ihp ihc
  | shrBorrow hv hw hc ih | box hv hw hc ih | fnPtr hv hw =>
      simp only [hv, hw, bcAdtArity]
  | mutLoan hv hc ih | shrLoan hv hc ih | bot hv hc ih =>
      simpa only [hv, bcAdtArity] using ih
  | resBorrow hv hc ih =>
      simpa only [hv, bcAdtArity] using ih
  | resLoan hv hp hf hc ihp ihf ih =>
      simpa only [hv, bcAdtArity] using ih
  | adt hv hw hα hτ hc ih =>
      simp only [hv, hw, bcAdtArity, List.length_map, hα]
  | consAdt hv hw hd hα hτ hc hn hf hlen hfields ihτ ihfields =>
      have hlookup : D.types.find? _ = some _ := hd
      simp only [hv, hw, bcAdtArity, hlookup, Option.map_some, List.length_map, hα]
  | variantsAdt hv hw hd hα =>
      have hlookup : D.types.find? _ = some _ := hd
      simp only [hv, hw, bcAdtArity, hlookup, Option.map_some, List.length_map, hα]

def Declared (D : BC.DeclCtx) (v : Value) : Prop :=
  (∀ {P T tag cons αs τs vs} {ηs ζ φ}, Read v P (.adt T tag cons αs τs vs ηs ζ φ) →
    ∃ T_d, D.HasTypeDecl T T_d ∧
      (Value.operandLifetimes D T αs).length = T_d.lifetimes.length) ∧
  ∀ {P T tag τs vs V}, Read v P (.variants T tag τs vs V) → ∃ T_d, D.HasTypeDecl T T_d

private theorem operandLifetimes_length {D : BC.DeclCtx} {T : String}
    {Td : BC.TypeDecl} {αs : Option LLBCA.AdtHeader}
    (hd : D.HasTypeDecl T Td)
    (ha : ∀ as θ₀, αs = some (as, θ₀) → as.length = Td.lifetimes.length) :
    (Value.operandLifetimes D T αs).length = Td.lifetimes.length := by
  have hlookup : D.types.find? (·.name = T) = some Td := hd
  cases αs with
  | none => simp [Value.operandLifetimes, hlookup]
  | some as => exact ha as.1 as.2 rfl

theorem Declared.read {D : BC.DeclCtx} {v u : Value} {P : PathElems}
    (h : Declared D v) (hr : Read v P u) : Declared D u :=
  ⟨fun hq => h.1 (hr.append hq), fun hq => h.2 (hr.append hq)⟩

theorem Declared.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
    Declared D v := by
  refine ⟨fun {P T tag cons αs τs vs ηs ζ φ} hr => ?_, fun {P T tag τs vs V} hr => ?_⟩
  · obtain ⟨Α', hu⟩ := hw.read hr
    obtain ⟨T_d, hd, hshape, hα, -⟩ := hu
    exact ⟨T_d, hd, operandLifetimes_length hd fun as θ₀ h => (hα as θ₀ h).1⟩
  · obtain ⟨Α', hu⟩ := hw.read hr
    obtain ⟨-, ⟨T_d, hd, -⟩, -⟩ := hu
    exact ⟨T_d, hd⟩

theorem Declared.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WeakWellFormed D Δ) : Declared D v := by
  refine ⟨fun {P T tag cons αs τs vs ηs ζ φ} hr => ?_, fun {P T tag τs vs V} hr => ?_⟩
  · obtain ⟨⟨T_d, hd, hshape, hα, rest⟩, hvs, hfold⟩ := hw.read hr
    exact ⟨T_d, hd, operandLifetimes_length hd fun as θ₀ h => (hα as θ₀ h).1⟩
  · obtain ⟨-, ⟨T_d, hd, -⟩, -⟩ := hw.read hr
    exact ⟨T_d, hd⟩

/-- The function pointers inside a value are weakly well formed (in a well-formed
    type-variable context): the facts the layout of a converted function pointer
    depends on. -/
def FnDeclared (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  ∀ {P f τs τ_fn τ_fn_0}, Read v P (.fnPtr f τs τ_fn τ_fn_0) →
    (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ ∧ ∃ Γ, TyVarCtx.WellFormed D Δ Γ

theorem FnDeclared.read {D : BC.DeclCtx} {Δ : TyVarCtx} {v u : Value} {P : PathElems}
    (h : FnDeclared D Δ v) (hr : Read v P u) : FnDeclared D Δ u := by
  intro Q f τs τ_fn τ_fn_0 hq
  exact h (hr.append hq)

theorem FnDeclared.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΔ : TyVarCtx.WellFormed D Δ Γ) (hw : v.WellFormed D Δ Γ Α allowDead) :
    FnDeclared D Δ v := by
  intro P f τs τ_fn τ_fn_0 hr
  obtain ⟨Α', hu⟩ := hw.read hr
  exact ⟨hu.weak hD, Γ, hΔ⟩

theorem FnDeclared.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (hΔ : TyVarCtx.WellFormed D Δ Γ) (hw : v.WeakWellFormed D Δ) : FnDeclared D Δ v := by
  intro P f τs τ_fn τ_fn_0 hr
  exact ⟨hw.read hr, Γ, hΔ⟩

mutual

theorem layout_of_related {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hd : Declared D v) (hfn : FnDeclared D Δ v) (he : ToLLBC D Δ v w) :
    w.Compatible D (v.operandLayout D Δ) := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      simp only [Value.operandLayout]
      exact layout_of_related hD (hd.read (.ifThenElse rfl rfl (.base rfl rfl)))
        (hfn.read (.ifThenElse rfl rfl (.base rfl rfl)))
        (ToLLBC.cases_iff.mp he)
  | resBorrow ℓ α₀ α τ ts β₀ β tf | cyclicResBorrow ℓ Α_c β₀ β tf τ ts =>
      obtain ⟨τ_l, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      simp only [Value.operandLayout]
      refine ⟨.mutBorrow none τ_l τ_l, ?_, .mutBorrow (α := none) (β := none) rfl rfl hc.symm hc.symm⟩
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime]
  | resLoan res ℓ α₀ α tp vc vis β₀ β τ ts | cyclicResLoan vis ℓ Α_c β₀ β τ ts vc =>
      obtain ⟨τ_l, wc, rfl, he', hc⟩ := ToLLBC.cases_iff.mp he
      simp only [Value.operandLayout]
      exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
  | activatedResBorrow α p β f v =>
      simp only [Value.operandLayout]
      exact layout_of_related hD (hd.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hfn.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (ToLLBC.cases_iff.mp he)
  | activatedResLoan α p c β f v =>
      simp only [Value.operandLayout]
      exact layout_of_related hD (hd.read (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hfn.read (.activatedResLoan rfl rfl (.base rfl rfl)))
        (ToLLBC.cases_iff.mp he)
  | fnPtr f τs τ_fn τ_fn_0 =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      obtain ⟨hw, Γ, hΔ⟩ := hfn (.base rfl rfl)
      simp only [Value.operandLayout]
      exact fnPtr_layout_toLLBC_weak hD hΔ hw hτs
  | lit tag lv =>
      rw [ToLLBC.cases_iff] at he
      subst w
      refine ⟨lv.lit.toType, ?_, .reflOld ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simp [Value.operandLayout]
  | var a v =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.operandLayout]
      exact layout_of_related hD (hd.read (.var rfl rfl (.base rfl rfl)))
        (hfn.read (.var rfl rfl (.base rfl rfl))) he
  | tuple vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      simp only [Value.operandLayout]
      have hds : ∀ v ∈ vs, Declared D v := by
        intro v hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact hd.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      have hfns : ∀ v ∈ vs, FnDeclared D Δ v := by
        intro v hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact hfn.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      obtain ⟨τs, hl, hc⟩ := layouts_of_related hD hds hfns he
      refine ⟨.tuple τs, ?_, .tuple rfl rfl hc.length_eq ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · intro i hi
        exact hc.get hi (by simpa only [hc.length_eq] using hi)
  | mutLoan vis ℓ α₀ α τ ts =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hc⟩ := he
      simp only [Value.operandLayout]
      exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      obtain ⟨τ_l, hl, hc⟩ :=
        layout_of_related hD (hd.read (.derefMutBorrow rfl rfl (.base rfl rfl)))
          (hfn.read (.derefMutBorrow rfl rfl (.base rfl rfl))) he
      simp only [Value.operandLayout]
      refine ⟨.mutBorrow none τ_l τ_l, ?_, .mutBorrow (α := none) (β := none) rfl rfl hc hc⟩
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime] at hl ⊢
      simp [hl]
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      obtain ⟨τ_l, hl, hc⟩ :=
        layout_of_related hD (hd.read (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
          (hfn.read (.pinnedMutBorrow rfl rfl (.base rfl rfl))) he
      simp only [Value.operandLayout]
      refine ⟨.mutBorrow none τ_l τ_l, ?_, .mutBorrow (α := none) (β := none) rfl rfl hc hc⟩
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime] at hl ⊢
      simp [hl]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hc⟩ := he
          simp only [Value.operandLayout]
          exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [Value.operandLayout]
          exact layout_of_related hD (hd.read (.deadMutBorrow rfl rfl (.base rfl rfl)))
            (hfn.read (.deadMutBorrow rfl rfl (.base rfl rfl))) he
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hc⟩ := he
      simp only [Value.operandLayout]
      exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, wc, rfl, hc, he⟩ := he
      simp only [Value.operandLayout]
      exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
  | virtualMutLoan α₀ α v τ ts =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.operandLayout]
      exact layout_of_related hD (hd.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hfn.read (.virtualMutLoan rfl rfl (.base rfl rfl))) he
  | fakeMutLoan α v =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.operandLayout]
      exact layout_of_related hD (hd.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hfn.read (.fakeMutLoan rfl rfl (.base rfl rfl))) he
  | shrLoan vis ℓ α v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      simpa only [Value.operandLayout, LLBC.Value.Compatible, LLBC.Value.HasLayout,
        LLBC.Value.layout] using
        layout_of_related hD (hd.read (.shrLoan rfl rfl (.base rfl rfl)))
          (hfn.read (.shrLoan rfl rfl (.base rfl rfl))) he
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hc⟩ := he
      simp only [Value.operandLayout]
      refine ⟨.shrBorrow none τ_l, ?_, .shrBorrow (α := none) (β := none) rfl rfl hc.symm⟩
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hc⟩ := he
          simp only [Value.operandLayout]
          exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [Value.operandLayout]
          exact layout_of_related hD (hd.read (.deadShrBorrow rfl rfl (.base rfl rfl)))
            (hfn.read (.deadShrBorrow rfl rfl (.base rfl rfl))) he
  | box v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, wc, rfl, he⟩ := he
      obtain ⟨τ_l, hl, hc⟩ := layout_of_related hD (hd.read (.derefBox rfl rfl (.base rfl rfl)))
        (hfn.read (.derefBox rfl rfl (.base rfl rfl))) he
      simp only [Value.operandLayout]
      refine ⟨.box τ_l, ?_, .box rfl rfl hc⟩
      simp only [LLBC.Value.HasLayout] at hl
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
  | adt T tag cons αs τs vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hc, he⟩ := he
      obtain ⟨T_d, ht, hα⟩ := hd.1 (.base rfl rfl)
      refine ⟨.adt T (List.replicate T_d.lifetimes.length none) τs', ?_, ?_⟩
      · simp only [BC.DeclCtx.HasTypeDecl] at ht
        simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime, ht]
      · simp only [Value.operandLayout, BC.Ty.subst]
        refine .adt (αs := List.replicate T_d.lifetimes.length none)
          (αs' := Value.operandLifetimes D T αs) (T := T) (τs := τs')
          (τs' := τs.map (BC.Ty.subst Δ.layoutSubst)) ?_ ?_ ?_ ?_ ?_
        · simp only [List.map_replicate, BC.LftVar.ofOpt_none]
        · simp only [layout_lftVar_subst, List.map_id, coeLfts_eq_map]
        · simpa only [coeLfts_eq_map, List.length_replicate, List.length_map] using hα.symm
        · simpa only [List.length_map] using hc.length_eq.symm
        · intro i hi
          have hiv : i < τs.length := by simpa only [hc.length_eq] using hi
          simpa only [List.get_eq_getElem, List.getElem_map] using (hc.get hiv hi).symm
  | variants T tag τs vs V =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hc, he⟩ := he
      obtain ⟨T_d, ht⟩ := hd.2 (.base rfl rfl)
      have hα := operandLifetimes_length (αs := none) ht (fun _ _ h => by cases h)
      refine ⟨.adt T (List.replicate T_d.lifetimes.length none) τs', ?_, ?_⟩
      · simp only [BC.DeclCtx.HasTypeDecl] at ht
        simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime, ht]
      · simp only [Value.operandLayout, BC.Ty.subst]
        refine .adt (αs := List.replicate T_d.lifetimes.length none)
          (αs' := Value.operandLifetimes D T none) (T := T) (τs := τs')
          (τs' := τs.map (BC.Ty.subst Δ.layoutSubst)) ?_ ?_ ?_ ?_ ?_
        · simp only [List.map_replicate, BC.LftVar.ofOpt_none]
        · simp only [layout_lftVar_subst, List.map_id, coeLfts_eq_map]
        · simpa only [coeLfts_eq_map, List.length_replicate, List.length_map] using hα.symm
        · simpa only [List.length_map] using hc.length_eq.symm
        · intro i hi
          have hiv : i < τs.length := by simpa only [hc.length_eq] using hi
          simpa only [List.get_eq_getElem, List.getElem_map] using (hc.get hiv hi).symm
  | bot ov τ =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hc⟩ := he
          simp only [Value.operandLayout]
          exact ⟨τ_l, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], hc.symm⟩
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [Value.operandLayout]
          exact layout_of_related hD (hd.read (.bot rfl rfl (.base rfl rfl)))
            (hfn.read (.bot rfl rfl (.base rfl rfl))) he
termination_by sizeOf v

theorem layouts_of_related {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {ws : List LLBC.Value} (hD : D.WellFormed)
    (hd : ∀ v ∈ vs, Declared D v) (hfn : ∀ v ∈ vs, FnDeclared D Δ v)
    (he : List.Forall₂ (ToLLBC D Δ) vs ws) :
    ∃ τs, ws.mapM (LLBC.Value.layout D) = some τs ∧
      List.Forall₂ (BC.Compat D) τs (vs.map (Value.operandLayout D Δ)) := by
  cases he with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons v w vs ws hv hs =>
      obtain ⟨τ, hl, hc⟩ := layout_of_related hD (hd v (by simp)) (hfn v (by simp)) hv
      obtain ⟨τs, hls, hcs⟩ := layouts_of_related hD (fun v hm => hd v (by simp [hm]))
        (fun v hm => hfn v (by simp [hm])) hs
      refine ⟨τ :: τs, ?_, .cons hc hcs⟩
      simp only [LLBC.Value.HasLayout] at hl
      simp [List.mapM_cons, hl, hls]
termination_by sizeOf vs

end

structure LayoutFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop where
  bcWf : v.toBC.WellFormed D Δ.toBC
  aligned : BC.Compat D (v.operandLayout D Δ) (v.toBC.subst Δ.layoutSubst)
  copyView : ∀ {ℓ α₀ τ₀ α τ}, v = .shrBorrow ℓ α₀ τ₀ α τ →
    τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ
  /-- The retained reserved current agrees with its stored future layout. -/
  reservedCopyView : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
    v = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f
  /-- A function pointer is weakly well formed (in a well-formed type-variable
      context). -/
  fnDeclared : ∀ {f τs τ_fn τ_fn_0}, v = .fnPtr f τs τ_fn τ_fn_0 →
    (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ ∧ ∃ Γ, TyVarCtx.WellFormed D Δ Γ := by
    intros; contradiction

def LayoutTree (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  ∀ {P u}, Read v P u → LayoutFacts D Δ u

theorem LayoutTree.root {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : LayoutTree D Δ v) : LayoutFacts D Δ v :=
  h (.base rfl rfl)

theorem LayoutTree.read {D : BC.DeclCtx} {Δ : TyVarCtx} {v u : Value} {P : PathElems}
    (h : LayoutTree D Δ v) (hr : Read v P u) : LayoutTree D Δ u := by
  intro Q u' hq
  exact h (hr.append hq)

theorem LayoutFacts.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) : LayoutFacts D Δ v := by
  obtain ⟨w, he⟩ := ToLLBC.exists D Δ v
  obtain ⟨τ, hl, hc⟩ := layout_of_related hD (Declared.of_weak hw) (FnDeclared.of_weak hΔ hw) he
  obtain ⟨τ', hl', hc'⟩ := hw.layout_toLLBC hD hΔ he
  have ht : τ = τ' := Option.some.inj (hl.symm.trans hl')
  subst τ'
  refine ⟨hw.toBCWF, hc.symm.trans hc',
    ?_, ?_, ?_⟩
  · intro ℓ α₀ τ₀ α τ heq
    subst v
    exact ⟨hw.2.1, hw.1⟩
  · intros; rename_i heq
    subst v
    exact hw.2.1.trans hw.2.2.1
  · intro f τs τ_fn τ_fn_0 heq
    subst v
    exact ⟨hw, Γ, hΔ⟩

theorem LayoutTree.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) : LayoutTree D Δ v := by
  intro P u hr
  exact LayoutFacts.of_weak hD hΔ (hw.read hr)

theorem LayoutTree.declared {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : LayoutTree D Δ v) : Declared D v := by
  refine ⟨fun {P T tag cons αs τs vs ηs ζ φ} hr => ?adt, fun {P T tag τs vs V} hr => ?variants⟩
  case variants =>
    have hw := (h hr).bcWf.toL
    simp only [Value.toBC] at hw
    obtain ⟨-, ⟨T_d, hd, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw
    exact ⟨T_d, hd⟩
  have hw := (h hr).bcWf.toL
  cases cons with
  | false =>
      have ha : (BC.Ty.adt T ((αs.map Prod.fst).getD []) τs).WellFormedL D Δ.toBC := by
        cases αs with
        | none =>
            simpa only [Value.toBC, Option.map_none, Option.getD_none, coeLfts_eq_map,
              List.map_nil] using hw
        | some hdr =>
            obtain ⟨as, θ₀⟩ := hdr
            simpa only [Value.toBC, Option.map_some, Option.getD_some, coeLfts_eq_map] using hw
      obtain ⟨⟨T_d, hd, hα, ht⟩, hτ⟩ := BC.Ty.WellFormedL.adt_iff.mp ha
      refine ⟨T_d, hd, ?_⟩
      cases αs with
      | none =>
          have hlookup : D.types.find? (·.name = T) = some T_d := hd
          simp [Value.operandLifetimes, hlookup]
      | some as =>
          simpa only [coeLfts_eq_map, List.length_map, Value.operandLifetimes,
            Option.map_some, Option.getD_some] using hα.symm
  | true =>
      simp only [Value.toBC, BC.Ty.WellFormedL.cons_iff] at hw
      obtain ⟨hargs, ⟨T_d, hd, rest⟩, hfields⟩ := hw
      refine ⟨T_d, hd, ?_⟩
      have hlookup : D.types.find? (·.name = T) = some T_d := hd
      have ha := bcAdtArity_compat (h hr).aligned
      simpa only [Value.operandLayout, Value.toBC, BC.Ty.subst, bcAdtArity,
        hlookup, Option.map_some, List.length_map, Option.some.injEq,
        Prod.mk.injEq, true_and, coeLfts_eq_map] using ha

theorem LayoutTree.fnDeclared {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : LayoutTree D Δ v) : FnDeclared D Δ v := by
  intro P f τs τ_fn τ_fn_0 hr
  exact (h hr).fnDeclared rfl

theorem LayoutTree.compatible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} {w : LLBC.Value} (hD : D.WellFormed) (h : LayoutTree D Δ v)
    (he : ToLLBC D Δ v w) :
    w.Compatible D (v.toBC.subst Δ.layoutSubst) := by
  obtain ⟨τ, hl, hc⟩ := layout_of_related hD h.declared h.fnDeclared he
  exact ⟨τ, hl, hc.trans h.root.aligned⟩

private theorem list_compat_set {D : BC.DeclCtx} {α : Type} (f : α → BC.Ty)
    {vs : List α} {i : Nat} {v v' : α} (hg : vs[i]? = some v)
    (hc : BC.Compat D (f v) (f v')) :
    List.Forall₂ (BC.Compat D) (vs.map f) ((vs.set i v').map f) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j hj hj'
  by_cases hji : j = i
  · subst j
    simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_set_self, he] using hc
  · simp only [List.get_eq_getElem, List.getElem_map, List.getElem_set, if_neg (Ne.symm hji)]
    exact .refl

private theorem variants_set_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx} {T : String}
    {τs : List BC.Ty} {V : List (Option (List BC.Ty))} {n : Nat} {xs ys : List BC.Ty}
    (hw : (BC.Ty.variants T τs (V.set n (some xs))).WellFormedL D δ)
    (hc : List.Forall₂ (BC.Compat D) xs ys) :
    BC.Compat D (.variants T τs (V.set n (some xs))) (.variants T τs (V.set n (some ys))) := by
  by_cases hnV : n < V.length
  case neg =>
    rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
    exact .refl
  refine (BC.Compat.variants_of_fields hw (by simp) (fun m υs h => ?_)).symm
  by_cases hm : m = n
  · subst hm
    have hn : m < V.length := by simpa using BC.Variants.lt_length_of_lookup h
    rw [BC.Variants.lookup_set_self (V := V) hn] at h
    cases h
    exact ⟨xs, BC.Variants.lookup_set_self (V := V) hn, hc.length_eq.symm,
      fun k hk hk' => (hc.get hk' hk).symm⟩
  · rw [BC.Variants.lookup_set_ne hm] at h
    exact ⟨υs, by rw [BC.Variants.lookup_set_ne hm]; exact h, rfl, fun k hk hk' => .refl⟩

theorem list_compat_set_at {D : BC.DeclCtx} {α : Type} (f : α → BC.Ty)
    {vs : List α} {i : Nat} {v v' : α} (hg : vs[i]? = some v)
    (hc : BC.Compat D (f v) (f v')) :
    List.Forall₂ (BC.Compat D) (vs.map f) ((vs.set i v').map f) :=
  list_compat_set f hg hc

private theorem cons_compat_fields {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {T : String} {n : Nat} {τs vs ws : List BC.Ty}
    (hw : (BC.Ty.cons T n τs vs).WellFormedL D δ)
    (hc : List.Forall₂ (BC.Compat D) vs ws) :
    BC.Compat D (.cons T n τs vs) (.cons T n τs ws) := by
  rw [BC.Ty.WellFormedL.cons_iff] at hw
  obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hlen, hfields⟩, hvs⟩ := hw
  have hleft : BC.Compat D (.cons T n τs vs)
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdtOld rfl (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) hd (by simp)
      rfl (fun j hj => .refl) hn rfl hlen.symm ?_ hτ.symm
    intro i hi
    exact (hfields i (by omega) hi).symm
  have hright : BC.Compat D (.cons T n τs ws)
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdtOld rfl (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) hd (by simp)
      rfl (fun j hj => .refl) hn rfl (hc.length_eq.symm.trans hlen.symm) ?_ hτ.symm
    intro i hi
    have hiv : i < vs.length := by simpa only [hc.length_eq] using hi
    exact (hc.get hiv hi).symm.trans (hfields i (by omega) hiv).symm
  exact hleft.trans hright.symm

theorem write_toBC_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out new old : Value} {P : PathElems} (hw : Write v P new out)
    (hr : Read v P old) (ht : LayoutTree D Δ v)
    (hc : BC.Compat D old.toBC new.toBC) : BC.Compat D v.toBC out.toBC := by
  induction hw generalizing old with
  | @ifThenElse v new out child child' s b other₀ other P Q hv hp hout hw ih =>
      subst hv; subst hp; subst hout
      have hi := ih (hr.after_child rfl) (ht.read (.ifThenElse rfl rfl (.base rfl rfl))) hc
      have hb := ht.root.bcWf.toL
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false] at hb ⊢
          obtain ⟨hcomp, ho, hv⟩ := BC.Ty.WellFormedL.ifThenElse_iff.mp hb
          exact (BC.Compat.ifThenElse rfl (.refl) hcomp.symm).trans
            (BC.Compat.ifThenElse rfl (.refl) (hi.symm.trans hcomp.symm)).symm
      | true =>
          simp only [Value.toBC, if_true] at hb ⊢
          obtain ⟨hcomp, hv, ho⟩ := BC.Ty.WellFormedL.ifThenElse_iff.mp hb
          exact (BC.Compat.ifThenElse rfl hi (hcomp.symm.trans hi)).trans
            (BC.Compat.ifThenElse rfl (.refl) (hcomp.symm.trans hi)).symm
  | base hP hout =>
      subst hP; subst hout
      have he := hr.det (.base rfl rfl)
      subst old
      exact hc
  | var hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | derefBox hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.derefBox rfl rfl (.base rfl rfl))) hc
      simp only [Value.toBC]
      exact .box rfl rfl hc'
  | derefMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hc
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl) hc'
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | pinnedMutBorrow hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .reflOld rfl
  | virtualMutLoan hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | activatedResBorrow hv hP hout hw ih | activatedResLoan hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | @resLoan v new out vc vc' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.resLoan rfl rfl (.base rfl rfl))) hc
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]; exact .refl
          | true => simp only [Value.toBC]; exact .refl
      | true =>
          have hmeta := ht.root.bcWf.toL
          simp only [Value.toBC, BC.Ty.WellFormedL.resLoan_iff] at hmeta
          obtain ⟨hpc, hpf, hp, hvc, hf⟩ := hmeta
          have hcf := hpc.symm.trans hpf
          simp only [Value.toBC]
          exact (BC.Compat.resLoan rfl hpc hcf hc').trans
            (BC.Compat.resLoan rfl (hpc.trans hc') (hc'.symm.trans hcf) (.refl)).symm
  | @cyclicResLoan v new out vc vc' vis ℓ A β₀ β f ts P Q hv hP hout hw ih =>
      subst hv; subst hout
      cases vis with
      | false => simp only [Value.toBC]; exact .refl
      | true => simp only [Value.toBC]; exact .refl
  | fakeMutLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hc
      simp only [Value.toBC]
      exact (BC.Compat.mutLoan rfl hc').trans (BC.Compat.mutLoan rfl (.refl)).symm
  | bot hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | deadShrBorrow hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | deadMutBorrow hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl
  | @shrLoan v new out vi vi' vis ℓ α P Q hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.shrLoan rfl rfl (.base rfl rfl))) hc
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.shrLoan rfl hc').trans (BC.Compat.shrLoan rfl (.refl)).symm
  | fieldTuple hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child hg) (ht.read (.fieldTuple rfl hg rfl (.base rfl rfl))) hc
      have hs := list_compat_set Value.toBC hg hc'
      simp only [Value.toBC]
      refine .tuple rfl rfl hs.length_eq ?_
      intro i hi
      exact hs.get hi (by simpa only [hs.length_eq] using hi)
  | @fieldAdt v new out vi vi' T tag cons αs τs vs _ _ _ i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child hg) (ht.read (.fieldAdt rfl hg rfl (.base rfl rfl))) hc
      have hs := list_compat_set Value.toBC hg hc'
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]; exact .refl
          | some hdr => obtain ⟨as, θ₀⟩ := hdr; simp only [Value.toBC]; exact .refl
      | true =>
          simp only [Value.toBC]
          have hbc : (BC.Ty.cons T tag τs (vs.map Value.toBC)).WellFormedL D Δ.toBC := by
            simpa only [Value.toBC] using ht.root.bcWf.toL
          exact cons_compat_fields hbc hs
  | @fieldVariants v new out vi vi' T tag τs vs V i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child hg) (ht.read (.fieldVariants rfl hg rfl (.base rfl rfl))) hc
      have hs := list_compat_set Value.toBC hg hc'
      simp only [Value.toBC]
      exact variants_set_compat (by simpa only [Value.toBC] using ht.root.bcWf.toL) hs

theorem write_operandLayout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out new old : Value} {P : PathElems} (hw : Write v P new out)
    (hr : Read v P old) (hc : BC.Compat D (old.operandLayout D Δ) (new.operandLayout D Δ)) :
    BC.Compat D (v.operandLayout D Δ) (out.operandLayout D Δ) := by
  induction hw generalizing old with
  | ifThenElse hv hp hout hw ih =>
      subst hv; subst hp; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | base hP hout =>
      subst hP; subst hout
      have he := hr.det (.base rfl rfl)
      subst old
      exact hc
  | var hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | derefBox hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simp only [Value.operandLayout]
      exact .box rfl rfl (ih (hr.after_child rfl) hc)
  | derefMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hc
      simp only [Value.operandLayout]
      exact .mutBorrow (α := none) (β := none) rfl rfl hi hi
  | pinnedMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hi := ih (hr.after_child rfl) hc
      simp only [Value.operandLayout]
      exact .mutBorrow (α := none) (β := none) rfl rfl hi hi
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.operandLayout]
      exact .refl
  | virtualMutLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | fakeMutLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | activatedResBorrow hv hP hout hw ih | activatedResLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | resLoan hv hP hout hw ih | cyclicResLoan hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.operandLayout]
      exact .refl
  | bot hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | deadShrBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | deadMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | shrLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.operandLayout] using ih (hr.after_child rfl) hc
  | fieldTuple hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child hg) hc
      have hs := list_compat_set (Value.operandLayout D Δ) hg hc'
      simp only [Value.operandLayout]
      refine .tuple rfl rfl hs.length_eq ?_
      intro i hi
      exact hs.get hi (by simpa only [hs.length_eq] using hi)
  | fieldAdt hv hg hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.operandLayout]
      exact .refl
  | fieldVariants hv hg hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.operandLayout]
      exact .refl

theorem LayoutFacts.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out new old : Value} {P : PathElems} (hD : D.WellFormed)
    (hw : Write v P new out) (hr : Read v P old) (ht : LayoutTree D Δ v)
    (hn : LayoutFacts D Δ new) (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    LayoutFacts D Δ out := by
  have hroot := write_toBC_compat hw hr ht hc
  have hs := Call.compat_layout (Δ := Δ) hD ht.root.bcWf.toL.arityOk hroot
  have hsleaf := Call.compat_layout (Δ := Δ) hD (ht hr).bcWf.toL.arityOk hc
  have hl := write_operandLayout_compat hw hr ((ht hr).aligned.trans (hsleaf.trans hn.aligned.symm))
  have hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      out = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f := by
    intros res vis ℓ α₀ α p c β₀ β f ts heq
    cases hw with
    | ifThenElse hv hp hout hw => subst hout; cases heq
    | base hP hout => subst hout; exact hn.reservedCopyView heq
    | resLoan hv hP hout hw =>
        subst hv
        cases heq
        cases hout
        subst hP
        have hi : LayoutTree D Δ _ := ht.read (.resLoan rfl rfl (.base rfl rfl))
        have hc' := write_toBC_compat hw (hr.after_child rfl) hi hc
        exact hc'.symm.trans (ht.root.reservedCopyView rfl)
    | var hv hP hout | derefBox hv hP hout | derefMutBorrow hv hP hout
    | cyclicMutBorrow hv hP hout | pinnedMutBorrow hv hP hout
    | virtualMutLoan hv hP hout | fakeMutLoan hv hP hout | bot hv hP hout | deadShrBorrow hv hP hout | deadMutBorrow hv hP hout
    | shrLoan hv hP hout | activatedResBorrow hv hP hout | activatedResLoan hv hP hout
    | cyclicResLoan hv hP hout | fieldTuple hv hg hP hout | fieldAdt hv hg hP hout
    | fieldVariants hv hg hP hout =>
        subst hout
        cases heq
  have hfn : ∀ {f τs τ_fn τ_fn_0}, out = .fnPtr f τs τ_fn τ_fn_0 →
      (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ ∧ ∃ Γ, TyVarCtx.WellFormed D Δ Γ := by
    intro f τs τ_fn τ_fn_0 heq
    cases hw with
    | base hP hout => subst hout; exact hn.fnDeclared heq
    | ifThenElse hv hp hout hw => subst hout; cases heq
    | resLoan hv hP hout hw => subst hout; cases heq
    | var hv hP hout | derefBox hv hP hout | derefMutBorrow hv hP hout
    | cyclicMutBorrow hv hP hout | pinnedMutBorrow hv hP hout
    | virtualMutLoan hv hP hout | fakeMutLoan hv hP hout | bot hv hP hout | deadShrBorrow hv hP hout | deadMutBorrow hv hP hout
    | shrLoan hv hP hout | activatedResBorrow hv hP hout | activatedResLoan hv hP hout
    | cyclicResLoan hv hP hout | fieldTuple hv hg hP hout | fieldAdt hv hg hP hout
    | fieldVariants hv hg hP hout =>
        subst hout
        cases heq
  refine ⟨hroot.wf_fwd hD ht.root.bcWf,
    hl.symm.trans (ht.root.aligned.trans hs), ?_, hreserved, hfn⟩
  intro ℓ α₀ τ₀ α τ heq
  cases hw with
  | ifThenElse hv hp hout hw => subst hout; cases heq
  | base hP hout => subst hout; exact hn.copyView heq
  | var hv hP hout hw => subst hout; cases heq
  | derefBox hv hP hout hw => subst hout; cases heq
  | derefMutBorrow hv hP hout hw => subst hout; cases heq
  | cyclicMutBorrow hv hP hout hw => subst hout; cases heq
  | pinnedMutBorrow hv hP hout hw => subst hout; cases heq
  | virtualMutLoan hv hP hout hw => subst hout; cases heq
  | fakeMutLoan hv hP hout hw => subst hout; cases heq
  | activatedResBorrow hv hP hout hw | activatedResLoan hv hP hout hw
  | resLoan hv hP hout hw | cyclicResLoan hv hP hout hw => subst hout; cases heq
  | bot hv hP hout hw => subst hout; cases heq
  | deadMutBorrow hv hP hout hw => subst hout; cases heq
  | deadShrBorrow hv hP hout hw => subst hout; cases heq
  | shrLoan hv hP hout hw => subst hout; cases heq
  | fieldTuple hv hg hP hout hw => subst hout; cases heq
  | fieldAdt hv hg hP hout hw => subst hout; cases heq
  | fieldVariants hv hg hP hout hw => subst hout; cases heq

theorem write_read_cases {v out new u : Value} {P Q : PathElems}
    (hw : Write v P new out) (hr : Read out Q u) :
    (PathElems.Disjoint P Q ∧ Read v Q u) ∨
    (∃ R, Q = P ++ R ∧ Read new R u) ∨
    (∃ R before, P = Q ++ R ∧ Read v Q before ∧ Write before R new u) := by
  by_cases hp : P <+: Q
  · obtain ⟨R, rfl⟩ := hp
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have he := hm.det hw.readback
    subst mid
    exact Or.inr (Or.inl ⟨R, rfl, hrest⟩)
  · by_cases hq : Q <+: P
    · obtain ⟨R, rfl⟩ := hq
      obtain ⟨before, after, hb, hi, ho⟩ := hw.split
      have he := hr.det ho.readback
      subst after
      exact Or.inr (Or.inr ⟨R, before, rfl, hb, hi⟩)
    · exact Or.inl ⟨⟨hp, hq⟩, (hw.read_disjoint_value ⟨hp, hq⟩).mp hr⟩

theorem LayoutTree.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out new old : Value} {P : PathElems} (hD : D.WellFormed)
    (hw : Write v P new out) (hr : Read v P old) (ht : LayoutTree D Δ v)
    (hn : LayoutTree D Δ new) (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    LayoutTree D Δ out := by
  intro Q u hq
  rcases write_read_cases hw hq with ⟨hdis, hu⟩ | ⟨R, he, hu⟩ | ⟨R, before, he, hb, hi⟩
  · exact ht hu
  · exact hn hu
  · subst P
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have heq := hm.det hb
    subst mid
    exact LayoutFacts.write hD hi hrest (ht.read hb) hn.root hc

theorem LayoutTree.of_children {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hroot : LayoutFacts D Δ v)
    (hc : ∀ {e u}, v.childAt e = some u → LayoutTree D Δ u) : LayoutTree D Δ v := by
  intro P u hr
  cases P with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact hroot
  | cons e Q =>
      obtain ⟨c, hg, hq⟩ := Read.cons_iff.mp hr
      exact hc hg hq

/-- The layout tree of a set of variants gives the layout tree of its cons view. -/
theorem LayoutTree.variants_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed) (ht : LayoutTree D Δ (.variants T n τs vs V))
    (hw : (Value.variants T n τs vs V).WeakWellFormed D Δ) :
    LayoutTree D Δ (.adt T n true none τs vs [] none false) := by
  have hchild : ∀ e, (Value.adt T n true none τs vs [] none false).childAt e =
      (Value.variants T n τs vs V).childAt e := by
    intro e
    cases e with
    | deref => rfl
    | loan => rfl
    | bot => rfl
    | var => rfl
    | cycle => rfl
    | ifThenElse => rfl
    | field i => rfl
  obtain ⟨hw', hbc⟩ := hw.variants_cons
  have hs := Call.compat_layout (Δ := Δ) hD ht.root.bcWf.toL.arityOk hbc
  have hroot : LayoutFacts D Δ (.adt T n true none τs vs [] none false) :=
    ⟨hw'.toBCWF, by simpa only [Value.operandLayout] using ht.root.aligned.trans hs,
      fun he => (by cases he), by intros; contradiction, by intros; contradiction⟩
  have hkids : ∀ {e u}, (Value.adt T n true none τs vs [] none false).childAt e = some u →
      LayoutTree D Δ u := fun hg =>
    ht.read (Read.cons_iff.mpr ⟨_, (hchild _).symm.trans hg, .base rfl rfl⟩)
  intro P u hr
  exact LayoutTree.of_children hroot hkids hr

theorem LayoutTree.of_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hroot : LayoutFacts D Δ v) (hl : ∀ e, v.childAt e = none) : LayoutTree D Δ v := by
  apply LayoutTree.of_children hroot
  intro e u hg
  rw [hl] at hg
  cases hg

theorem LayoutTree.lit {D : BC.DeclCtx} {Δ : TyVarCtx} (lv : Literal) :
    LayoutTree D Δ (.lit none lv) := by
  apply LayoutTree.of_leaf
  · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
    · simp [Value.toBC]
    · simpa only [Value.operandLayout, Value.toBC, BC.Ty.subst] using literal_layout_compat (D := D) lv
    · intro ℓ α₀ τ₀ α τ he
      cases he
  · intro e
    simp [Value.childAt]

theorem LayoutTree.taggedLit {D : BC.DeclCtx} {Δ : TyVarCtx}
    (q : Option (SymbolicId × Bool)) (lv : Literal) :
    LayoutTree D Δ (.lit q lv) := by
  cases q with
  | none => exact LayoutTree.lit lv
  | some tag =>
      obtain ⟨s, vis⟩ := tag
      apply LayoutTree.of_leaf
      · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
        · cases vis with
          | false => simp [Value.toBC]
          | true => simp [Value.toBC]
        · cases vis with
          | false =>
              simpa only [Value.operandLayout, Value.toBC, BC.Ty.subst] using
                literal_layout_compat (D := D) lv
          | true =>
              simp only [Value.operandLayout, Value.toBC, BC.Ty.subst]
              exact (BC.Compat.symbolic rfl (literal_layout_compat lv).symm).symm
        · intro ℓ α₀ τ₀ α τ he
          cases he
      · intro e
        simp [Value.childAt]

theorem LayoutTree.bot {D : BC.DeclCtx} {Δ : TyVarCtx} {τ : BC.Ty}
    (hw : τ.WellFormed D Δ.toBC) : LayoutTree D Δ (.bot none τ) := by
  apply LayoutTree.of_leaf
  · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
    · simpa only [Value.toBC, BC.Ty.WellFormed.bot_iff] using hw
    · simp only [Value.operandLayout, Value.toBC, BC.Ty.subst]
      exact (BC.Compat.bot rfl (.refl)).symm
    · intro ℓ α₀ τ₀ α τ he
      cases he
  · intro e
    simp [Value.childAt]

theorem LayoutTree.shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (hw₀ : τ₀.WellFormed D Δ.toBC) (hw : τ.WellFormed D Δ.toBC)
    (hc : BC.Compat D τ₀ τ) : LayoutTree D Δ (.shrBorrow ℓ α₀ τ₀ α τ) := by
  apply LayoutTree.of_leaf
  · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
    · simp only [Value.toBC]
      refine BC.Ty.WellFormed.shrBorrow_iff.mpr ⟨hw, ?_⟩
      cases α with
      | none => trivial
      | some a => trivial
    · simp only [Value.operandLayout, Value.toBC, BC.Ty.subst, layout_rename]
      exact .shrBorrow (α := none) rfl rfl (.refl)
    · intro ℓ' α₀' τ₀' α' τ' he
      cases he
      exact ⟨hw₀, hc⟩
  · intro e
    simp [Value.childAt]

theorem LayoutTree.tuple {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : ∀ v ∈ vs, LayoutTree D Δ v) : LayoutTree D Δ (.tuple vs) := by
  apply LayoutTree.of_children
  · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
    · simp only [Value.toBC, BC.Ty.WellFormed.tuple_iff, List.mem_map]
      intro τ ht
      obtain ⟨v, hv, rfl⟩ := ht
      exact (LayoutTree.root (h v hv)).bcWf
    · simp only [Value.operandLayout, Value.toBC, BC.Ty.subst]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using (LayoutTree.root (h _ (List.getElem_mem hiv))).aligned
    · intro ℓ α₀ τ₀ α τ he
      cases he
  · intro e u hg
    cases e with
    | ifThenElse => cases hg
    | deref => simp [Value.childAt] at hg
    | loan => simp [Value.childAt] at hg
    | bot => simp [Value.childAt] at hg
    | var => simp [Value.childAt] at hg
    | cycle => simp [Value.childAt] at hg
    | field i =>
        simp only [Value.childAt] at hg
        exact h u (List.mem_of_getElem? hg)

theorem LayoutTree.var {D : BC.DeclCtx} {Δ : TyVarCtx} {a : String} {v v' : Value}
    (h : LayoutTree D Δ (.var a v)) (hv' : LayoutTree D Δ v')
    (hc : BC.Compat D (v.operandLayout D Δ) (v'.operandLayout D Δ)) :
    LayoutTree D Δ (.var a v') := by
  apply LayoutTree.of_children
  · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
    · simpa only [Value.toBC] using h.root.bcWf
    · have ha : BC.Compat D (v.operandLayout D Δ) ((BC.Ty.var a).subst Δ.layoutSubst) := by
        simpa only [Value.operandLayout, Value.toBC] using h.root.aligned
      simpa only [Value.operandLayout, Value.toBC] using hc.symm.trans ha
    · intro ℓ α₀ τ₀ α τ he
      cases he
  · intro e u hg
    cases e with
    | ifThenElse => cases hg
    | deref => simp [Value.childAt] at hg
    | loan => simp [Value.childAt] at hg
    | bot => simp [Value.childAt] at hg
    | var =>
        simp only [Value.childAt, Option.some.injEq] at hg
        subst u
        exact hv'
    | cycle => simp [Value.childAt] at hg
    | field i => simp [Value.childAt] at hg

private theorem list_copy_witness {D : BC.DeclCtx} {Δ : TyVarCtx}
    {ws : List LLBC.Value} {vs' : List Value}
    (h : List.Forall₂ (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs') :
    ∃ ws', List.Forall₂ (LLBC.Copy D) ws ws' ∧ List.Forall₂ (ToLLBC D Δ) vs' ws' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hv hs ih =>
      obtain ⟨w', hc, he⟩ := hv
      obtain ⟨ws', hcs, hes⟩ := ih
      exact ⟨w' :: ws', .cons hc hcs, .cons he hes⟩

/-- Copy preservation needs the source's raw local consistency as well as its
    instantiated layout certificate; conditional alternatives use both. -/
theorem copy_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (hD : D.WellFormed) (hc : Copy D Δ Γ v v')
    (hΔc : Δ.TypesClosed) :
    LayoutTree D Δ v → v.WeakWellFormed D Δ →
    LayoutTree D Δ v' ∧ BC.Compat D (v.operandLayout D Δ) (v'.operandLayout D Δ) ∧
      ∀ {w}, ToLLBC D Δ v w → ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w' := by
  induction hc with
  | @ifThenElse source target child child' s b other₀ other other'
      hv hv' hc hcompat hvalid ih =>
      intro ht hw
      subst hv; subst hv'
      have hread : Read (.ifThenElse s b child other₀ other) [.ifThenElse] child :=
        .ifThenElse rfl rfl (.base rfl rfl)
      obtain ⟨ht', hl, htransfer⟩ := ih (ht.read hread) (hw.read hread)
      have hcopy : Copy D Δ Γ (.ifThenElse s b child other₀ other)
          (.ifThenElse s b child' other' other') :=
        .ifThenElse rfl rfl hc hcompat hvalid
      obtain ⟨hw', hbc⟩ := hcopy.weak_preserves_value hD hw
      have hsubst := Call.compat_layout (Δ := Δ) hD ht.root.bcWf.toL.arityOk hbc
      have hlayout : BC.Compat D
          ((Value.ifThenElse s b child other₀ other).operandLayout D Δ)
          ((Value.ifThenElse s b child' other' other').operandLayout D Δ) := by
        simpa only [Value.operandLayout] using hl
      refine ⟨LayoutTree.of_children ?_ ?_, hlayout, ?_⟩
      · refine ⟨hw'.toBCWF, hlayout.symm.trans (ht.root.aligned.trans hsubst), ?_, ?_,
          by intros; contradiction⟩
        · intro ℓ α₀ τ₀ α τ he
          cases he
        · intro res vis ℓ α₀ α p c β₀ β f ts he
          cases he
      · intro e u he
        cases e with
        | ifThenElse =>
            cases he
            exact ht'
        | var | deref | loan | cycle | bot | field => cases he
      · intro w he
        obtain ⟨w', hc', he'⟩ := htransfer (ToLLBC.cases_iff.mp he)
        exact ⟨w', hc', .ifThenElse rfl he'⟩
  | literalValue hv hv' =>
      intro ht hw
      subst hv; subst hv'
      refine ⟨LayoutTree.taggedLit _ _, .reflOld (by simp only [Value.operandLayout]), ?_⟩
      intro w he
      rw [ToLLBC.cases_iff] at he
      subst w
      exact ⟨_, .lit rfl rfl, .lit rfl rfl⟩
  | symbolicElim hv hv' hc ih =>
      intro ht hw
      subst hv; subst hv'
      obtain ⟨ht', hl, htransfer⟩ := ih (LayoutTree.lit _) (by trivial)
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        exact htransfer (.lit rfl (ToLLBC.cases_iff.mp he))
  | ifThenElseSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.ifThenElse rfl rfl (.base rfl rfl))) hw.1
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        exact htransfer (ToLLBC.cases_iff.mp he)
  | activatedResBorrowSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
          (hw.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        exact htransfer (ToLLBC.cases_iff.mp he)
  | activatedResLoanSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.activatedResLoan rfl rfl (.base rfl rfl)))
          (hw.read (.activatedResLoan rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        exact htransfer (ToLLBC.cases_iff.mp he)
  | lit hv hv' =>
      intro ht hw
      subst hv; subst hv'
      refine ⟨ht, .refl, ?_⟩
      intro w he
      rw [ToLLBC.cases_iff] at he
      subst w
      exact ⟨_, .lit rfl rfl, .lit rfl rfl⟩
  | fnPtr hv hv' hshape hsub hvalid =>
      intro ht hw
      subst hv; subst hv'
      obtain ⟨hwk, hcomp⟩ := (Copy.fnPtr rfl rfl hshape hsub hvalid).weak_preserves_value hD hw
      have hΔ := (ht.root.fnDeclared rfl).2
      have hwτ := hw.2.1
      have hwτ' := hwk.2.1
      simp only [Value.toBC] at hcomp
      refine ⟨?_, ?_, ?_⟩
      · intro P u hr
        cases P with
        | nil =>
            obtain rfl := hr.det (.base rfl rfl)
            refine ⟨by simpa only [Value.toBC] using hwτ', ?_, ?_, ?_, ?_⟩
            · simp only [Value.operandLayout, Value.toBC]
              exact .refl
            · intro ℓ α₀ τ₀ α τ he
              cases he
            · intro res vis ℓ α₀ α p c β₀ β f ts he
              cases he
            · intro f' τs' τ_fn' τ_fn_0' he
              cases he
              exact ⟨hwk, hΔ⟩
        | cons e P =>
            obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hc
      · simp only [Value.operandLayout]
        exact Call.compat_layout hD hwτ.arityOk hcomp
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨τs', hτs, rfl⟩ := he
        exact ⟨_, .fnPtr rfl rfl, .fnPtr rfl hτs rfl⟩
  | var hv hv' hcopy hc ih =>
      intro ht hw
      subst hv; subst hv'
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.var rfl rfl (.base rfl rfl)))
          (hw.read (.var rfl rfl (.base rfl rfl)))
      refine ⟨ht.var ht' hl, ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨w', hc', he'⟩ := htransfer he
        exact ⟨w', hc', .var rfl he'⟩
  | @shrBorrow v v' ℓ α₀ β α τ₀ τ τ' hv hv' hsub hle =>
      intro ht hw
      subst hv; subst hv'
      obtain ⟨hw₀, hcurrent⟩ := ht.root.copyView rfl
      have hnew := hsub.toCompatRec hD hw₀.toL
      have hw' := hsub.wf_fwd hD hw₀
      have hs₀ := Call.compat_layout (Δ := Δ) hD hw₀.arityOk hcurrent
      have hs' := Call.compat_layout (Δ := Δ) hD hw₀.arityOk hnew
      have hs := hs₀.symm.trans hs'
      refine ⟨LayoutTree.shrBorrow hw' hw' (.refl), ?_, ?_⟩
      · simp only [Value.operandLayout]
        exact .shrBorrow (α := none) (β := none) rfl rfl hs
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨τ_w, rfl, hAnn⟩ := he
        exact ⟨.shrBorrow ℓ τ_w, .shrBorrow rfl rfl (.refl),
          .shrBorrow rfl (hs.symm.trans hAnn) rfl⟩
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      intro ht hw
      subst hv; subst hv'
      have hi : ∀ i (h : i < vs.length),
          LayoutTree D Δ vs'[i] ∧
          BC.Compat D (vs[i].operandLayout D Δ) (vs'[i].operandLayout D Δ) ∧
          ∀ {w}, ToLLBC D Δ vs[i] w →
            ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ vs'[i] w' := by
        intro i h
        have hr : Read (.tuple vs) [.field i] vs[i] :=
          .fieldTuple rfl (List.getElem?_eq_getElem h) rfl (.base rfl rfl)
        exact ih i h (ht.read hr) (hw.read hr)
      have htrees : ∀ v' ∈ vs', LayoutTree D Δ v' := by
        intro v' hm
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hm
        exact (hi i (by omega)).1
      refine ⟨LayoutTree.tuple htrees, ?_, ?_⟩
      · simp only [Value.operandLayout]
        refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
        intro i h
        have hiv : i < vs.length := by simpa only [List.length_map] using h
        simpa only [List.getElem_map] using (hi i hiv).2.1
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨ws, rfl, he⟩ := he
        have hf : List.Forall₂
            (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
          apply List.forall₂_of_length_eq_of_get (he.length_eq.symm.trans hlen)
          intro i hiw hiv'
          have hiv : i < vs.length := by simpa only [he.length_eq] using hiw
          exact (hi i hiv).2.2 (he.get hiv hiw)
        obtain ⟨ws', hcopies, hrels⟩ := list_copy_witness hf
        refine ⟨.tuple ws', .tuple rfl rfl hcopies.length_eq ?_, ?_⟩
        · intro i h
          exact hcopies.get h (by simpa only [hcopies.length_eq] using h)
        · rw [ToLLBC.cases_iff]
          exact ⟨ws', rfl, hrels⟩
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' φ φ' hv hv' hlen hc hd hshape' hex hφ
      hlenτ hcompat hfold ih =>
      intro ht hw
      subst hv; subst hv'
      have hi : ∀ i (h : i < vs.length),
          LayoutTree D Δ vs'[i] ∧
          BC.Compat D (vs[i].operandLayout D Δ) (vs'[i].operandLayout D Δ) ∧
          ∀ {w}, ToLLBC D Δ vs[i] w →
            ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ vs'[i] w' := by
        intro i h
        have hr : Read (.adt T n cons αs? τs vs [] none φ) [.field i] vs[i] :=
          .fieldAdt rfl (List.getElem?_eq_getElem h) rfl (.base rfl rfl)
        exact ih i h (ht.read hr) (hw.read hr)
      have hcopy : Copy D Δ Γ (.adt T n cons αs? τs vs [] none φ)
          (.adt T n cons' αs'? τs' vs' [] none φ') :=
        .adt rfl rfl hlen hc hd hshape' hex hφ hlenτ hcompat hfold
      obtain ⟨hw', hbc⟩ := hcopy.weak_preserves_value hD hw
      have hsubst := Call.compat_layout (Δ := Δ) hD ht.root.bcWf.toL.arityOk hbc
      /- The copy may re-annotate the lifetime and type arguments; its layout is
         compatible with the source's since both have the declared arity and
         compatible type arguments. -/
      have hlenOp : ∀ {αs₀? : Option LLBCA.AdtHeader},
          (∀ αs θ₀, αs₀? = some (αs, θ₀) → αs.length = T_d.lifetimes.length) →
          (Value.operandLifetimes D T αs₀?).length = T_d.lifetimes.length := by
        intro αs₀? h
        cases αs₀? with
        | none =>
            have hfind : D.types.find? (·.name = T) = some T_d := hd
            simp [Value.operandLifetimes, hfind]
        | some αs => exact h αs.1 αs.2 rfl
      obtain ⟨Td, hdTd, -, hα, ht₀, -⟩ := hw.1
      have hargs := hw.2.2
      obtain rfl := hd.unique hdTd
      obtain ⟨Td', hdTd', -, hα', -⟩ := hw'.1
      obtain rfl := hd.unique hdTd'
      have hheader : BC.Compat D
          (BC.Ty.adt T ((Value.operandLifetimes D T αs?).map BC.LftVar.ofOpt) τs)
          (BC.Ty.adt T ((Value.operandLifetimes D T αs'?).map BC.LftVar.ofOpt) τs') :=
        .adt rfl rfl (by rw [hlenOp fun a θ h => (hα a θ h).1,
          hlenOp fun a θ h => (hα' a θ h).1])
          hlenτ hcompat
      have harity : (BC.Ty.adt T ((Value.operandLifetimes D T αs?).map BC.LftVar.ofOpt)
          τs).ArityOk D :=
        (BC.Ty.WellFormed.adt_iff.mpr
          ⟨⟨T_d, hd, by rw [List.length_map, hlenOp fun a θ h => (hα a θ h).1],
            ht₀.symm⟩, hargs,
            fun α hα₀ => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα₀
              cases a with
              | none => trivial
              | some a => trivial⟩).toL.arityOk
      have hlayout : BC.Compat D
          ((Value.adt T n cons αs? τs vs [] none φ).operandLayout D Δ)
          ((Value.adt T n cons' αs'? τs' vs' [] none φ').operandLayout D Δ) := by
        simp only [Value.operandLayout]
        rw [coe_list_ofOpt, coe_list_ofOpt]
        exact Call.compat_layout hD harity hheader
      refine ⟨LayoutTree.of_children ?_ ?_, hlayout, ?_⟩
      · refine ⟨hw'.toBCWF, hlayout.symm.trans (ht.root.aligned.trans hsubst), ?_,
          by intros; contradiction, by intros; contradiction⟩
        intro ℓ α₀ τ₀ α τ he
        cases he
      · intro e u hg
        cases e with
        | ifThenElse => cases hg
        | deref => simp [Value.childAt] at hg
        | loan => simp [Value.childAt] at hg
        | bot => simp [Value.childAt] at hg
        | var => simp [Value.childAt] at hg
        | cycle => simp [Value.childAt] at hg
        | field i =>
            simp only [Value.childAt] at hg
            obtain ⟨hiv', rfl⟩ := List.getElem?_eq_some_iff.mp hg
            exact (hi i (by omega)).1
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨τs₁, ws, rfl, hτs, he⟩ := he
        have hf : List.Forall₂
            (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
          apply List.forall₂_of_length_eq_of_get (he.length_eq.symm.trans hlen)
          intro i hiw hiv'
          have hiv : i < vs.length := by simpa only [he.length_eq] using hiw
          exact (hi i hiv).2.2 (he.get hiv hiw)
        obtain ⟨ws', hcopies, hrels⟩ := list_copy_witness hf
        have hτs' : List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ')
            τs' τs₁ := by
          apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hτs.length_eq)
          intro j hj hj₁
          have hj₀ : j < τs.length := by omega
          exact (Call.compat_layout hD (hargs _ (List.getElem_mem hj₀)).toL.arityOk
            (hcompat j hj₀)).symm.trans (hτs.get hj₀ hj₁)
        refine ⟨.adt T n τs₁ ws', .adt rfl rfl hcopies.length_eq ?_, ?_⟩
        · intro i h
          exact hcopies.get h (by simpa only [hcopies.length_eq] using h)
        · rw [ToLLBC.cases_iff]
          exact ⟨τs₁, ws', rfl, hτs', hrels⟩
  | @adtVariants v v' T T_d n cons αs? τs τs' vs vs' V' σ φ hv hv' hlen hc hd hcons hlenτ
      hcompat hV'len hlookupNone hσ hlens hcompats hvalid ih =>
      intro ht hw
      subst hv; subst hv'
      have hi : ∀ i (h : i < vs.length),
          LayoutTree D Δ vs'[i] ∧
          BC.Compat D (vs[i].operandLayout D Δ) (vs'[i].operandLayout D Δ) ∧
          ∀ {w}, ToLLBC D Δ vs[i] w →
            ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ vs'[i] w' := by
        intro i h
        have hr : Read (.adt T n cons αs? τs vs [] none φ) [.field i] vs[i] :=
          .fieldAdt rfl (List.getElem?_eq_getElem h) rfl (.base rfl rfl)
        exact ih i h (ht.read hr) (hw.read hr)
      have hcopy : Copy D Δ Γ (.adt T n cons αs? τs vs [] none φ) (.variants T n τs' vs' V') :=
        .adtVariants rfl rfl hlen hc hd hcons hlenτ hcompat hV'len hlookupNone hσ hlens hcompats hvalid
      obtain ⟨hw', hbc⟩ := hcopy.weak_preserves_value hD hw
      have hsubst := Call.compat_layout (Δ := Δ) hD ht.root.bcWf.toL.arityOk hbc
      /- The copy may re-annotate the lifetime and type arguments; its layout is
         compatible with the source's since both have the declared arity and
         compatible type arguments. -/
      have hlenOp : ∀ {αs₀? : Option LLBCA.AdtHeader},
          (∀ αs θ₀, αs₀? = some (αs, θ₀) → αs.length = T_d.lifetimes.length) →
          (Value.operandLifetimes D T αs₀?).length = T_d.lifetimes.length := by
        intro αs₀? h
        cases αs₀? with
        | none =>
            have hfind : D.types.find? (·.name = T) = some T_d := hd
            simp [Value.operandLifetimes, hfind]
        | some αs => exact h αs.1 αs.2 rfl
      obtain ⟨Td, hdTd, -, hα, ht₀, -⟩ := hw.1
      have hargs := hw.2.2
      obtain rfl := hd.unique hdTd
      have hα' : ∀ αs θ₀, (none : Option LLBCA.AdtHeader) = some (αs, θ₀) →
          αs.length = T_d.lifetimes.length := fun _ _ h => by cases h
      have hheader : BC.Compat D
          (BC.Ty.adt T ((Value.operandLifetimes D T αs?).map BC.LftVar.ofOpt) τs)
          (BC.Ty.adt T ((Value.operandLifetimes D T none).map BC.LftVar.ofOpt) τs') :=
        .adt rfl rfl (by rw [hlenOp fun a θ h => (hα a θ h).1, hlenOp hα']) hlenτ hcompat
      have harity : (BC.Ty.adt T ((Value.operandLifetimes D T αs?).map BC.LftVar.ofOpt)
          τs).ArityOk D :=
        (BC.Ty.WellFormed.adt_iff.mpr
          ⟨⟨T_d, hd, by rw [List.length_map, hlenOp fun a θ h => (hα a θ h).1], ht₀.symm⟩,
            hargs,
            fun α hα₀ => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα₀
              cases a with
              | none => trivial
              | some a => trivial⟩).toL.arityOk
      have hlayout : BC.Compat D
          ((Value.adt T n cons αs? τs vs [] none φ).operandLayout D Δ)
          ((Value.variants T n τs' vs' V').operandLayout D Δ) := by
        simp only [Value.operandLayout]
        rw [coe_list_ofOpt, coe_list_ofOpt]
        exact Call.compat_layout hD harity hheader
      refine ⟨LayoutTree.of_children ?_ ?_, hlayout, ?_⟩
      · refine ⟨hw'.toBCWF, hlayout.symm.trans (ht.root.aligned.trans hsubst), ?_,
          by intros; contradiction, by intros; contradiction⟩
        intro ℓ α₀ τ₀ α τ he
        cases he
      · intro e u hg
        cases e with
        | ifThenElse => cases hg
        | deref => simp [Value.childAt] at hg
        | loan => simp [Value.childAt] at hg
        | bot => simp [Value.childAt] at hg
        | var => simp [Value.childAt] at hg
        | cycle => simp [Value.childAt] at hg
        | field i =>
            simp only [Value.childAt] at hg
            obtain ⟨hiv', rfl⟩ := List.getElem?_eq_some_iff.mp hg
            exact (hi i (by omega)).1
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨τs₁, ws, rfl, hτs, he⟩ := he
        have hf : List.Forall₂
            (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
          apply List.forall₂_of_length_eq_of_get (he.length_eq.symm.trans hlen)
          intro i hiw hiv'
          have hiv : i < vs.length := by simpa only [he.length_eq] using hiw
          exact (hi i hiv).2.2 (he.get hiv hiw)
        obtain ⟨ws', hcopies, hrels⟩ := list_copy_witness hf
        have hτs' : List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ')
            τs' τs₁ := by
          apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hτs.length_eq)
          intro j hj hj₁
          have hj₀ : j < τs.length := by omega
          exact (Call.compat_layout hD (hargs _ (List.getElem_mem hj₀)).toL.arityOk
            (hcompat j hj₀)).symm.trans (hτs.get hj₀ hj₁)
        refine ⟨.adt T n τs₁ ws', .adt rfl rfl hcopies.length_eq ?_, ?_⟩
        · intro i h
          exact hcopies.get h (by simpa only [hcopies.length_eq] using h)
        · rw [ToLLBC.cases_iff]
          exact ⟨τs₁, ws', rfl, hτs', hrels⟩
  | variantsSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ := ih (ht.variants_cons hD hΔc hw) hw.variants_cons.1
      refine ⟨ht', by simpa only [Value.operandLayout] using hl, ?_⟩
      intro w he
      exact htransfer (ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp he))
  | shrLoan hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.shrLoan rfl rfl (.base rfl rfl)))
          (hw.read (.shrLoan rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        obtain ⟨wc, rfl, he⟩ := he
        obtain ⟨w', hc', he'⟩ := htransfer he
        exact ⟨w', .shrLoan rfl hc', he'⟩
  | virtualMutLoanSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
          (hw.read (.virtualMutLoan rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        exact htransfer he
  | fakeMutLoanSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
          (hw.read (.fakeMutLoan rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        exact htransfer he
  | deadMutBorrowSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.deadMutBorrow rfl rfl (.base rfl rfl)))
          (hw.read (.deadMutBorrow rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        exact htransfer he
  | deadShrBorrowSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.deadShrBorrow rfl rfl (.base rfl rfl)))
          (hw.read (.deadShrBorrow rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        exact htransfer he
  | botSkip hv hc ih =>
      intro ht hw
      subst hv
      obtain ⟨ht', hl, htransfer⟩ :=
        ih (ht.read (.bot rfl rfl (.base rfl rfl)))
          (hw.read (.bot rfl rfl (.base rfl rfl)))
      refine ⟨ht', ?_, ?_⟩
      · simpa only [Value.operandLayout] using hl
      · intro w he
        rw [ToLLBC.cases_iff] at he
        exact htransfer he

def EnvLayout (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  ∀ {π v}, EnvRead Ω π v → LayoutFacts D Δ v

theorem EnvLayout.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π : Path} {v : Value}
    (h : EnvLayout D Δ Ω) (hr : EnvRead Ω π v) : LayoutTree D Δ v := by
  intro Q u hu
  exact h (hr.append hu)

theorem EnvLayout.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : LLBC.SimInv D Δ Γ Ω) : EnvLayout D Δ Ω := by
  intro π v hr
  exact LayoutFacts.of_weak h.1.declsWf h.1.tyVarsWf (h.1.read hr)

theorem EnvLayout.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : EnvLayout D Δ Ω) (hv : LayoutTree D Δ v) : EnvLayout D Δ (Env.consAnon v Ω) := by
  intro π u hr
  obtain ⟨i, P⟩ := π
  cases i with
  | zero => exact hv (consAnon_envRead_zero.mp hr)
  | succ i => exact h (consAnon_envRead_succ.mp hr)

theorem EnvLayout.tail {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : EnvLayout D Δ (Env.consAnon v Ω)) : EnvLayout D Δ Ω := by
  intro π u hr
  exact h (consAnon_envRead_succ.mpr hr)

theorem env_write_read_cases {Ω Ω' : Env} {π ρ : Path} {new u : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω' ρ u) :
    (∃ R, ρ = π ++ R ∧ Read new R u) ∨
    (∃ before, EnvRead Ω ρ before ∧
      (u = before ∨ ∃ R, π = ρ ++ R ∧ Write before R new u)) := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  by_cases hp : (⟨i, P⟩ : Path).IsPrefix ⟨j, Q⟩
  · obtain ⟨hij, R, hR⟩ := hp
    simp only at hij hR
    subst j; subst Q
    exact Or.inl ⟨R, rfl, hw.read_append.mp hr⟩
  · by_cases hq : (⟨j, Q⟩ : Path).IsPrefix ⟨i, P⟩
    · obtain ⟨hji, R, hR⟩ := hq
      simp only at hji hR
      subst i; subst P
      obtain ⟨before, after, hb, hi, ho⟩ := hw.split
      have ha : EnvRead Ω' ⟨j, Q⟩ after := by
        simpa only [List.append_nil] using ho.read_append.mpr (Read.base (projs := []) rfl rfl)
      have he := hr.det ha
      subst after
      exact Or.inr ⟨before, hb, Or.inr ⟨R, rfl, hi⟩⟩
    · exact Or.inr ⟨u, (hw.read_disjoint ⟨hp, hq⟩).mp hr, Or.inl rfl⟩

theorem EnvLayout.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} (hD : D.WellFormed)
    (h : EnvLayout D Δ Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hn : LayoutTree D Δ new) (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) : EnvLayout D Δ Ω' := by
  intro ρ u hu
  rcases env_write_read_cases hw hu with ⟨R, he, hi⟩ | ⟨before, hb, he | ⟨R, he, hi⟩⟩
  · exact hn hi
  · subst u
    exact h hb
  · subst π
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have heq := hm.det hb
    subst mid
    exact LayoutFacts.write hD hi hrest (h.read hb) hn.root hc

theorem relocated_read_origin {Ω Ω' : Env} {π ρ : Path} {v u : Value} {τ : BC.Ty}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hu : EnvRead (Env.consAnon v Ω') ρ u) (hn : u ≠ .bot none τ) :
    ∃ source before, Relocated π.pos π.projs source ρ ∧ EnvRead Ω source before ∧
      (u = before ∨ ∃ Q, Write before Q (.bot none τ) u) := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  cases j with
  | zero =>
      have hu' := consAnon_envRead_zero.mp hu
      exact ⟨⟨i, P ++ Q⟩, u, Or.inr ⟨rfl, Q, rfl, rfl⟩, hr.append hu', Or.inl rfl⟩
  | succ j =>
      have hu' := consAnon_envRead_succ.mp hu
      rcases env_write_read_cases hw hu' with ⟨R, he, hR⟩ | ⟨before, hb, he | ⟨R, he, hi⟩⟩
      · exact (hn (OperandSafety.read_bottom hR).2).elim
      · exact ⟨⟨j, Q⟩, before, Or.inl rfl, hb, Or.inl he⟩
      · exact ⟨⟨j, Q⟩, before, Or.inl rfl, hb, Or.inr ⟨R, hi⟩⟩

theorem relocated_read_injective {Ω Ω' : Env} {π source ρ₀ ρ₁ : Path}
    {v u₀ u₁ : Value} {τ : BC.Ty}
    (hw : EnvWrite Ω π (.bot none τ) Ω')
    (h₀ : Relocated π.pos π.projs source ρ₀) (h₁ : Relocated π.pos π.projs source ρ₁)
    (hr₀ : EnvRead (Env.consAnon v Ω') ρ₀ u₀) (hr₁ : EnvRead (Env.consAnon v Ω') ρ₁ u₁)
    (hn₀ : u₀ ≠ .bot none τ) (hn₁ : u₁ ≠ .bot none τ) : ρ₀ = ρ₁ := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := source
  rcases h₀ with rfl | ⟨hj, R, hQ, rfl⟩
  · rcases h₁ with rfl | ⟨hj, R, hQ, rfl⟩
    · rfl
    · simp only at hj hQ
      subst j; subst Q
      have hr := hw.read_append.mp (consAnon_envRead_succ.mp hr₀)
      exact (hn₀ (OperandSafety.read_bottom hr).2).elim
  · rcases h₁ with rfl | ⟨hj', R', hQ', rfl⟩
    · simp only at hj hQ
      subst j; subst Q
      have hr := hw.read_append.mp (consAnon_envRead_succ.mp hr₁)
      exact (hn₁ (OperandSafety.read_bottom hr).2).elim
    · have he : R = R' := List.append_cancel_left (hQ.symm.trans hQ')
      subst R'
      rfl

theorem relocated_cmb {Ω Ω' : Env} {π ρ : Path} {v body : Value} {τ : BC.Ty}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {K : Value → Prop}
    (hK : ∀ {u u' Q}, Write u Q (.bot none τ) u' → K u → K u')
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hb : EnvRead Ω ρ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body)) (hk : K body) :
    ∃ ρ' body', EnvRead (Env.consAnon v Ω') ρ' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body') ∧
      K body' := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  by_cases hp : (⟨i, P⟩ : Path).IsPrefix ⟨j, Q⟩
  · obtain ⟨hij, R, hR⟩ := hp
    simp only at hij hR
    subst j; subst Q
    obtain ⟨mid, hm, hrest⟩ := hb.split
    have he := hm.det hr
    subst mid
    exact ⟨⟨0, R⟩, body, consAnon_envRead_zero.mpr hrest, hk⟩
  · by_cases hq : (⟨j, Q⟩ : Path).IsPrefix ⟨i, P⟩
    · obtain ⟨hji, R, hR⟩ := hq
      simp only at hji hR
      subst i; subst P
      have hne : R ≠ [] := by
        intro he
        subst R
        exact hp ⟨rfl, by simp⟩
      obtain ⟨before, after, hbefore, hi, ho⟩ := hw.split
      have he := hbefore.det hb
      subst before
      have ha : EnvRead (Env.consAnon v Ω') ⟨j + 1, Q⟩ after := by
        apply consAnon_envRead_succ.mpr
        simpa only [List.append_nil] using ho.read_append.mpr (Read.base (projs := []) rfl rfl)
      cases hi with
      | ifThenElse hv => cases hv
      | base hP hout => exact (hne hP).elim
      | var hv => cases hv
      | derefBox hv => cases hv
      | derefMutBorrow hv => cases hv
      | cyclicMutBorrow hv hP hout hi =>
          injection hv with hℓ hA hβ hp₀ hp hc₀ hc hvbody
          subst hℓ; subst hA; subst hβ; subst hp₀; subst hp; subst hc₀; subst hc; subst hvbody
          subst after
          exact ⟨⟨j + 1, Q⟩, _, ha, hK hi hk⟩
      | pinnedMutBorrow hv => cases hv
      | virtualMutLoan hv => cases hv
      | fakeMutLoan hv => cases hv
      | activatedResBorrow hv | activatedResLoan hv | resLoan hv | cyclicResLoan hv => cases hv
      | bot hv => cases hv
      | deadMutBorrow hv => cases hv
      | deadShrBorrow hv => cases hv
      | shrLoan hv => cases hv
      | fieldTuple hv => cases hv
      | fieldAdt hv => cases hv
      | fieldVariants hv => cases hv
    · exact ⟨⟨j + 1, Q⟩, body, consAnon_envRead_succ.mpr ((hw.read_disjoint ⟨hp, hq⟩).mpr hb), hk⟩

theorem facts_relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (h : OperandSafety.Facts D Δ Γ Ω) (hr : EnvRead Ω π v)
    (hw : EnvWrite Ω π (.bot none τ) Ω') : OperandSafety.Facts D Δ Γ (Env.consAnon v Ω') := by
  apply OperandSafety.Facts.intro
  · intro ρ ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hb
    obtain ⟨source, before, hrel, hb₀, he | ⟨Q, hi⟩⟩ :=
      relocated_read_origin hr hw hb (by intro he; cases he)
    · subst before
      exact h.cmb_safe hb₀
    · obtain ⟨body₀, Q₀, he, hi₀⟩ := OperandSafety.write_cyclicBorrow_origin hi
      subst before
      exact OperandSafety.write_wrapperSafe hi₀ (OperandSafety.moveShape_bottom τ) (h.cmb_safe hb₀)
  · intro ρ vis ℓ A τ_f ts hl hf
    obtain ⟨source, before, hrel, hl₀, he | ⟨Q, hi⟩⟩ :=
      relocated_read_origin hr hw hl (by intro he; cases he)
    · subst before
      obtain ⟨ρ_b, β, τ_p_0, τ_p, τ_c_0, τ_c, body, hb, hs⟩ := h.cml_shape hl₀ hf
      obtain ⟨ρ'_b, body', hb', hs'⟩ :=
        relocated_cmb (fun h => OperandSafety.write_moveShape h (OperandSafety.moveShape_bottom τ))
          hr hw hb hs
      exact ⟨ρ'_b, β, τ_p_0, τ_p, τ_c_0, τ_c, body', hb', hs'⟩
    · exact (OperandSafety.write_cyclicLoan_false hi).elim
  · intro ρ vis ℓ body hl ρ_b α₀ τ₀ α τ_b hb
    obtain ⟨source_l, before_l, hrel_l, hl₀, he_l⟩ :=
      relocated_read_origin hr hw hl (by intro he; cases he)
    have hl_old : ∃ body₀, EnvRead Ω source_l (.shrLoan vis ℓ none body₀) := by
      rcases he_l with he | ⟨Q, hi⟩
      · subst before_l
        exact ⟨body, hl₀⟩
      · obtain ⟨body₀, he⟩ := OperandSafety.write_sharedLoan_origin hi
        subst before_l
        exact ⟨body₀, hl₀⟩
    obtain ⟨body₀, hl_old⟩ := hl_old
    obtain ⟨source_b, before_b, hrel_b, hb₀, he_b | ⟨Q, hi⟩⟩ :=
      relocated_read_origin hr hw hb (by intro he; cases he)
    · subst before_b
      exact h.no_sharedBorrow hl_old hb₀
    · exact OperandSafety.write_sharedBorrow_false hi
  · intro ρ₀ ρ₁ ℓ u₀ u₁ hu₀ hu₁ hi₀ hi₁
    have hn₀ : u₀ ≠ .bot none τ := by
      intro he
      subst u₀
      simp [Value.loanId] at hi₀
    have hn₁ : u₁ ≠ .bot none τ := by
      intro he
      subst u₁
      simp [Value.loanId] at hi₁
    obtain ⟨source₀, before₀, hrel₀, hb₀, he₀⟩ := relocated_read_origin hr hw hu₀ hn₀
    obtain ⟨source₁, before₁, hrel₁, hb₁, he₁⟩ := relocated_read_origin hr hw hu₁ hn₁
    have hid₀ : before₀.loanId = some ℓ := by
      rcases he₀ with he | ⟨Q, hi⟩
      · exact he ▸ hi₀
      · exact OperandSafety.write_loan_origin hi hi₀
    have hid₁ : before₁.loanId = some ℓ := by
      rcases he₁ with he | ⟨Q, hi⟩
      · exact he ▸ hi₁
      · exact OperandSafety.write_loan_origin hi hi₁
    have he := h.loan_unique hb₀ hb₁ hid₀ hid₁
    subst source₁
    exact (relocated_read_injective hw hrel₀ hrel₁ hu₀ hu₁ hn₀ hn₁).symm

theorem mutable_relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (h : OperandSafety.MutableEnv D Δ Γ Ω) (hr : EnvRead Ω π v)
    (hw : EnvWrite Ω π (.bot none τ) Ω') (hv : OperandSafety.Mutable D Δ Γ v) :
    OperandSafety.MutableEnv D Δ Γ (Env.consAnon v Ω') := by
  refine ⟨?_, ?_, ?_⟩
  · intro i u hl
    cases i with
    | zero =>
        simp only [consAnon_lookup_zero, Option.some.injEq] at hl
        subst u
        exact hv
    | succ i =>
        simp only [consAnon_lookup_succ] at hl
        cases hw with
        | @base root out hlook hwrite hΩ =>
            subst Ω'
            by_cases hi : π.pos = i
            · subst i
              have he := Option.some.inj ((Env.lookup_update_self hlook).symm.trans hl)
              subst u
              exact OperandSafety.Mutable.write hwrite (OperandSafety.moveShape_bottom τ)
                (OperandSafety.Mutable.bot τ) (h.root hlook)
            · rw [Env.lookup_update_ne hi] at hl
              exact h.root hl
  · intro ρ ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hb
    obtain ⟨source, before, hrel, hb₀, he | ⟨Q, hi⟩⟩ :=
      relocated_read_origin hr hw hb (by intro he; cases he)
    · subst before
      exact h.cmb hb₀
    · obtain ⟨body₀, Q₀, he, hi₀⟩ := OperandSafety.write_cyclicBorrow_origin hi
      subst before
      exact OperandSafety.Mutable.write hi₀ (OperandSafety.moveShape_bottom τ)
        (OperandSafety.Mutable.bot τ) (h.cmb hb₀)
  · intro ρ vis ℓ A β₀ β tf ts body hb
    obtain ⟨source, before, hrel, hb₀, he | ⟨Q, hi⟩⟩ :=
      relocated_read_origin hr hw hb (by intro he; cases he)
    · subst before
      exact h.crl hb₀
    · cases hi with
      | ifThenElse hv hp ho hi => cases ho
      | cyclicResLoan he hp ho hi =>
          cases ho
          subst before
          exact OperandSafety.Mutable.write hi (OperandSafety.moveShape_bottom τ)
            (OperandSafety.Mutable.bot τ) (h.crl hb₀)
      | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
      | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
      | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho
      | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | resLoan hv hp ho
      | shrLoan hv hp ho | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
      | fieldVariants hv hg hp ho => cases ho

private theorem copied_loan_tail {Ω : Env} {v u : Value} {ρ : Path} {ℓ : LoanId}
    (h : OperandSafety.Copied v) (hr : EnvRead (Env.consAnon v Ω) ρ u)
    (hi : u.loanId = some ℓ) :
    ∃ σ, ρ = ⟨σ.pos + 1, σ.projs⟩ ∧ EnvRead Ω σ u := by
  obtain ⟨i, P⟩ := ρ
  cases i with
  | zero =>
      have hn := (h.read (consAnon_envRead_zero.mp hr)).loanId
      rw [hn] at hi
      cases hi
  | succ i => exact ⟨⟨i, P⟩, rfl, consAnon_envRead_succ.mp hr⟩

private theorem copied_cmb_tail {Ω : Env} {v body : Value} {ρ : Path}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (h : OperandSafety.Copied v)
    (hr : EnvRead (Env.consAnon v Ω) ρ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body)) :
    ∃ σ, EnvRead Ω σ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body) := by
  obtain ⟨i, P⟩ := ρ
  cases i with
  | zero => exact (h.no_cmb (consAnon_envRead_zero.mp hr)).elim
  | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hr⟩

theorem facts_cons_copied {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : OperandSafety.Facts D Δ Γ Ω)
    (hv : OperandSafety.Copied v)
    (hb : ∀ {Q ℓ α₀ τ₀ α τ}, Read v Q (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ π β₀ σ₀ β σ, EnvRead Ω π (.shrBorrow ℓ β₀ σ₀ β σ)) :
    OperandSafety.Facts D Δ Γ (Env.consAnon v Ω) := by
  apply OperandSafety.Facts.intro
  · intro ρ ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hr
    obtain ⟨σ, hs⟩ := copied_cmb_tail hv hr
    exact h.cmb_safe hs
  · intro ρ vis ℓ A τ_f ts hr hf
    obtain ⟨σ, he, hs⟩ := copied_loan_tail hv hr rfl
    obtain ⟨σ_b, β, τ_p_0, τ_p, τ_c_0, τ_c, body, hr_b, hm⟩ := h.cml_shape hs hf
    exact ⟨⟨σ_b.pos + 1, σ_b.projs⟩, β, τ_p_0, τ_p, τ_c_0, τ_c, body, consAnon_envRead_succ.mpr hr_b, hm⟩
  · intro ρ vis ℓ body hr ρ_b α₀ τ₀ α τ hs
    obtain ⟨σ_l, he, hl⟩ := copied_loan_tail hv hr rfl
    obtain ⟨i, Q⟩ := ρ_b
    cases i with
    | zero =>
        obtain ⟨σ_b, β₀, σ₀, β, σ, hs₀⟩ := hb (consAnon_envRead_zero.mp hs)
        exact h.no_sharedBorrow hl hs₀
    | succ i => exact h.no_sharedBorrow hl (consAnon_envRead_succ.mp hs)
  · intro ρ₀ ρ₁ ℓ u₀ u₁ hr₀ hr₁ hi₀ hi₁
    obtain ⟨σ₀, he₀, hs₀⟩ := copied_loan_tail hv hr₀ hi₀
    obtain ⟨σ₁, he₁, hs₁⟩ := copied_loan_tail hv hr₁ hi₁
    have he := h.loan_unique hs₀ hs₁ hi₀ hi₁
    subst σ₁
    exact he₁.trans he₀.symm

theorem mutable_cons_copied {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : OperandSafety.MutableEnv D Δ Γ Ω)
    (hv : OperandSafety.Copied v) : OperandSafety.MutableEnv D Δ Γ (Env.consAnon v Ω) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i u hl
    cases i with
    | zero =>
        simp only [consAnon_lookup_zero, Option.some.injEq] at hl
        subst u
        exact hv.mutable
    | succ i =>
        simp only [consAnon_lookup_succ] at hl
        exact h.root hl
  · intro ρ ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hr
    obtain ⟨σ, hs⟩ := copied_cmb_tail hv hr
    exact h.cmb hs
  · intro ρ vis ℓ A β₀ β tf ts body hr
    obtain ⟨σ, he, hs⟩ := copied_loan_tail hv hr rfl
    exact h.crl hs

private theorem owners_none_of_children {v : Value}
    (hh : v.loanId = none ∧ v.mutBorrowId = none)
    (hc : ∀ {e u}, v.childAt e = some u →
      ∀ {Q w}, Read u Q w → w.loanId = none ∧ w.mutBorrowId = none) :
    ∀ {P w}, Read v P w → w.loanId = none ∧ w.mutBorrowId = none := by
  intro P w hr
  cases P with
  | nil =>
      cases hr.det (.base rfl rfl)
      exact hh
  | cons e P =>
      obtain ⟨u, hg, hi⟩ := Read.cons_iff.mp hr
      exact hc hg hi

private theorem copy_runtime_guards {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') :
    OperandSafety.Mutable D Δ Γ' v' ∧
      (∀ {P u}, Read v' P u → u.loanId = none ∧ u.mutBorrowId = none) := by
  induction h with
  | lit hv ht | literalValue hv ht | shrBorrow hv ht | fnPtr hv ht =>
      subst ht
      refine ⟨by simp [OperandSafety.Mutable, wrapperSafe], owners_none_of_children ⟨rfl, rfl⟩ ?_⟩
      intro e u he
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases he
  | var hv ht hcopy hc ih =>
      subst ht
      refine ⟨?_, owners_none_of_children ⟨rfl, rfl⟩ ?_⟩
      · rw [OperandSafety.Mutable.eq_def]
        refine ⟨?_, trivial⟩
        simpa only [OperandSafety.WrapperSafe, wrapperSafe] using ih.1.wrapper
      · intro e u he
        cases e with
        | var => cases he; exact ih.2
        | deref | loan | cycle | bot | field | ifThenElse => cases he
  | ifThenElse hv ht hc hcompat hvalid ih =>
      subst ht
      refine ⟨?_, owners_none_of_children ⟨rfl, rfl⟩ ?_⟩
      · rw [OperandSafety.Mutable.eq_def]
        exact ⟨by simp only [wrapperSafe], ih.1⟩
      · intro e u he
        cases e with
        | ifThenElse => cases he; exact ih.2
        | var | deref | loan | cycle | bot | field => cases he
  | @tuple v v' vs vs' hv ht hlen hc ih =>
      subst ht
      have hg : ∀ u ∈ vs', OperandSafety.Mutable D Δ Γ' u ∧
          (∀ {P w}, Read u P w → w.loanId = none ∧ w.mutBorrowId = none) := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact ih i (by omega)
      refine ⟨OperandSafety.Mutable.tuple (fun u hu => (hg u hu).1),
        owners_none_of_children ⟨rfl, rfl⟩ ?_⟩
      intro e u he
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          exact (hg u (List.mem_of_getElem? he)).2
      | var | deref | loan | cycle | bot | ifThenElse => cases he
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' φ φ' hv ht hlen hc _ _ _ _ _ _ _ ih =>
      subst ht
      have hg : ∀ u ∈ vs', OperandSafety.Mutable D Δ Γ' u ∧
          (∀ {P w}, Read u P w → w.loanId = none ∧ w.mutBorrowId = none) := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact ih i (by omega)
      refine ⟨OperandSafety.Mutable.adt (fun u hu => (hg u hu).1),
        owners_none_of_children ⟨rfl, rfl⟩ ?_⟩
      intro e u he
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          exact (hg u (List.mem_of_getElem? he)).2
      | var | deref | loan | cycle | bot | ifThenElse => cases he
  | @adtVariants v v' T T_d n cons αs? τs τs' vs vs' V' σ φ hv ht hlen hc _ _ _ _ _ _ _ _ _ _ ih =>
      subst ht
      have hg : ∀ u ∈ vs', OperandSafety.Mutable D Δ Γ' u ∧
          (∀ {P w}, Read u P w → w.loanId = none ∧ w.mutBorrowId = none) := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact ih i (by omega)
      refine ⟨OperandSafety.Mutable.variants (fun u hu => (hg u hu).1),
        owners_none_of_children ⟨rfl, rfl⟩ ?_⟩
      intro e u he
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          exact (hg u (List.mem_of_getElem? he)).2
      | var | deref | loan | cycle | bot | ifThenElse => cases he
  | shrLoan hv hc ih | virtualMutLoanSkip hv hc ih | fakeMutLoanSkip hv hc ih
  | botSkip hv hc ih | deadMutBorrowSkip hv hc ih | deadShrBorrowSkip hv hc ih
  | activatedResBorrowSkip hv hc ih | activatedResLoanSkip hv hc ih
  | ifThenElseSkip hv hc ih | variantsSkip hv hc ih => exact ih
  | symbolicElim hv ht hc ih =>
      subst ht
      exact ih

structure Context (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  declsWf : D.WellFormed
  layout : EnvLayout D Δ Ω
  runtime : OperandSafety.Facts D Δ Γ Ω
  mutable : OperandSafety.MutableEnv D Δ Γ Ω

theorem Context.lit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Context D Δ Γ Ω) (lv : Literal) : Context D Δ Γ (Env.consAnon (.lit none lv) Ω) := by
  have hcopy := OperandSafety.copied_lit lv
  refine ⟨h.declsWf, EnvLayout.cons h.layout (LayoutTree.lit lv), ?_, mutable_cons_copied h.mutable hcopy⟩
  apply facts_cons_copied h.runtime hcopy
  intro Q ℓ α₀ τ₀ α τ hr
  have he := (OperandSafety.read_leaf_self (by intro e; simp [Value.childAt]) hr).2
  cases he

theorem Context.copy {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γc : BC.LftCtx}
    {Ω : Env} {π : Path} {v v' : Value}
    (h : Context D Δ Γ Ω) (hr : EnvRead Ω π v) (hc : Copy D Δ Γc v v')
    (hw : v.WeakWellFormed D Δ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    Context D Δ Γ (Env.consAnon v' Ω) := by
  have ht : LayoutTree D Δ v' := (copy_preserves h.declsWf hc (by types_closed) (EnvLayout.read h.layout hr) hw).1
  obtain ⟨hmutable, howners⟩ := copy_runtime_guards (Γ' := Γ) hc
  have loanTail {ρ u ℓ} (hu : EnvRead (Env.consAnon v' Ω) ρ u)
      (hi : u.loanId = some ℓ) :
      ∃ σ, ρ = ⟨σ.pos + 1, σ.projs⟩ ∧ EnvRead Ω σ u := by
    obtain ⟨i, P⟩ := ρ
    cases i with
    | zero =>
        rw [(howners (consAnon_envRead_zero.mp hu)).1] at hi
        cases hi
    | succ i => exact ⟨⟨i, P⟩, rfl, consAnon_envRead_succ.mp hu⟩
  have cmbTail {ρ ℓ Α_c β p₀ p c₀ c body}
      (hu : EnvRead (Env.consAnon v' Ω) ρ (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c body)) :
      ∃ σ, EnvRead Ω σ (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c body) := by
    obtain ⟨i, P⟩ := ρ
    cases i with
    | zero =>
        have hn := (howners (consAnon_envRead_zero.mp hu)).2
        cases hn
    | succ i => exact ⟨⟨i, P⟩, consAnon_envRead_succ.mp hu⟩
  refine ⟨h.declsWf, EnvLayout.cons h.layout ht, ?_, ?_⟩
  · apply OperandSafety.Facts.intro
    · intro ρ ℓ A β p₀ p c₀ c body hu
      obtain ⟨σ, hs⟩ := cmbTail hu
      exact h.runtime.cmb_safe hs
    · intro ρ vis ℓ A f ts hu hf
      obtain ⟨σ, he, hs⟩ := loanTail hu rfl
      obtain ⟨σ_b, β, p₀, p, c₀, c, body, hb, hm⟩ := h.runtime.cml_shape hs hf
      exact ⟨⟨σ_b.pos + 1, σ_b.projs⟩, β, p₀, p, c₀, c, body, consAnon_envRead_succ.mpr hb, hm⟩
    · intro ρ vis ℓ body hu ρ_b α₀ τ₀ α τ hb
      obtain ⟨σ_l, he, hs⟩ := loanTail hu rfl
      obtain ⟨i, Q⟩ := ρ_b
      cases i with
      | zero =>
          obtain ⟨R, β₀, σ₀, β, σ, hb₀⟩ :=
            OperandSafety.copied_borrow_origin hc (consAnon_envRead_zero.mp hb)
          exact h.runtime.no_sharedBorrow hs (hr.append hb₀)
      | succ i => exact h.runtime.no_sharedBorrow hs (consAnon_envRead_succ.mp hb)
    · intro ρ₀ ρ₁ ℓ u₀ u₁ hu₀ hu₁ hi₀ hi₁
      obtain ⟨σ₀, he₀, hs₀⟩ := loanTail hu₀ hi₀
      obtain ⟨σ₁, he₁, hs₁⟩ := loanTail hu₁ hi₁
      have he := h.runtime.loan_unique hs₀ hs₁ hi₀ hi₁
      subst σ₁
      exact he₁.trans he₀.symm
  · constructor
    · intro i u hu
      cases i with
      | zero =>
          simp only [consAnon_lookup_zero, Option.some.injEq] at hu
          subst u
          exact hmutable
      | succ i =>
          simp only [consAnon_lookup_succ] at hu
          exact h.mutable.root hu
    · intro ρ ℓ A β p₀ p c₀ c body hu
      obtain ⟨σ, hs⟩ := cmbTail hu
      exact h.mutable.cmb hs
    · intro ρ vis ℓ A β₀ β f ts body hu
      obtain ⟨σ, he, hs⟩ := loanTail hu rfl
      exact h.mutable.crl hs

theorem Context.move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {p : BC.Place} {v : Value} {τ : BC.Ty}
    (h : Context D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hc : BC.Compat D v.toBC τ) (hτ : τ.WellFormed D Δ.toBC)
    (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hΔc : Δ.TypesClosed := by types_closed) :
    Context D Δ Γ (Env.consAnon v Ω') := by
  have hr := place_envRead hp
  have ht : LayoutTree D Δ v := EnvLayout.read h.layout hr
  have hbot : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl)).symm
  exact ⟨h.declsWf, EnvLayout.cons (EnvLayout.write h.declsWf h.layout hr hw (LayoutTree.bot hτ) hbot) ht,
    facts_relocate h.runtime hr hw, mutable_relocate h.mutable hr hw (h.mutable.place hp)⟩

private theorem stackCorr_exists (n : Nat) (σ : Path) :
    ∃ ρ, TupleStackCorr n ρ σ := by
  obtain ⟨i, P⟩ := σ
  by_cases hi : i < n
  · refine ⟨⟨0, .field (n - 1 - i) :: P⟩, Or.inl ⟨n - 1 - i, P, by omega, rfl, ?_⟩⟩
    congr
    omega
  · refine ⟨⟨i - n + 1, P⟩, Or.inr ⟨i - n, P, rfl, ?_⟩⟩
    congr
    omega

theorem stack_read_pack_corr {vs : List Value} {agg u : Value} {Ω : Env} {σ : Path}
    (hfields : ∀ i (hi : i < vs.length), Read agg [.field i] vs[i])
    (hr : EnvRead (Env.consAnonList vs.reverse Ω) σ u) :
    ∃ ρ, TupleStackCorr vs.length ρ σ ∧ EnvRead (Env.consAnon agg Ω) ρ u := by
  obtain ⟨ρ, hc⟩ := stackCorr_exists vs.length σ
  rcases hc with ⟨i, Q, hi, rfl, rfl⟩ | ⟨k, Q, rfl, rfl⟩
  · have hirev : vs.length - 1 - i < vs.reverse.length := by simp only [List.length_reverse]; omega
    have hrev := (consAnonList_envRead_get hirev).mp hr
    have he : vs.reverse[vs.length - 1 - i] = vs[i] := by
      rw [List.getElem_reverse]
      congr
      omega
    rw [he] at hrev
    exact ⟨⟨0, .field i :: Q⟩, Or.inl ⟨i, Q, hi, rfl, rfl⟩,
      consAnon_envRead_zero.mpr ((hfields i hi).append hrev)⟩
  · have ht : EnvRead Ω ⟨k, Q⟩ u := by
      apply (consAnonList_envRead_shift (held := vs.reverse)).mp
      simpa only [List.length_reverse, Nat.add_comm] using hr
    exact ⟨⟨k + 1, Q⟩, Or.inr ⟨k, Q, rfl, rfl⟩, consAnon_envRead_succ.mpr ht⟩

theorem stack_read_pack {vs : List Value} {agg u : Value} {Ω : Env} {σ : Path}
    (hfields : ∀ i (hi : i < vs.length), Read agg [.field i] vs[i])
    (hr : EnvRead (Env.consAnonList vs.reverse Ω) σ u) :
    ∃ ρ, EnvRead (Env.consAnon agg Ω) ρ u := by
  obtain ⟨ρ, hc, hr'⟩ := stack_read_pack_corr hfields hr
  exact ⟨ρ, hr'⟩

private theorem mutable_root_read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} (h : OperandSafety.MutableEnv D Δ Γ Ω)
    (hr : EnvRead Ω ⟨i, []⟩ v) : OperandSafety.Mutable D Δ Γ v := by
  cases hr with
  | base hl hr =>
      have he := hr.det (.base rfl rfl)
      subst v
      exact h.root hl

theorem Context.held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {vs : List Value} (h : Context D Δ Γ (Env.consAnonList vs.reverse Ω)) :
    ∀ v ∈ vs, LayoutTree D Δ v ∧ OperandSafety.Mutable D Δ Γ v := by
  intro v hm
  have hmem : v ∈ vs.reverse := by simpa only [List.mem_reverse] using hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hr : EnvRead (Env.consAnonList vs.reverse Ω) ⟨i, []⟩ vs.reverse[i] :=
    (consAnonList_envRead_get hi).mpr (.base rfl rfl)
  exact ⟨EnvLayout.read h.layout hr, mutable_root_read h.mutable hr⟩

theorem Context.pack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {vs : List Value} {agg : Value}
    (h : Context D Δ Γ (Env.consAnonList vs.reverse Ω))
    (ht : LayoutTree D Δ agg) (hm : OperandSafety.Mutable D Δ Γ agg)
    (hloan : agg.loanId = none)
    (hcmb : ∀ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body, agg ≠ .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body)
    (hsb : ∀ ℓ α₀ τ₀ α τ, agg ≠ .shrBorrow ℓ α₀ τ₀ α τ)
    (hback : ∀ {ρ u}, EnvRead (Env.consAnon agg Ω) ρ u → u ≠ agg →
      ∃ σ, TupleStackCorr vs.length ρ σ ∧ EnvRead (Env.consAnonList vs.reverse Ω) σ u)
    (hforward : ∀ {σ u}, EnvRead (Env.consAnonList vs.reverse Ω) σ u →
      ∃ ρ, EnvRead (Env.consAnon agg Ω) ρ u) : Context D Δ Γ (Env.consAnon agg Ω) := by
  have hne : ∀ {u ℓ}, u.loanId = some ℓ → u ≠ agg := by
    intro u ℓ hi he
    subst u
    rw [hloan] at hi
    cases hi
  refine ⟨h.declsWf, ?_, ?_, ?_⟩
  · intro ρ u hr
    obtain ⟨i, P⟩ := ρ
    cases i with
    | zero => exact ht (consAnon_envRead_zero.mp hr)
    | succ i =>
        have hb := consAnon_envRead_succ.mp hr
        exact h.layout (consAnonList_envRead_shift.mpr hb)
  · apply OperandSafety.Facts.intro
    · intro ρ ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hr
      obtain ⟨σ, hc, hs⟩ := hback hr (fun he => hcmb _ _ _ _ _ _ _ _ he.symm)
      exact h.runtime.cmb_safe hs
    · intro ρ vis ℓ A τ_f ts hr hf
      obtain ⟨σ, hc, hs⟩ := hback hr (hne rfl)
      obtain ⟨σ_b, β, τ_p_0, τ_p, τ_c_0, τ_c, body, hb, hshape⟩ := h.runtime.cml_shape hs hf
      obtain ⟨ρ_b, hb'⟩ := hforward hb
      exact ⟨ρ_b, β, τ_p_0, τ_p, τ_c_0, τ_c, body, hb', hshape⟩
    · intro ρ vis ℓ body hr ρ_b α₀ τ₀ α τ hb
      obtain ⟨σ_l, hc_l, hl⟩ := hback hr (hne rfl)
      obtain ⟨σ_b, hc_b, hs⟩ := hback hb (fun he => hsb _ _ _ _ _ he.symm)
      exact h.runtime.no_sharedBorrow hl hs
    · intro ρ₀ ρ₁ ℓ u₀ u₁ hr₀ hr₁ hi₀ hi₁
      obtain ⟨σ₀, hc₀, hs₀⟩ := hback hr₀ (hne hi₀)
      obtain ⟨σ₁, hc₁, hs₁⟩ := hback hr₁ (hne hi₁)
      have he := h.runtime.loan_unique hs₀ hs₁ hi₀ hi₁
      subst σ₁
      exact (tupleStackCorr_inj hc₀ hc₁).symm
  · constructor
    · intro i u hl
      cases i with
      | zero =>
          simp only [consAnon_lookup_zero, Option.some.injEq] at hl
          subst u
          exact hm
      | succ i =>
          simp only [consAnon_lookup_succ] at hl
          have hr : EnvRead Ω ⟨i, []⟩ u := .base hl (.base rfl rfl)
          exact mutable_root_read h.mutable (consAnonList_envRead_shift.mpr hr)
    · intro ρ ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hr
      obtain ⟨σ, hc, hs⟩ := hback hr (fun he => hcmb _ _ _ _ _ _ _ _ he.symm)
      exact h.mutable.cmb hs
    · intro ρ vis ℓ A β₀ β tf ts body hr
      obtain ⟨σ, hc, hs⟩ := hback hr (hne rfl)
      exact h.mutable.crl hs

theorem Context.tuple {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {vs : List Value} (h : Context D Δ Γ (Env.consAnonList vs.reverse Ω)) :
    Context D Δ Γ (Env.consAnon (.tuple vs) Ω) := by
  have ht : ∀ v ∈ vs, LayoutTree D Δ v := fun v hv => (h.held v hv).1
  have hm : ∀ v ∈ vs, OperandSafety.Mutable D Δ Γ v := fun v hv => (h.held v hv).2
  apply h.pack (LayoutTree.tuple ht) (OperandSafety.Mutable.tuple hm) rfl
  · intro ℓ A β τ_p_0 τ_p τ_c_0 τ_c body he
    cases he
  · intro ℓ α₀ τ₀ α τ he
    cases he
  · exact fun hr hn => envRead_tuple_to_stack' hr hn
  · exact stack_read_pack (fun i hi => .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))

theorem LayoutTree.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) (ht : ∀ v ∈ vs, LayoutTree D Δ v)
    (hlen : vs.length = (T_d.fieldTypes n αs τs).length)
    (hf : ∀ i (hi : i < vs.length), CompatType D vs[i] (T_d.fieldTypes n αs τs)[i])
    (hΔc : Δ.TypesClosed := by types_closed) :
    LayoutTree D Δ (.adt T n true none τs vs ηs ζ φ) := by
  have hc : ∀ i (hi : i < vs.length), BC.Compat D vs[i].toBC (T_d.fieldTypes n αs τs)[i] := by
    intro i hi
    exact hf i hi
  have hfold : BC.Compat D (.cons T n τs (vs.map Value.toBC)) (.adt T αs τs) := by
    refine .consAdtOld rfl (by rw [coeLfts_eq_map]) hd
      (by simpa only [coeLfts_eq_map, List.length_map] using hα.symm)
      rfl (fun j hj => .refl) hn rfl
      (by simpa only [List.length_map] using hlen) ?_ hτ.symm
    intro i hi
    have hiv : i < vs.length := by simpa only [List.length_map] using hi
    simpa only [List.getElem_map] using hc i hiv
  have hrootL : (BC.Ty.cons T n τs (vs.map Value.toBC)).WellFormedLayout D Δ.toBC :=
    hfold.wfLayout_bwd hD (BC.Ty.WellFormedLayout.adt_iff.mpr
      ⟨⟨T_d, hd, by simpa only [coeLfts_eq_map, List.length_map] using hα, hτ⟩,
        fun τ' hτ' => (hargs τ' hτ').toLayout, fun α hα' => by
          rw [coeLfts_eq_map] at hα'
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα'
          exact BC.LftVar.closedIn_ofOpt [] a⟩)
  have hroot : (BC.Ty.cons T n τs (vs.map Value.toBC)).WellFormed D Δ.toBC :=
    hrootL.toWF
  have hfoldEmpty : BC.Compat D (.cons T n τs (vs.map Value.toBC))
      (.adt T (List.replicate T_d.lifetimes.length none) τs) :=
    hfold.trans (.adt (αs := αs) (αs' := List.replicate T_d.lifetimes.length none)
      (by rw [coeLfts_eq_map]) (by simp only [List.map_replicate, BC.LftVar.ofOpt_none])
      (by simpa using hα.symm) rfl (fun j hj => .refl))
  have hfold' := Call.compat_layout (Δ := Δ) hD hroot.arityOk hfoldEmpty
  have hlookup : D.types.find? (·.name = T) = some T_d := hd
  apply LayoutTree.of_children
  · refine ⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩
    · simpa only [Value.toBC] using hroot
    · simpa only [Value.operandLayout, Value.operandLifetimes, hlookup,
        Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Value.toBC,
        coeLfts_eq_map, List.map_replicate, BC.LftVar.ofOpt_none] using hfold'.symm
    · intro ℓ α₀ τ₀ α τ he
      cases he
  · intro e u hg
    cases e with
    | ifThenElse => cases hg
    | deref => simp [Value.childAt] at hg
    | loan => simp [Value.childAt] at hg
    | bot => simp [Value.childAt] at hg
    | var => simp [Value.childAt] at hg
    | cycle => simp [Value.childAt] at hg
    | field i =>
        simp only [Value.childAt] at hg
        exact ht u (List.mem_of_getElem? hg)

theorem Context.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value}
    (h : Context D Δ Γ (Env.consAnonList vs.reverse Ω))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hlen : vs.length = (T_d.fieldTypes n αs τs).length)
    (hf : ∀ i (hi : i < vs.length), CompatType D vs[i] (T_d.fieldTypes n αs τs)[i])
    (hΔc : Δ.TypesClosed := by types_closed) :
    Context D Δ Γ (Env.consAnon (.adt T n true none τs vs ηs ζ φ) Ω) := by
  have ht : ∀ v ∈ vs, LayoutTree D Δ v := fun v hv => (h.held v hv).1
  have hm : ∀ v ∈ vs, OperandSafety.Mutable D Δ Γ v := fun v hv => (h.held v hv).2
  apply h.pack (LayoutTree.cons h.declsWf hd hn hα hτ hargs ht hlen hf)
    (OperandSafety.Mutable.adt hm) rfl
  · intro ℓ A β τ_p_0 τ_p τ_c_0 τ_c body he
    cases he
  · intro ℓ α₀ τ₀ α τ he
    cases he
  · exact fun hr hn => envRead_cons_to_stack' hr hn
  · exact stack_read_pack (fun i hi => .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))

theorem sequence_context {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ops : List BC.Operand} {vs : List Value} {Ωs : List Env}
    (henvs : Ωs.length = ops.length + 1) (hvalues : vs.length = ops.length)
    (h₀ : Context D Δ Γ Ωs[0])
    (hstep : ∀ i (hi : i < ops.length),
      Context D Δ Γ (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      Context D Δ Γ (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1]))) :
    Context D Δ Γ (Env.consAnonList vs.reverse Ωs[ops.length]) := by
  have hstates : ∀ i (hi : i ≤ ops.length),
      Context D Δ Γ (Env.consAnonList (vs.take i).reverse Ωs[i]) := by
    intro i
    induction i with
    | zero =>
        intro hi
        simpa only [List.take_zero, List.reverse_nil, Env.consAnonList] using h₀
    | succ i ih =>
        intro hi
        have hil : i < ops.length := by omega
        have hs := hstep i hil (ih (by omega))
        have htake : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        simpa only [htake, Env.consAnonList] using hs
  have hlast := hstates ops.length le_rfl
  simpa only [← hvalues, List.take_length] using hlast

theorem Context.tail_lit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {lv : Literal} (h : Context D Δ Γ (Env.consAnon (.lit none lv) Ω)) :
    Context D Δ Γ Ω := by
  refine ⟨h.declsWf, EnvLayout.tail h.layout, ?_, ?_⟩
  · apply OperandSafety.Facts.intro
    · intro π ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hr
      exact h.runtime.cmb_safe (consAnon_envRead_succ.mpr hr)
    · intro π vis ℓ A τ_f ts hr hf
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, body, hb, hs⟩ :=
        h.runtime.cml_shape (consAnon_envRead_succ.mpr hr) hf
      obtain ⟨i, P⟩ := π_b
      cases i with
      | zero =>
          exact ((OperandSafety.copied_lit lv).no_cmb (consAnon_envRead_zero.mp hb)).elim
      | succ i =>
          exact ⟨⟨i, P⟩, β, τ_p_0, τ_p, τ_c_0, τ_c, body, consAnon_envRead_succ.mp hb, hs⟩
    · intro π vis ℓ body hr π_b α₀ τ₀ α τ hb
      exact h.runtime.no_sharedBorrow (consAnon_envRead_succ.mpr hr) (consAnon_envRead_succ.mpr hb)
    · intro π₀ π₁ ℓ v₀ v₁ hr₀ hr₁ hi₀ hi₁
      have he := h.runtime.loan_unique
        (consAnon_envRead_succ.mpr hr₀) (consAnon_envRead_succ.mpr hr₁) hi₀ hi₁
      obtain ⟨i, P⟩ := π₀
      obtain ⟨j, Q⟩ := π₁
      simpa only [Path.mk.injEq, Nat.add_right_cancel_iff] using he
  · constructor
    · intro i v hl
      have hl' : (Env.consAnon (.lit none lv) Ω).lookup (i + 1) = some v := by
        simpa only [consAnon_lookup_succ] using hl
      exact h.mutable.root hl'
    · intro π ℓ A β τ_p_0 τ_p τ_c_0 τ_c body hr
      exact h.mutable.cmb (consAnon_envRead_succ.mpr hr)
    · intro π vis ℓ A β₀ β tf ts body hr
      exact h.mutable.crl (consAnon_envRead_succ.mpr hr)

end OperandPreservation

end BorrowCheck.LLBCA

end

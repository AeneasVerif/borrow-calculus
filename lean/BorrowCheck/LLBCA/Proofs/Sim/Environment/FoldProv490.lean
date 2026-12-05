module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResInPath
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487

@[expose] public section

/-! # The fold-field typing provider (round m490B, R10.3 round I)

Proof-only (`reports/bc3-wI-m488.md` cp. 3, "the device that makes every round green"). Every
fold-site descent of the call-time realization pass is seeded with the typing of the fold's field
against its declared field type, and its rebuild re-checks the rewritten field at the same index.
Until round m490B that index was the fold's VALUE index `alphaAt ∅ root Q₀` (the field typing of
`Value.WellFormed`). This file abstracts the source of that typing:

* `Env.FoldTyping_m490B D Δ Γ Ω ι`: every field of a folded ADT read on the folded spine of a named
  binding is typed (BC view, in `Γ^Ω`) at the index `ι root Q₀` against its declared field type;
* two instances: `Env.foldTyping_wf_m490B` (the current one, `ι = alphaAt ∅`, from
  well-formedness) and `Env.foldTyping_ff_m490B` (`ι = ∅`, from R10.3 when it holds);
* the CHOSEN index `Env.foldIdx_m490B`: `∅` when R10.3 holds, the value index otherwise, with its
  typing (`Env.foldTyping_idx_m490B`), its value when R10.3 holds (`Env.foldIdx_ff_m490B`) and the
  way back to the value index (`Env.foldIdx_up_m490B`: a re-check at the chosen index is one at
  the value index, `∅` being below every index);
* at a fold site: the DERIVATION index `Env.FoldSite_m73D.ΑD` (the chosen index of the site's fold),
  beside the value index `Env.FoldSite_m73D.ΑK`. The fold-site descents carry their rebuild at
  `ΑD`; every value-index use stays at `ΑK`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m490B): **the fold-field typing provider at the index `ι`**: every field of a
    folded ADT (no existential kill) read on the folded spine of a named binding is typed, BC view
    against the declared field type in `Γ^Ω`, at the index `ι root Q₀` of the fold's position. -/
def Env.FoldTyping_m490B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (ι : Value → PathElems → BC.LftSet) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q₀ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong Q₀ →
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) → D.HasTypeDecl T T_d →
    ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (ι root Q₀) vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

section
variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}

/-- **The well-formedness instance** (the source every fold-site seed used before round m490B):
    the fields at the fold's value index. -/
theorem Env.foldTyping_wf_m490B (hs : Env.RealState_m68D D Δ Γ Ω) :
    Env.FoldTyping_m490B D Δ Γ Ω (fun root Q₀ => Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) := by
  intro i x root Q₀ T n αs θ₀ τs vs ηs φ T_d hb hQ hr hT k hk hk'
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hr (hs.1.bindingsWf _ hmem) hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, hty, -, -⟩ := hwfK
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hty
  exact hty trivial k hk hk'

/-- **The R10.3 instance**: when R10.3 holds, the fields at `∅`. -/
theorem Env.foldTyping_ff_m490B (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    Env.FoldTyping_m490B D Δ Γ Ω (fun _ _ => ∅) := by
  intro i x root Q₀ T n αs θ₀ τs vs ηs φ T_d hb hQ hr hT k hk hk'
  exact (Value.FFAR_iff_children.mp (hff.read_m487A hb hr)).1 αs θ₀ T_d rfl rfl hT k hk hk'

/-- **The chosen provider**: the fold fields are typed at the chosen index. -/
theorem Env.foldTyping_idx_m490B (hs : Env.RealState_m68D D Δ Γ Ω) :
    Env.FoldTyping_m490B D Δ Γ Ω (Env.foldIdx_m490B D Δ Γ Ω) := by
  classical
  intro i x root Q₀ T n αs θ₀ τs vs ηs φ T_d hb hQ hr hT k hk hk'
  by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω
  · simp only [Env.foldIdx_m490B, if_pos hff]
    exact Env.foldTyping_ff_m490B hff i x root Q₀ T n αs θ₀ τs vs ηs φ T_d hb hQ hr hT k hk hk'
  · simp only [Env.foldIdx_m490B, if_neg hff]
    exact Env.foldTyping_wf_m490B hs i x root Q₀ T n αs θ₀ τs vs ηs φ T_d hb hQ hr hT k hk hk'

end


namespace Env.FoldSite_m73D

variable {Ω : Env} {i : Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **The seed of a fold site**: the field typed at the derivation index. -/
theorem seed_m490B (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) F.fld.toBC F.τk :=
  Env.foldTyping_idx_m490B hs i F.x F.root F.Q₀ F.T F.n F.αs F.θ₀ F.τs F.vs F.ηs F.φ F.T_d
    F.hget F.hQ F.hrK F.hT F.k F.hk F.hk'

end Env.FoldSite_m73D

end BorrowCheck.LLBCA

end

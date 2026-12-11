module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Anchors

/-!
# Folded fields typed at the empty index, structurally (R10.3)

The structural form `Value.FFAR` of `reports/bc3-hcs-design-v17.md` R10.3
(`Value.FoldedFieldsAtEmpty`, `Sim/Environment/FoldedFieldsAtEmpty.lean`, which proves the two
forms equivalent): every folded ADT value with a header has its fields typed at the empty index
against the header's field types. It is the output clause the BC → LLBCα realization transport
(`transportSubtypeBackwardCoreHKeptF`) keeps (`Value.FFKept`, `reports/bc3-wC-m485.md` C1),
together with the number of ADT nodes (`Value.adtCount`), the transport measure's component that
funds the exact realization of a re-headed fold's fields.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
/-- Number of ADT nodes (folded or constructed) of a value. The transport realizes the fields of
    the folds it creates or re-heads exactly against their new field types: such a field has
    fewer ADT nodes than the node it sits in, while its target is not bounded by the node's. -/
def Value.adtCount : Value → Nat
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.adtCount
  | .tuple vs => Values.adtCount vs
  | .adt _ _ _ _ _ vs _ _ _ => 1 + Values.adtCount vs
  | .variants _ _ _ vs _ => 1 + Values.adtCount vs

/-- `Value.adtCount` of a list of values. -/
def Values.adtCount : List Value → Nat
  | [] => 0
  | v :: vs => v.adtCount + Values.adtCount vs
end

mutual
/-- **R10.3, structurally**: every folded ADT value with a header reachable in the value has its
    fields typed at the empty index against the header's field types, in the context
    `Γ.kill ζ` of its well-formedness clause. -/
def Value.FFAR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.FFAR D Δ Γ
  | .tuple vs => Values.FFAR D Δ Γ vs
  | .adt T n cons hd τs vs ηs ζ _ =>
      (∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl),
        cons = false → hd = some (αs, θ₀) → D.HasTypeDecl T T_d →
        ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      Values.FFAR D Δ Γ vs
  | .variants _ _ _ vs _ => Values.FFAR D Δ Γ vs

/-- `Value.FFAR` of every value of a list. -/
def Values.FFAR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.FFAR D Δ Γ ∧ Values.FFAR D Δ Γ vs
end

/-! ## R10.3 by paths (moved here from `Sim/Environment/FoldedFieldsAtEmpty.lean`, round m490B, so that
    `Sim/Environment/Invariant.lean` can import it) -/

/-- **`folded_fields_at_empty` of a value** (R10.3): every folded ADT reachable in `v` has its
    fields typed at the empty set. -/
def Value.FoldedFieldsAtEmpty (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value) :
    Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (T_d : BC.TypeDecl),
    Read v P (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) → D.HasTypeDecl T T_d →
    ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **`folded_fields_at_empty` of an environment** (R10.3): carried beside the sim carry, not a
    `sim_inv` field. -/
def Env.FoldedFieldsAtEmpty (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (held : List Value)
    (Ω : Env) : Prop :=
  ∀ p ∈ (Env.consAnonList held Ω).bindings,
    p.2.FoldedFieldsAtEmpty D Δ (Env.hctx Γ (Env.consAnonList held Ω))

/-- The folded-field typing at one node. -/
def Value.FoldedFieldsLocal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (u : Value) : Prop :=
  ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    u = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ → D.HasTypeDecl T T_d →
    ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- What the realization transport keeps of R10.3: the number of ADT nodes does not grow, and
    R10.3 of the source gives R10.3 of the target (`reports/bc3-wC-m485.md` C1). -/
def Value.FFKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v v' : Value) : Prop :=
  v'.adtCount ≤ v.adtCount ∧ (v.FFAR D Δ Γ → v'.FFAR D Δ Γ)

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

theorem Value.FFKept.refl (v : Value) : v.FFKept D Δ Γ v := ⟨Nat.le_refl _, id⟩

theorem Value.FFKept.trans {v₀ v₁ v₂ : Value} (h₁ : v₀.FFKept D Δ Γ v₁)
    (h₂ : v₁.FFKept D Δ Γ v₂) : v₀.FFKept D Δ Γ v₂ :=
  ⟨Nat.le_trans h₂.1 h₁.1, fun h => h₂.2 (h₁.2 h)⟩

theorem Values.FFAR.get {vs : List Value} (h : Values.FFAR D Δ Γ vs) :
    ∀ k (hk : k < vs.length), vs[k].FFAR D Δ Γ := by
  induction vs with
  | nil => intro k hk; simp at hk
  | cons v vs ih =>
      intro k hk
      cases k with
      | zero => exact h.1
      | succ k => exact ih h.2 k (by simpa using hk)

theorem Values.FFAR.of_get {vs : List Value} (h : ∀ k (hk : k < vs.length), vs[k].FFAR D Δ Γ) :
    Values.FFAR D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun k hk => h (k + 1) (by simpa using hk))⟩

theorem Values.adtCount_get_le (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vs[i].adtCount ≤ Values.adtCount vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => simp only [List.getElem_cons_zero, Values.adtCount]; omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.adtCount]
          have := ih i (by simpa using hi)
          omega

@[simp] theorem Values.adtCount_append (vs ws : List Value) :
    Values.adtCount (vs ++ ws) = Values.adtCount vs + Values.adtCount ws := by
  induction vs with
  | nil => simp [Values.adtCount]
  | cons v vs ih => simp only [List.cons_append, Values.adtCount, ih, Nat.add_assoc]

theorem Values.adtCount_le_of_get {vs outs : List Value} (hlen : outs.length = vs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), outs[k].adtCount ≤ vs[k].adtCount) :
    Values.adtCount outs ≤ Values.adtCount vs := by
  induction vs generalizing outs with
  | nil =>
      cases outs with
      | nil => simp [Values.adtCount]
      | cons _ _ => simp at hlen
  | cons v vs ih =>
      cases outs with
      | nil => simp at hlen
      | cons o outs =>
          simp only [Values.adtCount]
          have h0 := h 0 (by simp) (by simp)
          have h1 := ih (outs := outs) (by simpa using hlen)
            (fun k hk hk' => h (k + 1) (by simpa using hk) (by simpa using hk'))
          simp only [List.getElem_cons_zero] at h0
          omega

/-- `Value.FFKept` field by field, for two nodes with the same number of ADT wrappers above their
    fields. -/
theorem Values.FFKept.of_get {vs outs : List Value} (hlen : outs.length = vs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].FFKept D Δ Γ outs[k]) :
    Values.adtCount outs ≤ Values.adtCount vs ∧
      (Values.FFAR D Δ Γ vs → Values.FFAR D Δ Γ outs) :=
  ⟨Values.adtCount_le_of_get hlen fun k hk hk' => (h k hk hk').1, fun hF =>
    Values.FFAR.of_get fun k hk => (h k (by omega) hk).2 (hF.get k (by omega))⟩

/-- `Value.FFKept` of two ADT nodes, field by field, given the folded-field typing at `∅` of the
    target node (vacuous for a constructed target). -/
theorem Value.FFKept.adt {T T' : String} {n n' : Nat} {cons cons' : Bool}
    {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty} {vs outs : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hlen : outs.length = vs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].FFKept D Δ Γ outs[k])
    (hloc : ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl),
      cons' = false → hd' = some (αs, θ₀) → D.HasTypeDecl T' T_d →
      ∀ k (hk : k < outs.length)
        (hk' : k < (T_d.fieldTypesExists n' αs τs' (ηs'.map some)).length),
        HasType D Δ (Γ.killOpt ζ') ∅ outs[k] (T_d.fieldTypesExists n' αs τs' (ηs'.map some))[k]) :
    (Value.adt T n cons hd τs vs ηs ζ φ).FFKept D Δ Γ (.adt T' n' cons' hd' τs' outs ηs' ζ' φ') := by
  obtain ⟨hc, hF⟩ := Values.FFKept.of_get hlen h
  refine ⟨?_, fun hv => ⟨hloc, hF hv.2⟩⟩
  simp only [Value.adtCount]
  omega

end

end BorrowCheck.LLBCA

end

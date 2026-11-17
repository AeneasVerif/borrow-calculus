module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts


@[expose] public section

namespace BorrowCheck.LLBCA

/-- The actual held operand witness, with an additional proof-local property
of the complete output stack. The public simulation contract is unchanged. -/
def OpSimHeldWith (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (P : Env → Prop) (held : List Value) (Ω : Env)
    (op : BC.Operand) (τ : BC.Ty) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' v,
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ P (Env.consAnonList (v :: held) Ω')

theorem OpSimHeldWith.sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {P : Env → Prop} {held : List Value} {Ω : Env} {op : BC.Operand}
    {τ : BC.Ty} {Ω_r' : BC.Env}
    (h : OpSimHeldWith D Δ Γ P held Ω op τ Ω_r') :
    OpSimHeld D Δ Γ held Ω op τ Ω_r' := by
  obtain ⟨Ω', v, he, hi, hb, ht, hp⟩ := h
  exact ⟨Ω', v, he, hi, hb, ht⟩

/-- Proof-local construction choices for every primitive operand rule, including
both opaque and singleton literal results, and preservation under the actual
held-stack packing operations. This is not a maintained state invariant.
No composite operand witness is assumed: the simulation builds those recursively
from the BC derivation. -/
structure OperandRealization (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (P : Env → Prop) : Prop where
  move : ∀ {held Ω p τ π Ω_r'},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    BC.Env.PlaceProj Γ Ω.toBC p .mut τ π →
    τ.Moveable D Δ.toBC →
    BC.Env.Write Ω.toBC π (.bot τ) Ω_r' →
    OpSimHeldWith D Δ Γ P held Ω (.move p) τ Ω_r'
  copy : ∀ {held Ω p τ τ' π},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    BC.Env.PlaceProj Γ Ω.toBC p .immut τ π →
    BC.Copy D Δ.toBC τ τ' →
    OpSimHeldWith D Δ Γ P held Ω (.copy p) τ' Ω.toBC
  lit : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    OpSimHeldWith D Δ Γ P held Ω (.lit lv) lv.toType Ω.toBC
  literalValue : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    OpSimHeldWith D Δ Γ P held Ω (.lit lv) (.lit (.val lv)) Ω.toBC
  tuple : ∀ {Ω vals}, P (Env.consAnonList vals.reverse Ω) →
    P (Env.consAnon (.tuple vals) Ω)
  cons : ∀ {Ω vals T n αs τargs}, P (Env.consAnonList vals.reverse Ω) →
    P (Env.consAnon (.adt T n true αs τargs vals [] none false) Ω)

/-- The same runtime witness, interpreted in one fixed physical namespace. -/
def OpSimHeldWithNamespace (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (ν : SymbolicId → SymbolicId) (P : Env → Prop) (held : List Value) (Ω : Env)
    (op : BC.Operand) (τ : BC.Ty) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' v,
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
    P (Env.consAnonList (v :: held) Ω')

/-- Primitive choices only: tuples and constructors are built from their
actual operand lists by the recursive realization theorem. -/
structure OperandRealizationWithNamespace (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (ν : SymbolicId → SymbolicId) (P : Env → Prop) : Prop where
  move : ∀ {held Ω p τ π Ω_r'},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ π →
    τ.Moveable D Δ.toBC →
    BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ) Ω_r' →
    OpSimHeldWithNamespace D Δ Γ ν P held Ω (.move p) τ Ω_r'
  copy : ∀ {held Ω p τ τ' π},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .immut τ π →
    BC.Copy D Δ.toBC τ τ' →
    OpSimHeldWithNamespace D Δ Γ ν P held Ω (.copy p) τ' (Ω.toBCWithSymbolicIds ν)
  lit : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    OpSimHeldWithNamespace D Δ Γ ν P held Ω (.lit lv) lv.toType (Ω.toBCWithSymbolicIds ν)
  literalValue : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    OpSimHeldWithNamespace D Δ Γ ν P held Ω (.lit lv) (.lit (.val lv))
      (Ω.toBCWithSymbolicIds ν)
  tuple : ∀ {Ω vals}, P (Env.consAnonList vals.reverse Ω) →
    P (Env.consAnon (.tuple vals) Ω)
  cons : ∀ {Ω vals T n αs τargs}, P (Env.consAnonList vals.reverse Ω) →
    P (Env.consAnon (.adt T n true αs τargs vals [] none false) Ω)

/-- **Held-indexed twin of `OpSimHeldWithNamespace`** (round m106I): the proof-local property `Q`
    reads the held values and the environment below them separately (`Q held Ω`), so that it can
    state the held landing clauses (`Env.HeldLoansLanded D held Ω`), which need the split. -/
def OpSimHeldWithNamespaceH (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (ν : SymbolicId → SymbolicId) (Q : List Value → Env → Prop) (held : List Value) (Ω : Env)
    (op : BC.Operand) (τ : BC.Ty) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' v,
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
    Q (v :: held) Ω'

/-- **Held-indexed twin of `OperandRealizationWithNamespace`** (round m106I; plan item C of
    `reports/bc3-wC-m79.md`): the same primitive choices, for a property `Q held Ω` of the held
    values and the environment below them. Packing replaces the stacked fields by one held value. -/
structure OperandRealizationWithNamespaceH (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (ν : SymbolicId → SymbolicId) (Q : List Value → Env → Prop) : Prop where
  move : ∀ {held Ω p τ π Ω_r'},
    Env.SimInvariant D Δ Γ held Ω →
    Q held Ω →
    BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ π →
    τ.Moveable D Δ.toBC →
    BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ) Ω_r' →
    OpSimHeldWithNamespaceH D Δ Γ ν Q held Ω (.move p) τ Ω_r'
  copy : ∀ {held Ω p τ τ' π},
    Env.SimInvariant D Δ Γ held Ω →
    Q held Ω →
    BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .immut τ π →
    BC.Copy D Δ.toBC τ τ' →
    OpSimHeldWithNamespaceH D Δ Γ ν Q held Ω (.copy p) τ' (Ω.toBCWithSymbolicIds ν)
  lit : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    Q held Ω →
    OpSimHeldWithNamespaceH D Δ Γ ν Q held Ω (.lit lv) lv.toType (Ω.toBCWithSymbolicIds ν)
  literalValue : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    Q held Ω →
    OpSimHeldWithNamespaceH D Δ Γ ν Q held Ω (.lit lv) (.lit (.val lv))
      (Ω.toBCWithSymbolicIds ν)
  tuple : ∀ {held Ω vals}, Q (vals.reverse ++ held) Ω → Q (.tuple vals :: held) Ω
  cons : ∀ {held Ω vals T n τargs}, Q (vals.reverse ++ held) Ω →
    Q (.adt T n true none τargs vals [] none false :: held) Ω

end BorrowCheck.LLBCA

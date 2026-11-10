module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

/-!
  **(P) as per-consumer lemmas** (design v16 §5.3, "(P) as one Lean lemma", in the per-consumer
  form; G3 item 3 adds the `Witness` constructor for the fks / carry clauses).

  Every value-level forget premise `Forgettable D Δ Ξ Α inside u` of an LLBCα step (a *consumer*)
  is guarded by a BC forgettability of a BC type above `toBC(u)`, at an index included in `Α`,
  whose provenance is one of the `PGuard.Witness` sources. The conversion of a guard into the
  LLBCα premise (`PGuard.forgettable`) is `transportForgettableBackwardFolds` followed by
  `Forgettable.mono_alpha`. Each consumer's obligation is to produce the guard at its premise:
  - `jforgetv` at Eval-Assign / Eval-Free (the overwritten or freed value), the return forgets,
    Subtype-Bot, Subtype-VirtualMutableLoan(-Right), `endable_dying`'s `Forgettable(true, v_c)`;
  - value `jsubv` through Subtype-Bot inside `subtyped_val_sequence`, the reveal fit, and P7d′.
-/

namespace BorrowCheck.LLBCA

namespace PGuard

/-- The provenance of a guard (design v16 §5.3 rows; G3 item 3): the BC forgettability of `σ`
    is (a) a premise of the simulated BC step, (b) part of BC's `endable` evidence, (c) a local
    well-formedness or snapshot-sequence fact of the invariant, or (d) carried by a
    `frozen_kill_steps` / carry clause. Each constructor records the BC fact. -/
inductive Witness (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Α : BC.LftSet)
    (inside : Bool) (σ : BC.Value) : Prop
  | bcPremise : BC.Forgettable D Δ.toBC Ξ Α inside σ → Witness D Δ Ξ Α inside σ
  | endable : BC.Forgettable D Δ.toBC Ξ Α inside σ → Witness D Δ Ξ Α inside σ
  | localWf : BC.Forgettable D Δ.toBC Ξ Α inside σ → Witness D Δ Ξ Α inside σ
  | fksCarry : BC.Forgettable D Δ.toBC Ξ Α inside σ → Witness D Δ Ξ Α inside σ

/-- The BC forgettability a witness records. -/
theorem Witness.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {σ : BC.Value} :
    Witness D Δ Ξ Α inside σ → BC.Forgettable D Δ.toBC Ξ Α inside σ
  | .bcPremise h | .endable h | .localWf h | .fksCarry h => h

end PGuard

/-- **The guard of a value-level forget premise** `Forgettable D Δ Ξ Α inside u` (design v16
    §5.3): a BC type `σ` above `toBC(u)`, at an index `Α_BC ⊆ Α` (BC's index may be smaller),
    whose BC forgettability has a `PGuard.Witness`. -/
def Value.PGuard (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Α : BC.LftSet)
    (inside : Bool) (u : Value) : Prop :=
  ∃ (σ : BC.Value) (Α_BC : BC.LftSet), Α_BC ⊆ Α ∧
    BC.Subtype D Δ.toBC Ξ Α_BC u.toBC σ ∧ PGuard.Witness D Δ Ξ Α_BC inside σ

/-- **A guard gives the LLBCα forget premise**, for a well-formed value whose hidden lifetimes are
    live and whose folds are covered (`Value.FoldsOk`, e.g. from `Value.AnchorsDead`). -/
theorem Value.PGuard.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Α : BC.LftSet} {inside allowDead : Bool} {u : Value} (hD : D.WellFormed)
    (hg : u.PGuard D Δ Ξ Α inside)
    (hwf : ∀ Α_BC, Α_BC ⊆ Α → u.WellFormed D Δ Ξ Α_BC allowDead)
    {Γv : BC.LftCtx} (hval : u.AllValidLifetimes Γv) (hHL : u.HiddenLive Ξ)
    (hfolds : ∀ Α_BC, Α_BC ⊆ Α → u.FoldsOk D Δ Ξ Α_BC inside) :
    Forgettable D Δ Ξ Α inside u := by
  obtain ⟨σ, Α_BC, hsub, hle, hw⟩ := hg
  exact (transportForgettableBackwardFolds hD (hwf Α_BC hsub) hval rfl
    (BC.Subtype.forgettable_leftRecCS hle hw.forgettable) hHL (hfolds Α_BC hsub)).mono_alpha hsub

/-! ### The per-consumer statements

Each consumer's obligation, stated on its premise. `Value.PGuard.forgettable` turns each into the
LLBCα premise. -/

/-- Eval-Assign: the overwritten value `old` is forgettable at `∅`, outside a borrow. Source:
    (a) BC's Eval-Assign premise on `toBC(old)`. -/
def PGuard.AssignObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (old : Value) : Prop :=
  old.PGuard D Δ Ξ ∅ false

/-- Eval-Free: the freed box content. Source: (a) BC's Eval-Free premise. -/
def PGuard.FreeObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (content : Value) :
    Prop :=
  content.PGuard D Δ Ξ ∅ false

/-- The return forgets of a callee's locals. Source: (a) BC's return premise. -/
def PGuard.ReturnObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (local_ : Value) :
    Prop :=
  local_.PGuard D Δ Ξ ∅ false

/-- Subtype-Bot: the value bottomed at index `Α`. Source: (a) BC's Subtype-Bot premise, or (c)
    the snapshot sequence when the step is inside `subtyped_val_sequence`. -/
def PGuard.SubtypeBotObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (Α : BC.LftSet) (inside : Bool) (v : Value) : Prop :=
  v.PGuard D Δ Ξ Α inside

/-- Subtype-VirtualMutableLoan(-Right): the loan's content, inside. Source: (a) BC's
    Subtype-MutableLoan-RightForget premise. -/
def PGuard.VmlObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Α : BC.LftSet)
    (content : Value) : Prop :=
  content.PGuard D Δ Ξ Α true

/-- `endable_dying`: the content of a dying borrow, `Forgettable(true, v_c)`. Source: (b) BC's
    `endable`. -/
def PGuard.EndableDyingObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (content : Value) : Prop :=
  content.PGuard D Δ Ξ ∅ true

/-- The reveal fit: a field fitted to its declared type through Subtype-Bot. Source: (c) the
    fold's field typing, or (d) the reveal carry. -/
def PGuard.RevealFitObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Α : BC.LftSet)
    (field : Value) : Prop :=
  field.PGuard D Δ Ξ Α false

/-- P7d′: the given-back value bottomed at an outer trigger. Source: (d) the fks / carry clause
    (G3 item 3, F2). -/
def PGuard.P7dObligation (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Α : BC.LftSet)
    (inside : Bool) (v : Value) : Prop :=
  v.PGuard D Δ Ξ Α inside

/-- A BC forgettability of `toBC(u)` itself is a guard, with source (a). The consumers whose BC
    step checks the forgettability of the value's own view (Eval-Assign, Eval-Free, the return
    forgets) discharge their obligation this way. -/
theorem Value.PGuard.of_bcPremise {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {u : Value}
    (h : BC.Forgettable D Δ.toBC Ξ Α inside u.toBC) : u.PGuard D Δ Ξ Α inside :=
  ⟨u.toBC, Α, subset_rfl, BC.Subtype.refl' u.toBC, .bcPremise h⟩

end BorrowCheck.LLBCA

end

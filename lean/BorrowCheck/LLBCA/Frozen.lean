module

public import BorrowCheck.LLBCA.Typing

@[expose] public section

namespace BorrowCheck.LLBCA

/-! Frozen payload checks for call framing. -/

/-- Every inspected lifetime in a BC type is concrete and frozen. Bottom and
    unfolded constructor annotations are layout-only, so their lifetimes are ignored, as in
    `BC.Value.AllFrozen`, `BC.Value.AllValidLifetimes` and `Value.noLifetimeFor`.

    Frozenness is only defined on optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention): a lifetime is seen as an optional free lifetime
    (`BC.LftVar.toFree?`), a bound lifetime being seen as `∅`, which is not
    frozen. The binder of a function pointer is opened with fresh lifetimes,
    which are frozen in the extended context (`BC.LftCtx.addFrozen`): they are
    instantiated with frozen lifetimes when the pointer is called. -/
def BCValueAllFrozenDeep (Γ : BC.LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow α τ_p τ_c =>
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c
  | .shrBorrow α τ =>
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) ∧ BCValueAllFrozenDeep Γ τ
  | .mutLoan α τ =>
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) ∧ BCValueAllFrozenDeep Γ τ
  | .shrLoan α τ =>
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) ∧ BCValueAllFrozenDeep Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) ∧ BC.LftFrozenOpt Γ (BC.LftVar.toFree? β) ∧
        BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) ∧ BC.LftFrozenOpt Γ (BC.LftVar.toFree? β) ∧
        BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c ∧
        BCValueAllFrozenDeep Γ τ_f
  | .box τ => BCValueAllFrozenDeep Γ τ
  | .adt _ αs τs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) ∧ (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ)
  | .cons _ _ _ υs => ∀ υ ∈ υs, BCValueAllFrozenDeep Γ υ
  | .bot _ => True
  | .fnPtr n C τs τ =>
      ∃ βs : List Lifetime,
        BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) ∧
        BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.openBody (βs.map some) C),
          α ∈ (Γ.addFrozen βs).frozen) ∧
        (∀ τ' ∈ τs, BCValueAllFrozenDeep (Γ.addFrozen βs) (τ'.openBody (βs.map some))) ∧
        BCValueAllFrozenDeep (Γ.addFrozen βs) (τ.openBody (βs.map some))
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => BCValueAllFrozenDeep Γ τ₀ ∧ BCValueAllFrozenDeep Γ τ₁
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

mutual
/-- Every inspected lifetime in an LLBCα value is concrete and frozen in the BC
    lifetime context `Γ`. Bottom and unfolded constructor layout annotations are
    ignored: lifetime ending may replace these annotations by compatible types.
    The lifetimes of hidden shared loans are ignored as well, since BC does not see
    them. Lean-only: `valuefrozen(Γ, v)` is `Value.Frozen`, which applies this
    check in the context in which the hidden lifetimes of `Γ` count as frozen. -/
def Value.FrozenIn (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.FrozenIn Γ
  | .tuple vs => Values.FrozenIn Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ_p_0 ∧
      BCValueAllFrozenDeep Γ τ_p ∧ v.FrozenIn Γ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c
  | .cyclicMutLoan _ _ _ _ _ _ =>
      /- A cyclic mutable loan is never frozen. This mirrors the *derived* fact
         that a cyclic mutable borrow is never frozen in a well-formed value (its
         retained lifetime is dead, and `LftFrozenOpt Γ none = False`), and it is
         what `EnvWrite.endWrite_preserves` needs at the write that dissolves a
         broken cycle: for a *visible* cyclic mutable loan the obligation
         `old.Frozen → new.Frozen` is otherwise not dischargeable, because
         `Value.Frozen` is not preserved by `Subtype`. -/
      False
  | .cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c v =>
      BC.LftFrozenOpt Γ β ∧
      BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c ∧ v.FrozenIn Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ v.FrozenIn Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .fakeMutLoan α v =>
      BC.LftFrozenOpt Γ α ∧ v.FrozenIn Γ
  | .shrLoan vis _ α v =>
      /- Hidden shared loans are invisible to BC: their lifetime is exempt. -/
      (vis = false ∨ BC.LftFrozenOpt Γ α) ∧ v.FrozenIn Γ
  | .shrBorrow _ α₀ τ₀ α τ =>
      α₀ ∈ Γ.frozen ∧ BCValueAllFrozenDeep Γ τ₀ ∧
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ₀ τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ₀ ∧ BCValueAllFrozenDeep Γ τ
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ β₀ ∈ Γ.frozen ∧
      BC.LftFrozenOpt Γ β ∧ BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f_0 ∧
      BCValueAllFrozenDeep Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftFrozenOpt Γ α ∧ BC.LftFrozenOpt Γ β ∧ v_b.FrozenIn Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f
  | .cyclicResBorrow _ _ β₀ β τ_f_0 τ_f τ_p τs =>
      β₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ β ∧ BCValueAllFrozenDeep Γ τ_f_0 ∧
      BCValueAllFrozenDeep Γ τ_f ∧ BCValueAllFrozenDeep Γ τ_p ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧
      β₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ β ∧ v_c.FrozenIn Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftFrozenOpt Γ α ∧ BC.LftFrozenOpt Γ β ∧ v_l.FrozenIn Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c ∧
      BCValueAllFrozenDeep Γ τ_f
  | .cyclicResLoan _ _ _ β₀ β τ_f τs v_c =>
      β₀ ∈ Γ.frozen ∧ β ∈ Γ.frozen ∧ v_c.FrozenIn Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .box v => v.FrozenIn Γ
  | .adt _ _ cons αs? τs vs ηs τ_h_0? =>
      Values.FrozenIn Γ vs ∧ (∀ η ∈ ηs, η ∈ Γ.frozen) ∧
      (cons = false → ∃ αs, αs? = some αs ∧
        (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧
        ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧
      (cons = false → ηs ≠ [] → ∀ τ_h_0 ∈ τ_h_0?, BCValueAllFrozenDeep Γ τ_h_0)
  | .bot none _ => True
  | .bot (some v) _ => v.FrozenIn Γ
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧ BCValueAllFrozenDeep Γ τ_fn ∧
        BCValueAllFrozenDeep Γ τ_fn_0
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.FrozenIn Γ ∧ BCValueAllFrozenDeep Γ τ_i_0 ∧ BCValueAllFrozenDeep Γ τ

def Values.FrozenIn (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.FrozenIn Γ ∧ Values.FrozenIn Γ vs
end

/-- `valuefrozen(Γ, v)`: every inspected lifetime of `v` is concrete and frozen, the
    hidden lifetimes of `Γ` counting as frozen (`doc/Proofs/llbca.typ`,
    § Environments). -/
@[typst "pvaluefrozen" [true, true]]
def Value.Frozen (Γ : LftCtx) (v : Value) : Prop :=
  v.FrozenIn Γ.hiddenFrozen

end BorrowCheck.LLBCA

end

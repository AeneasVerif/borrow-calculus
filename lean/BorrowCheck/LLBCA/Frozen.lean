module

public import BorrowCheck.LLBCA.Typing

@[expose] public section

namespace BorrowCheck.BC

/-- `K_Γ(α?)`: the lifetime is nonempty and frozen.
    See `doc/Proofs/llbca.typ`, § Local consistency of a binding. -/
def LftFrozenOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => α ∈ Γ.frozen

/-- `Γ` extended with the lifetimes `βs`, both live and frozen. Used to open the
    binder of a function pointer when checking that the lifetimes of a type are
    frozen (`LLBCA.BCValueAllFrozenDeep`): the bound lifetimes are instantiated
    with frozen lifetimes when the pointer is called. -/
def LftCtx.addFrozen (Γ : LftCtx) (βs : List Lifetime) : LftCtx :=
  { live := Γ.live ∪ βs.toFinset
    frozen := Γ.frozen ∪ βs.toFinset
    constraints := Γ.constraints
    frozenLive := by
      intro α hα
      rcases Finset.mem_union.mp hα with h | h
      · exact Finset.mem_union_left _ (Γ.frozenLive h)
      · exact Finset.mem_union_right _ h
    liveValid := by
      intro c hc
      exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
        Finset.mem_union_left _ (Γ.liveValid c hc).2⟩ }

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-! Frozen payload checks for call framing. -/

/-- Every inspected lifetime in a BC type is concrete and frozen. Bottom and
    unfolded constructor annotations, and the type arguments of sets of variants,
    are layout-only, so their lifetimes are ignored, as in
    `BC.Ty.AllFrozen`, `BC.Ty.ValidLifetimes` and `Value.noLifetimeFor`.

    Frozenness is only defined on optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention): a lifetime is seen as an optional free lifetime
    (`BC.LftVar.toFree?`), a bound lifetime being seen as `∅`, which is not
    frozen. The binder of a function pointer is opened with fresh lifetimes,
    which are frozen in the extended context (`BC.LftCtx.addFrozen`): they are
    instantiated with frozen lifetimes when the pointer is called. The opened
    constraints are the coercion (`BC.LftOptConstraint.toVar`) of constraints
    `C_o` between optional free lifetimes (coercion artefact of the
    ⚠ Convention): a function pointer whose opened constraints leave a bound
    lifetime is not frozen. -/
@[typst "ptypefrozen" [true, true]]
def BCValueAllFrozenDeep (Γ : BC.LftCtx) : BC.Ty → Prop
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
      ∃ (βs : List Lifetime) (C_o : List BC.LftOptConstraint),
        BC.Fresh n βs (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) ∧
        BC.LftVarConstraint.open (βs.map some) 0 C = C_o.map BC.LftOptConstraint.toVar ∧
        (∀ α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.open (βs.map some) 0 C),
          α ∈ (Γ.addFrozen βs).frozen) ∧
        (∀ τ' ∈ τs, BCValueAllFrozenDeep (Γ.addFrozen βs) (τ'.open (βs.map some))) ∧
        BCValueAllFrozenDeep (Γ.addFrozen βs) (τ.open (βs.map some))
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => BCValueAllFrozenDeep Γ τ₀ ∧ BCValueAllFrozenDeep Γ τ₁
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, BCValueAllFrozenDeep Γ υ
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

mutual
/-- Every inspected lifetime in an LLBCα value is concrete and frozen.
    Bottom and unfolded constructor layout annotations are ignored: lifetime
    ending may replace these annotations by compatible types. The lifetimes of
    hidden shared loans are ignored as well, since BC does not see them. -/
@[typst "pvaluefrozen" [true, true]]
def Value.Frozen (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.Frozen Γ
  | .tuple vs => Values.Frozen Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ_p_0 ∧
      BCValueAllFrozenDeep Γ τ_p ∧ v.Frozen Γ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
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
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
  | .pinnedMutBorrow _ _ _ τ_p_0 τ_p τ_c v =>
      /- BC sees a pinned mutable borrow as the dead borrow `&β mut (τ_p | τ_c)`; reading `none`
         for its view is equivalent, since a well-formed `β` is dead and frozen lifetimes are
         live. -/
      BC.LftFrozenOpt Γ none ∧ BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ v.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .fakeMutLoan α v =>
      BC.LftFrozenOpt Γ α ∧ v.Frozen Γ
  | .shrLoan vis _ α v =>
      /- Hidden shared loans are invisible to BC: their lifetime is exempt. -/
      (vis = false ∨ BC.LftFrozenOpt Γ α) ∧ v.Frozen Γ
  | .shrBorrow _ α₀ τ₀ α τ =>
      α₀ ∈ Γ.frozen ∧ BCValueAllFrozenDeep Γ τ₀ ∧
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ₀ τ none =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ₀ ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ₀ τ (some v) =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ₀ ∧ BCValueAllFrozenDeep Γ τ ∧
        v.Frozen Γ
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ β₀ ∈ Γ.frozen ∧
      BC.LftFrozenOpt Γ β ∧ BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f_0 ∧
      BCValueAllFrozenDeep Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftFrozenOpt Γ α ∧ BC.LftFrozenOpt Γ β ∧ v_b.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f
  | .cyclicResBorrow _ _ β₀ β τ_f_0 τ_f τ_p τs =>
      β₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ β ∧ BCValueAllFrozenDeep Γ τ_f_0 ∧
      BCValueAllFrozenDeep Γ τ_f ∧ BCValueAllFrozenDeep Γ τ_p ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧
      β₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ β ∧ v_c.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftFrozenOpt Γ α ∧ BC.LftFrozenOpt Γ β ∧ v_l.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c ∧
      BCValueAllFrozenDeep Γ τ_f
  | .cyclicResLoan _ _ _ β₀ β τ_f τs v_c =>
      β₀ ∈ Γ.frozen ∧ β ∈ Γ.frozen ∧ v_c.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .box v => v.Frozen Γ
  | .adt _ _ cons αs? τs vs _ _ _ =>
      Values.Frozen Γ vs ∧
      (cons = false → ∃ αs θ₀, αs? = some (αs, θ₀) ∧
        (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧
        (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧ BCValueAllFrozenDeep Γ θ₀)
  | .variants T _ τs vs V =>
      Values.Frozen Γ vs ∧ BCValueAllFrozenDeep Γ (.variants T τs V)
  | .bot none _ => True
  | .bot (some v) _ => v.Frozen Γ
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧ BCValueAllFrozenDeep Γ τ_fn ∧
        BCValueAllFrozenDeep Γ τ_fn_0
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.Frozen Γ ∧ BCValueAllFrozenDeep Γ τ_i_0 ∧ BCValueAllFrozenDeep Γ τ

def Values.Frozen (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.Frozen Γ ∧ Values.Frozen Γ vs
end

end BorrowCheck.LLBCA

end

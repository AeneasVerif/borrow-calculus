module

public import BorrowCheck.LLBCA.Typing

@[expose] public section

namespace BorrowCheck.LLBCA

/-! Frozen payload checks for call framing. -/

/-- `frozen_lifetimes(Γ, τ)`: every inspected lifetime in a BC type is concrete and frozen. Bottom and
    unfolded constructor annotations are layout-only, so their lifetimes are ignored, as in
    `BC.Value.AllFrozen`, `BC.Value.AllValidLifetimes` and `Value.noLifetimeFor`.

    Frozenness is only defined on optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention): a lifetime is seen as an optional free lifetime
    (`BC.LftVar.toFree?`), a bound lifetime being seen as `∅`, which is not
    frozen. The binder of a function pointer is opened with fresh lifetimes,
    which are frozen in the extended context (`BC.LftCtx.addFrozen`): they are
    instantiated with frozen lifetimes when the pointer is called. -/
@[typst "pfrozenlfts" [true, true] false]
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
    them. Helper of the former payload check `Value.Frozen` (not `valuefrozen`, which is
    `Value.FrozenValue`). -/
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

mutual
/-- `frozen_local(Γ, v)` (`doc/Proofs/llbca.typ`, § Type variables): `v` has no cyclic mutable
    loan, and every lifetime of `v`, except those of layout annotations, of hidden shared loans,
    of the sets `Α_c` and of the hidden lists of folded ADT values, is frozen in `Γ` (not `∅`)
    or is in the hidden list `η⃗` of a folded ADT value of `v` whose fields contain it.

    The clauses are those of `Value.FrozenIn`, except at ADT values: the fields of a folded
    ADT value are checked with its hidden list counted as frozen (`Γ.addFrozen η⃗`), and its
    hidden list is not checked; the hidden list of a constructor application is. -/
@[typst "pfrozenlocal" [true, true] false]
def Value.FrozenLocal (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.FrozenLocal Γ
  | .tuple vs => Values.FrozenLocal Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ_p_0 ∧
      BCValueAllFrozenDeep Γ τ_p ∧ v.FrozenLocal Γ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c
  | .cyclicMutLoan _ _ _ _ _ _ => False
  | .cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c v =>
      BC.LftFrozenOpt Γ β ∧
      BCValueAllFrozenDeep Γ τ_p_0 ∧ BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c_0 ∧ BCValueAllFrozenDeep Γ τ_c ∧ v.FrozenLocal Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ v.FrozenLocal Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .fakeMutLoan α v =>
      BC.LftFrozenOpt Γ α ∧ v.FrozenLocal Γ
  | .shrLoan vis _ α v =>
      (vis = false ∨ BC.LftFrozenOpt Γ α) ∧ v.FrozenLocal Γ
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
      BC.LftFrozenOpt Γ α ∧ BC.LftFrozenOpt Γ β ∧ v_b.FrozenLocal Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f
  | .cyclicResBorrow _ _ β₀ β τ_f_0 τ_f τ_p τs =>
      β₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ β ∧ BCValueAllFrozenDeep Γ τ_f_0 ∧
      BCValueAllFrozenDeep Γ τ_f ∧ BCValueAllFrozenDeep Γ τ_p ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧
      β₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ β ∧ v_c.FrozenLocal Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftFrozenOpt Γ α ∧ BC.LftFrozenOpt Γ β ∧ v_l.FrozenLocal Γ ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c ∧
      BCValueAllFrozenDeep Γ τ_f
  | .cyclicResLoan _ _ _ β₀ β τ_f τs v_c =>
      β₀ ∈ Γ.frozen ∧ β ∈ Γ.frozen ∧ v_c.FrozenLocal Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧ ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .box v => v.FrozenLocal Γ
  | .adt _ _ true _ _ vs ηs _ =>
      Values.FrozenLocal Γ vs ∧ ∀ η ∈ ηs, η ∈ Γ.frozen
  | .adt _ _ false αs? τs vs ηs τ_h_0? =>
      Values.FrozenLocal (Γ.addFrozen ηs) vs ∧
      (∃ αs, αs? = some αs ∧
        (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧
        ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧
      (ηs ≠ [] → ∀ τ_h_0 ∈ τ_h_0?, BCValueAllFrozenDeep Γ τ_h_0)
  | .bot none _ => True
  | .bot (some v) _ => v.FrozenLocal Γ
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧ BCValueAllFrozenDeep Γ τ_fn ∧
        BCValueAllFrozenDeep Γ τ_fn_0
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.FrozenLocal Γ ∧ BCValueAllFrozenDeep Γ τ_i_0 ∧ BCValueAllFrozenDeep Γ τ

def Values.FrozenLocal (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.FrozenLocal Γ ∧ Values.FrozenLocal Γ vs
end

/-- `inits_frozen(Γ, X, v)` (`doc/Proofs/llbca.typ`, § Type variables): the initial
    lifetimes of the loans and borrows of `v` that BC sees are frozen in `Γ`; the initial
    lifetime of a mutable borrow that BC sees as dead (`α^? = ∅`) may instead be in `X`.
    One constructor per clause of the reference (one per value form of a chained equation);
    the conjunctions of a clause are separate premises. -/
@[rules "LLBCα frozen initial lifetimes", "InitsFrozen",
  typst "pinitsfrozen" [true, true, true] false]
inductive Value.InitsFrozen (Γ : BC.LftCtx) (X : Finset Lifetime) : Value → Prop where
  | lit : ∀ {v : Value} {q : Option (SymbolId × Bool)} {v_lit : Literal},
      v = .lit q v_lit →
      InitsFrozen Γ X v
  | var : ∀ {v v₀ : Value} {a : String},
      v = .var a v₀ →
      InitsFrozen Γ X v
  | bot : ∀ {v : Value} {v? : Option Value} {τ : BC.Value},
      v = .bot v? τ →
      InitsFrozen Γ X v
  | fnPtr : ∀ {v : Value} {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      InitsFrozen Γ X v
  | deadMutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      InitsFrozen Γ X v
  | deadShrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      InitsFrozen Γ X v
  | cyclicMutLoan : ∀ {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      InitsFrozen Γ X v
  | cyclicMutBorrow : ∀ {v v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      InitsFrozen Γ X v
  | cyclicResBorrow : ∀ {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      InitsFrozen Γ X v
  | activatedResBorrow : ∀ {v v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      InitsFrozen Γ X v
  | activatedResLoan : ∀ {v v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      InitsFrozen Γ X v
  | adtFolded : ∀ {v : Value} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n false αs? τs υs ηs τ_h_0? →
      InitsFrozen Γ X v
  | tuple : ∀ {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ (i : Nat) (hi : i < vs.length), InitsFrozen Γ X vs[i]) →
      InitsFrozen Γ X v
  | adt : ∀ {v : Value} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n true αs? τs υs ηs τ_h_0? →
      (∀ (k : Nat) (hk : k < υs.length), InitsFrozen Γ X υs[k]) →
      InitsFrozen Γ X v
  | box : ∀ {v v₀ : Value},
      v = .box v₀ →
      InitsFrozen Γ X v₀ →
      InitsFrozen Γ X v
  | fakeMutLoan : ∀ {v v₀ : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v₀ →
      InitsFrozen Γ X v₀ →
      InitsFrozen Γ X v
  | shrLoan : ∀ {v v₀ : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      InitsFrozen Γ X v₀ →
      InitsFrozen Γ X v
  | ifThenElse : ∀ {v v₀ : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value},
      v = .ifThenElse s b v₀ τ_i_0 τ →
      InitsFrozen Γ X v₀ →
      InitsFrozen Γ X v
  | mutBorrow : ∀ {v v_c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      (α₀ ∈ Γ.frozen ∨ (α = none ∧ α₀ ∈ X)) →
      InitsFrozen Γ X v_c →
      InitsFrozen Γ X v
  | shrBorrow : ∀ {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      (α = none ∨ α₀ ∈ Γ.frozen) →
      InitsFrozen Γ X v
  | mutLoan : ∀ {v : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τs →
      α₀ ∈ Γ.frozen →
      InitsFrozen Γ X v
  | virtualMutLoan : ∀ {v v₀ : Value} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τs →
      α₀ ∈ Γ.frozen →
      InitsFrozen Γ X v
  | resBorrow : ∀ {v : Value} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_p : BC.Value} {τs : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f : BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      α₀ ∈ Γ.frozen →
      β₀ ∈ Γ.frozen →
      InitsFrozen Γ X v
  | resLoan : ∀ {v v_c : Value} {res vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      α₀ ∈ Γ.frozen →
      β₀ ∈ Γ.frozen →
      (res = true → InitsFrozen Γ X v_c) →
      InitsFrozen Γ X v
  | cyclicResLoan : ∀ {v v_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      β₀ ∈ Γ.frozen →
      InitsFrozen Γ X v

/-- `inits_kept(Γ, X, v)` (`doc/Proofs/llbca.typ`, § Type variables): the initial lifetimes
    of the loans and borrows of `v` whose typing is inherited from an enclosing value (including
    below activated reserved borrows and loans and folded ADTs) are frozen in `Γ`, in `X`, or in
    the hidden list of an enclosing folded ADT. One constructor per clause of the reference (one
    per value form of a chained equation); the conjunctions of a clause are separate premises. -/
@[rules "LLBCα kept initial lifetimes", "InitsKept",
  typst "pinitskept" [true, true, true] false]
inductive Value.InitsKept (Γ : BC.LftCtx) : Finset Lifetime → Value → Prop where
  | lit : ∀ {X : Finset Lifetime} {v : Value} {q : Option (SymbolId × Bool)} {v_lit : Literal},
      v = .lit q v_lit →
      InitsKept Γ X v
  | var : ∀ {X : Finset Lifetime} {v v₀ : Value} {a : String},
      v = .var a v₀ →
      InitsKept Γ X v
  | bot : ∀ {X : Finset Lifetime} {v : Value} {v? : Option Value} {τ : BC.Value},
      v = .bot v? τ →
      InitsKept Γ X v
  | fnPtr : ∀ {X : Finset Lifetime} {v : Value} {f : String} {τs : List BC.Value}
      {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      InitsKept Γ X v
  | deadMutBorrow : ∀ {X : Finset Lifetime} {v : Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      InitsKept Γ X v
  | deadShrBorrow : ∀ {X : Finset Lifetime} {v : Value} {α : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      InitsKept Γ X v
  | cyclicMutLoan : ∀ {X : Finset Lifetime} {v : Value} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      InitsKept Γ X v
  | cyclicMutBorrow : ∀ {X : Finset Lifetime} {v v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      InitsKept Γ X v
  | cyclicResBorrow : ∀ {X : Finset Lifetime} {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      InitsKept Γ X v
  | shrBorrow : ∀ {X : Finset Lifetime} {v : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      InitsKept Γ X v
  | tuple : ∀ {X : Finset Lifetime} {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ (i : Nat) (hi : i < vs.length), InitsKept Γ X vs[i]) →
      InitsKept Γ X v
  | adt : ∀ {X : Finset Lifetime} {v : Value} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n true αs? τs υs ηs τ_h_0? →
      (∀ (k : Nat) (hk : k < υs.length), InitsKept Γ X υs[k]) →
      InitsKept Γ X v
  | adtFolded : ∀ {X : Finset Lifetime} {v : Value} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n false αs? τs υs ηs τ_h_0? →
      (∀ (k : Nat) (hk : k < υs.length), InitsKept Γ (X ∪ ηs.toFinset) υs[k]) →
      InitsKept Γ X v
  | box : ∀ {X : Finset Lifetime} {v v₀ : Value},
      v = .box v₀ →
      InitsKept Γ X v₀ →
      InitsKept Γ X v
  | fakeMutLoan : ∀ {X : Finset Lifetime} {v v₀ : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v₀ →
      InitsKept Γ X v₀ →
      InitsKept Γ X v
  | shrLoan : ∀ {X : Finset Lifetime} {v v₀ : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      InitsKept Γ X v₀ →
      InitsKept Γ X v
  | ifThenElse : ∀ {X : Finset Lifetime} {v v₀ : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ : BC.Value},
      v = .ifThenElse s b v₀ τ_i_0 τ →
      InitsKept Γ X v₀ →
      InitsKept Γ X v
  | activatedResBorrow : ∀ {X : Finset Lifetime} {v v_b : Value} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      InitsKept Γ X v_b →
      InitsKept Γ X v
  | activatedResLoan : ∀ {X : Finset Lifetime} {v v_l : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      InitsKept Γ X v_l →
      InitsKept Γ X v
  | mutBorrow : ∀ {X : Finset Lifetime} {v v_c : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      α₀ ∈ Γ.frozen ∪ X →
      InitsKept Γ X v_c →
      InitsKept Γ X v
  | mutLoan : ∀ {X : Finset Lifetime} {v : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τs →
      α₀ ∈ Γ.frozen ∪ X →
      InitsKept Γ X v
  | virtualMutLoan : ∀ {X : Finset Lifetime} {v v₀ : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τs →
      α₀ ∈ Γ.frozen ∪ X →
      α ∈ Γ.frozen ∪ X →
      InitsKept Γ X v
  | resBorrow : ∀ {X : Finset Lifetime} {v : Value} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_p : BC.Value} {τs : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f : BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      α₀ ∈ Γ.frozen ∪ X →
      β₀ ∈ Γ.frozen ∪ X →
      InitsKept Γ X v
  | resLoan : ∀ {X : Finset Lifetime} {v v_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      α₀ ∈ Γ.frozen ∪ X →
      β₀ ∈ Γ.frozen ∪ X →
      InitsKept Γ X v_c →
      InitsKept Γ X v
  | cyclicResLoan : ∀ {X : Finset Lifetime} {v v_c : Value} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      β₀ ∈ Γ.frozen ∪ X →
      InitsKept Γ X v

/-- `valuefrozen(Γ, v)`: the BC view of `v` has frozen lifetimes, and so have the initial
    lifetimes of the loans and borrows of `v` that BC sees; every other lifetime of `v` is
    frozen or hidden by a folded value of `v` (`frozen_local`, `doc/Proofs/llbca.typ`,
    § Type variables). Staged: `Value.WellFormed` still uses the former check
    `Value.Frozen` until the frame-check proofs are migrated. -/
@[typst "pvaluefrozen" [true, true]]
def Value.FrozenValue (Γ : LftCtx) (v : Value) : Prop :=
  BCValueAllFrozenDeep Γ.toLftCtx v.toBC ∧ v.InitsFrozen Γ.toLftCtx ∅ ∧
    v.FrozenLocal Γ.toLftCtx

/-- The former payload check (every inspected lifetime frozen, the hidden lifetimes of `Γ`
    counting as frozen), still used by `Value.WellFormed` and the proofs until they are
    migrated to `Value.FrozenValue`. -/
def Value.Frozen (Γ : LftCtx) (v : Value) : Prop :=
  v.FrozenIn Γ.hiddenFrozen

/-- **The framing rule** (`doc/Proofs/llbca.typ`, § Environments). Under the ambient
    lifetime context `Γ`, every named binding `x ↦ v` outside the current frame has the
    lifetimes `lifetimes_nl(toBC(v))` of its BC view frozen, and frozen initial lifetimes up
    to the hidden lifetimes listed by no value of `Ω`
    (`inits_frozen(Γ, hidden(Γ) ∖ lists(Ω), v)`); its third conjunct is staged separately as
    `Env.OuterFramesInitsKept`. -/
def Env.OuterFramesViewFrozen (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
    v.toBC.lifetimes ⊆ Γ.frozen ∧ v.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)

/-- The third conjunct of the framing rule (`doc/Proofs/llbca.typ`, § Environments):
    `inits_kept(Γ, hidden(Γ) ∖ lists(Ω), v)` for every named binding `x ↦ v` outside the
    current frame. Staged separately from `Env.OuterFramesViewFrozen` until the switch, where
    the two are merged into the framing rule. -/
def Env.OuterFramesInitsKept (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
    v.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.InitsFrozen.lit
attribute [docRule "Var"] Value.InitsFrozen.var
attribute [docRule "Bottom"] Value.InitsFrozen.bot
attribute [docRule "FnPtr"] Value.InitsFrozen.fnPtr
attribute [docRule "DeadMutableBorrow"] Value.InitsFrozen.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] Value.InitsFrozen.deadShrBorrow
attribute [docRule "CyclicMutableLoan"] Value.InitsFrozen.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] Value.InitsFrozen.cyclicMutBorrow
attribute [docRule "CyclicReservedBorrow"] Value.InitsFrozen.cyclicResBorrow
attribute [docRule "ActivatedReservedBorrow"] Value.InitsFrozen.activatedResBorrow
attribute [docRule "ActivatedReservedLoan"] Value.InitsFrozen.activatedResLoan
attribute [docRule "Adt-Folded"] Value.InitsFrozen.adtFolded
attribute [docRule "Tuple"] Value.InitsFrozen.tuple
attribute [docRule "Adt"] Value.InitsFrozen.adt
attribute [docRule "Box"] Value.InitsFrozen.box
attribute [docRule "FakeMutableLoan"] Value.InitsFrozen.fakeMutLoan
attribute [docRule "SharedLoan"] Value.InitsFrozen.shrLoan
attribute [docRule "IfThenElse"] Value.InitsFrozen.ifThenElse
attribute [docRule "MutableBorrow"] Value.InitsFrozen.mutBorrow
attribute [docRule "SharedBorrow"] Value.InitsFrozen.shrBorrow
attribute [docRule "MutableLoan"] Value.InitsFrozen.mutLoan
attribute [docRule "VirtualMutableLoan"] Value.InitsFrozen.virtualMutLoan
attribute [docRule "ReservedBorrow"] Value.InitsFrozen.resBorrow
attribute [docRule "ReservedLoan"] Value.InitsFrozen.resLoan
attribute [docRule "CyclicReservedLoan"] Value.InitsFrozen.cyclicResLoan
attribute [docRule "Literal"] Value.InitsKept.lit
attribute [docRule "Var"] Value.InitsKept.var
attribute [docRule "Bottom"] Value.InitsKept.bot
attribute [docRule "FnPtr"] Value.InitsKept.fnPtr
attribute [docRule "DeadMutableBorrow"] Value.InitsKept.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] Value.InitsKept.deadShrBorrow
attribute [docRule "CyclicMutableLoan"] Value.InitsKept.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] Value.InitsKept.cyclicMutBorrow
attribute [docRule "CyclicReservedBorrow"] Value.InitsKept.cyclicResBorrow
attribute [docRule "SharedBorrow"] Value.InitsKept.shrBorrow
attribute [docRule "Tuple"] Value.InitsKept.tuple
attribute [docRule "Adt"] Value.InitsKept.adt
attribute [docRule "Adt-Folded"] Value.InitsKept.adtFolded
attribute [docRule "Box"] Value.InitsKept.box
attribute [docRule "FakeMutableLoan"] Value.InitsKept.fakeMutLoan
attribute [docRule "SharedLoan"] Value.InitsKept.shrLoan
attribute [docRule "IfThenElse"] Value.InitsKept.ifThenElse
attribute [docRule "ActivatedReservedBorrow"] Value.InitsKept.activatedResBorrow
attribute [docRule "ActivatedReservedLoan"] Value.InitsKept.activatedResLoan
attribute [docRule "MutableBorrow"] Value.InitsKept.mutBorrow
attribute [docRule "MutableLoan"] Value.InitsKept.mutLoan
attribute [docRule "VirtualMutableLoan"] Value.InitsKept.virtualMutLoan
attribute [docRule "ReservedBorrow"] Value.InitsKept.resBorrow
attribute [docRule "ReservedLoan"] Value.InitsKept.resLoan
attribute [docRule "CyclicReservedLoan"] Value.InitsKept.cyclicResLoan

end BorrowCheck.LLBCA

end

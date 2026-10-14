/-
  BorrowCheck.BC.Endable — the endability predicate on BC types

  See `doc/BC/11-reorganization.typ` for the canonical definition.

  This lives in its own module, rather than in `Reorganization.lean`, so that
  it can be imported without the reorganization judgements.
-/
module

public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- `adt_lft_pending(Γ, α?⃗)`: at least one direct lifetime argument of an ADT
    is dead in `Γ`, including the empty lifetime. Regular endability then
    requires whole-ADT forgettability; otherwise it checks endability of the
    forget-selected type arguments.

    The bound `i < α?⃗.length` is load-bearing: an out-of-range lookup defaults
    to `∅`, so an unbounded existential would be satisfied by every ADT. -/
@[typst "padtlftpending" [true, true] false]
def AdtLftPending (Γ : LftCtx)
    (αs : List (Option LftVar)) : Prop :=
  ∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]

noncomputable instance (Γ : LftCtx) (αs : List (Option LftVar)) :
    Decidable (AdtLftPending Γ αs) := Classical.propDecidable _

mutual

/-- Recursive endability of a BC value in the supplied target context.
    To end a seed set `Alpha`, callers supply `Γ.killSet Alpha`.
    Mutable-borrow current types are always traversed; their give-back
    obligations are checked when the borrow is dead. An ADT with a dead direct
    lifetime argument must be forgettable outside an indirection; otherwise
    its forget-selected type arguments must be endable. -/
@[typst "pendable" [true, true, true, true] false]
def Value.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.EndableAll D Δ Γ τs
  /- The recursion into `τ_c` is *unconditional*: skipping it for a borrow that
     is being ended would let an obligation nested inside the current type
     escape the check, which is what breaks preservation of forgettability and
     subtyping under lifetime ending. -/
  | .mutBorrow α τ_p τ_c =>
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) ∧
      τ_c.Endable D Δ Γ
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.Endable D Δ Γ
  | .shrLoan _ τ => τ.Endable D Δ Γ
  | .resBorrow _ τ_p β τ_f =>
      τ_p.Endable D Δ Γ ∧ (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f)
  | .resLoan α τ_p τ_c _ τ_f =>
      τ_c.Endable D Δ Γ ∧ τ_f.Endable D Δ Γ ∧
        (LftDead Γ α → Subtype D Δ Γ ∅
          (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c)))
  | .box τ => τ.Endable D Δ Γ
  | .adt T αs τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        if AdtLftPending Γ αs then
          Forgettable D Δ Γ ∅ false (.adt T αs τs)
        else
          Values.EndableSel D Δ Γ τs T_d.forget
  | .cons _ _ _ υs => Values.EndableAll D Δ Γ υs
  | .bot _ => True
  | .fnPtr _ _ _ _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.Endable D Δ Γ ∧ τ₁.Endable D Δ Γ

def Values.EndableAll
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → Prop
  | [] => True
  | τ :: τs => τ.Endable D Δ Γ ∧ Values.EndableAll D Δ Γ τs

/-- Endability of the type parameters selected by a forget clause. The two
    lists are walked in lockstep; surplus type parameters impose no condition,
    as for `Values.isMoveableSel`. -/
def Values.EndableSel
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | τ :: τs, b :: bs =>
      (b = true → τ.Endable D Δ Γ) ∧
        Values.EndableSel D Δ Γ τs bs

end

abbrev Values.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ

end BorrowCheck.BC

end

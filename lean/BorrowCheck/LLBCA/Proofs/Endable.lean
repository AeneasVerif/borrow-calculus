/-
  BorrowCheck.LLBCA.Proofs.Endable — recursive endability of LLBCα values and
  environments.

  These predicates are proof-side auxiliaries of the simulation proofs: the
  reference (`doc/Proofs/llbca.typ`) no longer defines an LLBCα endability
  predicate and no LLBCα rule uses them. They were moved out of the definition
  layer (`LLBCA/Reorganization.lean`) for that reason.
-/
module

public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

/-- Recursive endability of an LLBCα value in the supplied lifetime context.

    Proof-side auxiliary: the reference no longer defines an LLBCα endability
    predicate, and no LLBCα rule uses this one. It mirrors BC endability
    (`BC.Ty.Endable`) on the BC projection of the value, and is used by the
    simulation proofs (in particular for lifetime ending, where the context is
    `Γ.killSet Α`). Subvalues omitted from BC are not traversed. -/
def Value.Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.Endable D Δ Γ
  | .tuple vs => ∀ v ∈ vs, v.Endable D Δ Γ
  | .mutLoan _ _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ
  /- Mirrors BC's clause: the recursion into the current value is
     unconditional, and only the give-back check is guarded. -/
  | .mutBorrow _ _ α _ τ_p v_c =>
      (LftDead Γ α → HasType D Δ Γ ∅ v_c τ_p) ∧
      v_c.Endable D Δ Γ
  /- Like the cyclic case below, a dead mutable borrow records that its *BC
     projection* is endable. Answering `True` would make LLBCα's `Endable`
     strictly weaker than BC's on this constructor, which breaks
     `Value.Endable v → BC.Ty.Endable v.toBC`. -/
  | .deadMutBorrow α _ τ_p _ τ_c _ =>
      (BC.Ty.mutBorrow α τ_p τ_c).Endable D Δ.toBC Γ
  | .cyclicMutLoan _ _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ
  | .cyclicMutBorrow _ _ β _ τ_p _ τ_c _ =>
      /- `Endable` records that the *BC projection* of the environment was
         endable, and BC sees a cyclic mutable borrow as `mut_borrow β τ_p τ_c`
         — the retained value is erased. So the obligation is exactly BC's own,
         on the projection; unfolded it reads
           `(Γ ⊢ dead(β) → Γ ⊢ τ_c ≤ τ_p) ∧ τ_c.Endable`,
         i.e. the recursion into `τ_c` is unconditional and only the give-back
         check is guarded. -/
      (BC.Ty.mutBorrow β τ_p τ_c).Endable D Δ.toBC Γ
  /- As for the cyclic case: BC sees a pinned mutable borrow as `&β mut (τ_p | τ_c)`. -/
  | .pinnedMutBorrow _ _ β _ τ_p τ_c _ =>
      (BC.Ty.mutBorrow β τ_p τ_c).Endable D Δ.toBC Γ
  | .virtualMutLoan _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ
  | .fakeMutLoan _ v =>
      v.Endable D Δ Γ
  | .shrLoan _ _ _ v =>
      v.Endable D Δ Γ
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ _ _ => True
  | .resBorrow _ _ _ _ τ_p τs _ β _ τ_f =>
      (latestFuture τ_p τs).Endable D Δ.toBC Γ ∧
      (LftDead Γ β → BC.Subtype D Δ.toBC Γ ∅ (latestFuture τ_p τs) τ_f)
  | .activatedResBorrow α τ_p β τ_f _ =>
      (BC.Ty.resBorrow α τ_p β τ_f).Endable D Δ.toBC Γ
  | .cyclicResBorrow _ _ _ β _ τ_f τ_p τs =>
      (BC.Ty.mutBorrow β τ_f (latestFuture τ_p τs)).Endable D Δ.toBC Γ
  | .resLoan res _ _ α τ_p v_c _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ ∧
      (res = true → v_c.Endable D Δ Γ ∧
        (LftDead Γ α → BC.Subtype D Δ.toBC Γ ∅
          (.mutBorrow α τ_p v_c.toBC) (.bot (.mutBorrow α τ_p v_c.toBC))))
  | .activatedResLoan α τ_p τ_c β τ_f _ =>
      (BC.Ty.resLoan α τ_p τ_c β τ_f).Endable D Δ.toBC Γ
  | .cyclicResLoan _ _ _ _ _ τ_f τs _ =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ
  | .box v => v.Endable D Δ Γ
  /- Folded fields are omitted from BC. The folded BC type checks whole-ADT
     forgettability if a direct lifetime is dead, otherwise endability of the
     forget-selected type arguments. -/
  | .adt T _ cons αs? τs vs _ _ _ =>
      if cons then
        ∀ v ∈ vs, v.Endable D Δ Γ
      else
        ∃ αs θ₀, αs? = some (αs, θ₀) ∧ (BC.Ty.adt T αs τs).Endable D Δ.toBC Γ
  /- The fields of the actual constructor are values; the other variants are BC
     field types, endable as in BC's `Endable-Variants`. -/
  | .variants _ n _ vs V =>
      (∀ v ∈ vs, v.Endable D Δ Γ) ∧
      ∀ m ws, m ≠ n → BC.Variants.lookup V m = some ws →
        ∀ k (hk : k < ws.length), ws[k].Endable D Δ.toBC Γ
  | .bot none _ => True
  | .bot (some _) _ => True
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ τ => v.Endable D Δ Γ ∧ τ.Endable D Δ.toBC Γ

/-- `Value.Endable` of every value of a list. Proof-side auxiliary. -/
abbrev Values.Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.Endable D Δ Γ

/-- Recursive endability of an LLBCα environment: every named binding
    `x ↦ v` of the current frame satisfies `Value.Endable`. Only the named
    bindings of the current frame are represented in BC and therefore checked;
    the anonymous ones are skipped.

    Proof-side auxiliary: the reference no longer defines an LLBCα endability
    predicate, and no LLBCα rule uses this one. -/
def Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  ∀ {x : String} {v : Value},
    (.named x, v) ∈ Ω.curFrame.bindings → v.Endable D Δ Γ

end BorrowCheck.LLBCA

end

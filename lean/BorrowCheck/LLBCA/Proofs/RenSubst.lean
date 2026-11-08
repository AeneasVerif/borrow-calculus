module

public import BorrowCheck.BC.Substitution

@[expose] public section

/-!
# Renaming substitutions (proof-only)

The substitutions `σ` of the LLBCα call rules (`Eval-Call-Body-*`,
`Eval-CallPtr-Body-*`) rename the lifetimes totally: the rules state
`σ = BC.Subst.ofRenaming ρ θ`. `BC.RenSubst` packs the renaming `ρ` and the type
instantiation `θ` of such a substitution; it coerces to the `BC.Subst` it
denotes (`BC.RenSubst.toSubst`), and its lifetime part stays a total function,
so that the proofs about calls can rename lifetimes (`σ.applyLft`) directly.
-/

namespace BorrowCheck.BC

/-- A substitution whose lifetime part is a total renaming: `σ(α) = lft α`,
    `σ(a) = ty a`. Proof-only. -/
structure RenSubst where
  /-- The renaming of the lifetimes. -/
  lft : Lifetime → Lifetime
  /-- The instantiation of the type variables. -/
  ty : String → Value

/-- The substitution denoted by a renaming substitution. -/
def RenSubst.toSubst (σ : RenSubst) : Subst := Subst.ofRenaming σ.lft σ.ty

instance : Coe RenSubst Subst := ⟨RenSubst.toSubst⟩

/-- `σ(α)`: the renaming of a lifetime. -/
def RenSubst.applyLft (σ : RenSubst) (α : Lifetime) : Lifetime := σ.lft α

/-- `σ(a)`: the instantiation of a type variable. -/
def RenSubst.applyTy (σ : RenSubst) (a : String) : Value := σ.ty a

/-- The renaming substitution `σ` seen from under a function-pointer binder. -/
def RenSubst.shift (σ : RenSubst) : RenSubst where
  lft := σ.lft
  ty a := (σ.ty a).shiftLft 0

@[simp] theorem RenSubst.toSubst_lft (σ : RenSubst) (α : Lifetime) :
    (σ : Subst).lft α = some (σ.applyLft α) := rfl

@[simp] theorem RenSubst.toSubst_ty (σ : RenSubst) (a : String) :
    (σ : Subst).ty a = σ.applyTy a := rfl

@[simp] theorem RenSubst.toSubst_renameLft (σ : RenSubst) :
    (σ : Subst).renameLft = σ.applyLft := rfl

/-- Shifting commutes with the coercion; oriented to push `shift` inside it, so
    that the induction hypotheses on `σ.shift` apply under a binder. -/
@[simp] theorem RenSubst.coe_shift (σ : RenSubst) :
    (σ : Subst).shift = (σ.shift : Subst) := rfl

@[simp] theorem RenSubst.shift_applyLft (σ : RenSubst) : σ.shift.applyLft = σ.applyLft := rfl

/-- On a renaming substitution, `σ(ℓ^?)` renames the free lifetime. -/
@[simp] theorem RenSubst.lftVar_subst (σ : RenSubst) (α : Option LftVar) :
    LftVar.subst σ α = α.map (LftVar.rename σ.applyLft) := by
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

/-- The renaming substitution of the rules: `Subst.ofRenaming ρ θ`. -/
theorem RenSubst.ofRenaming_eq (ρ : Lifetime → Lifetime) (θ : String → Value) :
    Subst.ofRenaming ρ θ = ((⟨ρ, θ⟩ : RenSubst) : Subst) := rfl

end BorrowCheck.BC

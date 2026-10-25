module

public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

@[expose] public section

/-!
# Extended subtyping: shared modes

The shared modes `shared-strict` and `shared-exists(ρ^?)` are closed under
`strict`, `cross` and `share`. Also: the field types instantiated with no
existential argument are those instantiated with `∅⃗`.
-/

namespace BorrowCheck.BC

theorem ExtSubtypeMode.isShared_sharedStrict : ExtSubtypeMode.sharedStrict.IsShared :=
  Or.inl rfl

theorem ExtSubtypeMode.isShared_sharedExists (ρ : Option Lifetime) :
    (ExtSubtypeMode.sharedExists ρ).IsShared :=
  Or.inr ⟨ρ, rfl⟩

theorem ExtSubtypeMode.IsShared.strict_isShared {m : ExtSubtypeMode} (hm : m.IsShared) :
    m.strict.IsShared := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem ExtSubtypeMode.IsShared.cross_isShared {m : ExtSubtypeMode} (hm : m.IsShared)
    (Γ : LftCtx) (β : Option Lifetime) : (m.cross Γ β).IsShared := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact Or.inl rfl
  · simp only [ExtSubtypeMode.cross]
    split_ifs
    · exact Or.inr ⟨ρ, rfl⟩
    · exact Or.inr ⟨β, rfl⟩
    · exact Or.inl rfl

theorem ExtSubtypeMode.IsShared.share_eq {m : ExtSubtypeMode} (hm : m.IsShared)
    (β : Option Lifetime) : m.share β = .sharedExists β := by
  unfold ExtSubtypeMode.share
  rw [if_neg]
  rintro rfl
  rcases hm with h | ⟨ρ, h⟩
  · cases h
  · cases h

theorem ExtSubtypeMode.IsShared.share_isShared {m : ExtSubtypeMode} (hm : m.IsShared)
    (β : Option Lifetime) : (m.share β).IsShared := by
  rw [hm.share_eq β]
  exact Or.inr ⟨β, rfl⟩

/-- `restrict` leaves `ext(Γ₀)` unchanged. -/
@[simp] theorem ExtLftCtx.restrict_ext (Γ₀ : LftCtx) (α : Option Lifetime) :
    (ExtLftCtx.ext Γ₀).restrict α = .ext Γ₀ := by
  unfold ExtLftCtx.restrict ExtLftCtx.ext
  congr 1

/-- Killing a lifetime in the sealed `ext(Γ₀)` is `ext(kill(Γ₀, α))`. -/
@[simp] theorem ExtLftCtx.seal_kill_ext (Γ₀ : LftCtx) (α : Option Lifetime) :
    (ExtLftCtx.ext Γ₀).seal.kill α = .ext (Γ₀.kill α) := by
  simp [ExtLftCtx.kill, ExtLftCtx.seal, ExtLftCtx.ext, ExtLftCtx.forbidden]

/-- Instantiating no existential lifetime is instantiating them all with `∅`. -/
theorem TypeDecl.fieldTypes_nil_eq_existsArgs_none {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} :
    T_d.fieldTypes n αs τs [] = T_d.fieldTypes n αs τs (T_d.existsArgs n none) := by
  rw [TypeDecl.fieldTypes_existsArgs_none]
  exact TypeDecl.fieldTypes_eq_substDecl fun l _ => by simp

end BorrowCheck.BC

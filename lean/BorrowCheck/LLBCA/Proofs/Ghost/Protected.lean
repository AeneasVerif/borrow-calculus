/-
  BorrowCheck.LLBCA.Proofs.Ghost.Protected — helpers for RC-5 (`protected`, and the
  `lifetimes(Γ_b)` added to the `Fresh` set of `-FnPtr-Pos`).
-/
module

public import BorrowCheck.LLBCA.Polarity
public import BorrowCheck.LLBCA.Proofs.Ghost.PureType
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.BC

/-- Drop the protection-context lifetimes from the `Fresh` set of `-FnPtr-Pos`. -/
theorem Fresh.dropBase {n : Nat} {βs : List Lifetime} {L L' G A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ L' ∪ G ∪ A ∪ B)) : Fresh n βs (L ∪ G ∪ A ∪ B) :=
  h.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)

/-- Add the protection-context lifetimes to the `Fresh` set of `-FnPtr-Pos`. -/
theorem Fresh.addBase {n : Nat} {βs : List Lifetime} {L L' G A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ G ∪ A ∪ B)) (h' : ∀ β ∈ βs, β ∉ L') :
    Fresh n βs (L ∪ L' ∪ G ∪ A ∪ B) := by
  refine Fresh.of_forall h.1 h.2.1 (fun β hβ hm => ?_)
  simp only [Finset.mem_union] at hm
  have h0 := h.not_mem hβ
  simp only [Finset.mem_union, not_or] at h0
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · exact h0.1.1.1 hm
  · exact h' β hβ hm
  · exact h0.1.1.2 hm
  · exact h0.1.2 hm
  · exact h0.2 hm

/-- The protection-context lifetimes, from the `Fresh` set of `-FnPtr-Pos`. -/
theorem Fresh.not_mem_base {n : Nat} {βs : List Lifetime} {L L' G A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ L' ∪ G ∪ A ∪ B)) : ∀ β ∈ βs, β ∉ L' := fun β hβ hm =>
  h.not_mem hβ (by simp only [Finset.mem_union]; tauto)

end BorrowCheck.BC

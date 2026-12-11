module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

@[expose] public section

/-! # The subjects of the stored clause `outer_nf_syn` (round m402A)

Proof-only (`reports/bc3-wA-m402.md`). Round m402A switches the stored clause `outer_nf_syn`
(`Env.OuterNFSyn_m349I`) to V1's form (`reports/bc3-wI-m363.md` cp. 4–5): no activated-content
disjunct, and V1's carried fact OuterRbEq (m363I cp. 3) as one more kind of subject — a reserved
borrow whose borrow lifetime differs from its initial lifetime (`Value.RbNeAt_m402A`, subject of its
initial lifetime). This file is the value-level kit of the subjects `Value.SubjA_m402A` (landing
subjects or such reserved borrows): split at a node, read back, kept by a write not above them, and
the node kinds at a subject node. A reserved borrow has no child, so it is never strictly above a
write.
-/

namespace BorrowCheck.LLBCA

/-- A reserved borrow has no child. -/
theorem Value.resBorrow_childAt_m402A {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty}
    {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty} (e : PathElem) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).childAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- Nothing is read strictly below a reserved borrow. -/
theorem Value.resBorrow_read_nil_m402A {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty}
    {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty} {Z : PathElems}
    {y : Value} (hr : Read (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) Z y) : Z = [] := by
  cases Z with
  | nil => rfl
  | cons e T =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [Value.resBorrow_childAt_m402A] at hc
      cases hc

/-- An `RbNeAt` subject read at `P` is an `RbNeAt` node read at `P`. -/
theorem Value.RbNeAt_m402A.split {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.RbNeAt_m402A P a) : ∃ n, Read root P n ∧ n.RbNeAt_m402A [] a := by
  obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := h
  exact ⟨_, hr, res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, .base rfl rfl, hne⟩

/-- An `RbNeAt` subject of a sub-value is one of the root. -/
theorem Value.RbNeAt_m402A.append {root v : Value} {π P : PathElems} {a : Lifetime}
    (hr : Read root π v) (h : v.RbNeAt_m402A P a) : root.RbNeAt_m402A (π ++ P) a := by
  obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr', hne⟩ := h
  exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.append hr', hne⟩

/-- The node of an `RbNeAt` subject at the root. -/
theorem Value.RbNeAt_m402A.nil_cases {n : Value} {a : Lifetime} (h : n.RbNeAt_m402A [] a) :
    ∃ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
      n = .resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f ∧ β₀ ≠ a := by
  obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := h
  exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, (Read.det hr (.base rfl rfl)).symm, hne⟩

/-- **An `RbNeAt` subject is kept by a write not above it** (nothing is written below a reserved
    borrow). -/
theorem Value.RbNeAt_m402A.write {root root' x : Value} {W P : PathElems} {a : Lifetime}
    (h : root.RbNeAt_m402A P a) (hw : Write root W x root') (hW : ¬ W <+: P) :
    root'.RbNeAt_m402A P a := by
  obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := h
  obtain ⟨n', hr', hn'⟩ := Write.read_not_below_tuD hw hr hW
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr', hne⟩
  · obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := []) (by rw [List.append_nil]; exact hwZ)
    exact absurd (Value.resBorrow_read_nil_m402A hu) hZ

/-! ### The subjects -/

/-- A subject read at `P` is a subject node read at `P`. -/
theorem Value.SubjA_m402A.split {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.SubjA_m402A P a) : ∃ n, Read root P n ∧ n.SubjA_m402A [] a := by
  rcases h with h | h
  · obtain ⟨n, hr, hn⟩ := Value.LandSubjectAt.split_tuD h
    exact ⟨n, hr, .inl hn⟩
  · obtain ⟨n, hr, hn⟩ := h.split
    exact ⟨n, hr, .inr hn⟩

/-- A subject node read at `P` is a subject at `P`. -/
theorem Value.SubjA_m402A.of_read {root n : Value} {P : PathElems} {a : Lifetime}
    (hr : Read root P n) (h : n.SubjA_m402A [] a) : root.SubjA_m402A P a := by
  rcases h with h | h
  · exact .inl (Value.LandSubjectAt.of_read_tuD hr h)
  · have h' := h.append hr
    rw [List.append_nil] at h'
    exact .inr h'

/-- A subject of a sub-value is one of the root. -/
theorem Value.SubjA_m402A.append {root v : Value} {π P : PathElems} {a : Lifetime}
    (hr : Read root π v) (h : v.SubjA_m402A P a) : root.SubjA_m402A (π ++ P) a := by
  rcases h with h | h
  · exact .inl (Value.LandSubjectAt.append hr h)
  · exact .inr (h.append hr)

/-- **A subject is kept by a write not above it.** -/
theorem Value.SubjA_m402A.write {root root' x : Value} {W P : PathElems} {a : Lifetime}
    (h : root.SubjA_m402A P a) (hw : Write root W x root') (hW : ¬ W <+: P) :
    root'.SubjA_m402A P a := by
  rcases h with h | h
  · exact .inl (Value.LandSubjectAt.write_tuD h hw hW)
  · exact .inr (h.write hw hW)

/-- A subject at the root: a landing subject or a reserved borrow of initial lifetime `a` with a
    different borrow lifetime. -/
theorem Value.SubjA_m402A.nil_cases {n : Value} {a : Lifetime} (h : n.SubjA_m402A [] a) :
    n.LandSubjectAt [] a ∨
      ∃ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty) (β₀ : Lifetime)
        (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
        n = .resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f ∧ β₀ ≠ a := by
  rcases h with h | h
  · exact .inl h
  · exact .inr h.nil_cases

/-- Proof-only (round m402A): the node kinds that can be subjects of `outer_nf_syn` (landing
    subjects and reserved borrows). -/
def Value.isSubjA_m402A : Value → Bool
  | .mutLoan .. | .virtualMutLoan .. | .resLoan .. | .cyclicResLoan .. | .resBorrow .. => true
  | _ => false

/-- **A node of another kind is no subject.** -/
theorem Value.noSubjA_of_m402A {x : Value} (hx : x.isSubjA_m402A = false) :
    ∀ a, ¬ x.SubjA_m402A [] a := by
  intro a h
  rcases h with h | h
  · rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | hsn
    · simp [Value.isSubjA_m402A] at hx
    · simp [Value.isSubjA_m402A] at hx
    · simp [Value.isSubjA_m402A] at hx
    · cases x with
      | resLoan => simp [Value.isSubjA_m402A] at hx
      | cyclicResLoan => simp [Value.isSubjA_m402A] at hx
      | _ => simp [Value.SoftNode] at hsn
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := h.nil_cases
    simp [Value.isSubjA_m402A] at hx

/-- A node that is no landing subject and no reserved borrow is no subject. -/
theorem Value.not_subjA_of_m402A {x : Value} (hL : ∀ a, ¬ x.LandSubjectAt [] a)
    (hR : ∀ res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f, x ≠ .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    ∀ a, ¬ x.SubjA_m402A [] a := by
  intro a h
  rcases h with h | h
  · exact hL a h
  · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, -⟩ := h.nil_cases
    exact hR res ℓ a α τ_p τs β₀ β τ_f_0 τ_f rfl

/-- A write strictly below a subject node keeps it a subject of the same lifetime (a reserved
    borrow has nothing below it). -/
theorem Value.SubjA_m402A.fwd {n n' x : Value} {Z : PathElems} {a : Lifetime}
    (h : n.SubjA_m402A [] a) (hw : Write n Z x n') (hZ : Z ≠ []) : n'.SubjA_m402A [] a := by
  rcases h with h | h
  · exact .inl (Value.LandSubjectAt.fwd_tuD h hw hZ)
  · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, -⟩ := h.nil_cases
    obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := []) (by rw [List.append_nil]; exact hw)
    exact absurd (Value.resBorrow_read_nil_m402A hu) hZ

/-- Proof-only (round m402A): the reserved-borrow node kind. -/
def Value.isRb_m402A : Value → Bool
  | .resBorrow .. => true
  | _ => false

/-- A node that is no reserved borrow is no `RbNeAt` subject. -/
theorem Value.noRbNe_of_m402A {x : Value} (hx : x.isRb_m402A = false) :
    ∀ a, ¬ x.RbNeAt_m402A [] a := by
  intro a h
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := h.nil_cases
  simp [Value.isRb_m402A] at hx


end BorrowCheck.LLBCA

end

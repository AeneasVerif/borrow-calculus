import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Retarget
import Mathlib.Order.Preorder.Finite

namespace BorrowCheck.LLBCA

theorem DirectBorrowDep.source_mem_acyclic
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : DirectBorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  cases h with
  | mutLoan hsource htarget hread hinner
  | mutBorrow hsource htarget hread hinner =>
      subst_vars
      exact hread.loanSet_subset
        (by simp [Value.loanSet, Value.loans])

theorem BorrowDep.source_mem_acyclic
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : BorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  induction h with
  | single hedge =>
      exact hedge.source_mem_acyclic
  | tail hprefix hlast ih =>
      exact ih

theorem BorrowDep.map_direct_acyclic {Ω Ω' : Env}
    (hmap : ∀ {ℓ ℓ' : LoanId},
      DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ') :
    ∀ {ℓ ℓ' : LoanId},
      BorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ' := by
  intro ℓ ℓ' hdep
  induction hdep with
  | single hedge =>
      exact hmap hedge
  | tail hprefix hlast ih =>
      exact ih.trans (hmap hlast)

theorem Env.BorrowAcyclic.of_direct_origin
    {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId},
      DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ') :
    Ω'.BorrowAcyclic := by
  intro ℓ hmem hcycle
  have hcycle' := hcycle.map_direct_acyclic hmap
  exact hacyc ℓ hcycle'.source_mem_acyclic hcycle'

theorem Env.BorrowAcyclic.exists_leaf {Ω : Env}
    {S : Finset LoanId}
    (hacyc : Ω.BorrowAcyclic)
    (hne : S.Nonempty) :
    ∃ ℓ ∈ S, ∀ k ∈ S, ¬ BorrowDep Ω ℓ k := by
  let T := {ℓ : LoanId // ℓ ∈ S}
  letI : PartialOrder T := {
    le a b := a = b ∨ BorrowDep Ω a b
    le_refl a := Or.inl rfl
    le_trans a b c hab hbc := by
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inr (hab.trans hbc)
    le_antisymm a b hab hba := by
      rcases hab with hab | hab
      · exact hab
      · rcases hba with hba | hba
        · exact hba.symm
        · have hcycle := hab.trans hba
          exact (hacyc a hab.source_mem_acyclic hcycle).elim
  }
  have hnonempty : Set.Nonempty (Set.univ : Set T) := by
    obtain ⟨ℓ, hℓ⟩ := hne
    exact ⟨⟨ℓ, hℓ⟩, Set.mem_univ _⟩
  obtain ⟨leaf, hleaf⟩ :=
    (Set.univ : Set T).toFinite.exists_maximal hnonempty
  refine ⟨leaf, leaf.property, ?_⟩
  intro k hk hdep
  let target : T := ⟨k, hk⟩
  have hle : leaf ≤ target := Or.inr hdep
  have hback : target ≤ leaf :=
    hleaf.2 (Set.mem_univ target) hle
  rcases hback with hEq | hback
  · have hvalue : k = leaf := congrArg Subtype.val hEq
    subst k
    exact hacyc leaf hdep.source_mem_acyclic hdep
  · exact hacyc leaf hdep.source_mem_acyclic
      (hdep.trans hback)

end BorrowCheck.LLBCA

/-
  BorrowCheck.BC.Proofs.StatementRank — a structural size of statements, used
  as a termination measure by proofs recursing over statements and their
  evaluation derivations

  The automatically generated `sizeOf` is unusable for this purpose: the arms of
  a `switch`/`match` are a `PartialMap`, whose `get` field is a function, and
  `sizeOf` ignores function fields, so `sizeOf` of an arm is not bounded by
  `sizeOf` of the statement.
-/
module

public import BorrowCheck.BC.Statement
public import BorrowCheck.BC.Proofs.PartialMap

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- A structural size of a statement, strictly larger than the size of every
    block it contains. -/
def Statement.rank : Statement → Nat
  | .switch _ branches fallback =>
      Statement.litBranchesRank branches + Statement.fallbackRank fallback + 1
  | .match _ branches => Statement.ctorBranchesRank branches + 1
  | .loop b => Statement.blockRank b + 1
  | .assign _ _ | .abort | .free _ | .call _ _ _ _ _ | .callPtr _ _ _ _ | .return | .break _
  | .continue _ | .nop => 0

def Statement.blockRank : List Statement → Nat
  | [] => 0
  | s :: b => Statement.rank s + Statement.blockRank b + 1

def Statement.litBranchesRank : PartialMap Literal.Val (List Statement) → Nat
  | ⟨dom, get⟩ => (dom.attach.sup fun k => Statement.blockRank (get k.1 k.2)) + 1

def Statement.ctorBranchesRank : PartialMap Nat (List Statement) → Nat
  | ⟨dom, get⟩ => (dom.attach.sup fun k => Statement.blockRank (get k.1 k.2)) + 1

def Statement.fallbackRank : Option (List Statement) → Nat
  | none => 0
  | some b => Statement.blockRank b + 1
end

namespace Statement

theorem blockRank_get_lt_litBranchesRank (dom : Finset Literal.Val)
    (get : (k : Literal.Val) → k ∈ dom → List Statement) (k : Literal.Val) (h : k ∈ dom) :
    blockRank (get k h) < litBranchesRank ⟨dom, get⟩ := by
  have hle : blockRank (get k h) ≤ dom.attach.sup fun k => blockRank (get k.1 k.2) :=
    Finset.le_sup (f := fun k : dom => blockRank (get k.1 k.2)) (Finset.mem_attach dom ⟨k, h⟩)
  rw [litBranchesRank]
  omega

theorem blockRank_get_lt_ctorBranchesRank (dom : Finset Nat)
    (get : (k : Nat) → k ∈ dom → List Statement) (k : Nat) (h : k ∈ dom) :
    blockRank (get k h) < ctorBranchesRank ⟨dom, get⟩ := by
  have hle : blockRank (get k h) ≤ dom.attach.sup fun k => blockRank (get k.1 k.2) :=
    Finset.le_sup (f := fun k : dom => blockRank (get k.1 k.2)) (Finset.mem_attach dom ⟨k, h⟩)
  rw [ctorBranchesRank]
  omega

theorem blockRank_lt_litBranchesRank {branches : PartialMap Literal.Val (List Statement)}
    {lv : Literal.Val} {b : List Statement} (hb : branches[lv]? = some b) :
    blockRank b < litBranchesRank branches := by
  obtain ⟨hmem, hget⟩ := PartialMap.getElem?_eq_some_iff.1 hb
  subst hget
  exact blockRank_get_lt_litBranchesRank branches.dom branches.get lv hmem

theorem blockRank_lt_ctorBranchesRank {branches : PartialMap Nat (List Statement)}
    {c : Nat} {b : List Statement} (hb : branches[c]? = some b) :
    blockRank b < ctorBranchesRank branches := by
  obtain ⟨hmem, hget⟩ := PartialMap.getElem?_eq_some_iff.1 hb
  subst hget
  exact blockRank_get_lt_ctorBranchesRank branches.dom branches.get c hmem

theorem litBranchesRank_lt_switch (p : Place)
    (branches : PartialMap Literal.Val (List Statement)) (fallback : Option (List Statement)) :
    litBranchesRank branches < rank (.switch p branches fallback) := by
  rw [rank]
  omega

theorem fallbackRank_lt_switch (p : Place)
    (branches : PartialMap Literal.Val (List Statement)) (fallback : Option (List Statement)) :
    fallbackRank fallback < rank (.switch p branches fallback) := by
  rw [rank]
  omega

theorem ctorBranchesRank_lt_match (p : Place) (branches : PartialMap Nat (List Statement)) :
    ctorBranchesRank branches < rank (.match p branches) := by
  rw [rank]
  omega

theorem blockRank_lt_switch_branch {p : Place}
    {branches : PartialMap Literal.Val (List Statement)} {fallback : Option (List Statement)}
    {lv : Literal.Val} {b : List Statement} (hb : branches[lv]? = some b) :
    blockRank b < rank (.switch p branches fallback) :=
  (blockRank_lt_litBranchesRank hb).trans (litBranchesRank_lt_switch p branches fallback)

theorem blockRank_lt_switch_fallback (p : Place)
    (branches : PartialMap Literal.Val (List Statement)) (b : List Statement) :
    blockRank b < rank (.switch p branches (some b)) := by
  have h := fallbackRank_lt_switch p branches (some b)
  rw [fallbackRank] at h
  omega

theorem blockRank_lt_match_branch {p : Place} {branches : PartialMap Nat (List Statement)}
    {c : Nat} {b : List Statement} (hb : branches[c]? = some b) :
    blockRank b < rank (.match p branches) :=
  (blockRank_lt_ctorBranchesRank hb).trans (ctorBranchesRank_lt_match p branches)

theorem blockRank_lt_loop (b : List Statement) : blockRank b < rank (.loop b) := by
  rw [rank]
  omega

theorem blockRank_lt_fallback (b : List Statement) : blockRank b < fallbackRank (some b) := by
  rw [fallbackRank]
  omega

theorem rank_lt_blockRank_cons (s : Statement) (b : List Statement) :
    rank s < blockRank (s :: b) := by
  rw [blockRank]
  omega

theorem blockRank_lt_blockRank_cons (s : Statement) (b : List Statement) :
    blockRank b < blockRank (s :: b) := by
  rw [blockRank]
  omega

end Statement

/-- Close `rank`-decrease goals for one recursive call into a sub-statement,
    sub-block, or arm map of a statement. -/
macro "statement_rank_lemma" : tactic => `(tactic| first
  | exact BorrowCheck.BC.Statement.blockRank_lt_switch_branch ‹_›
  | exact BorrowCheck.BC.Statement.blockRank_lt_match_branch ‹_›
  | exact BorrowCheck.BC.Statement.blockRank_lt_switch_fallback _ _ _
  | exact BorrowCheck.BC.Statement.blockRank_lt_loop _
  | exact BorrowCheck.BC.Statement.rank_lt_blockRank_cons _ _
  | exact BorrowCheck.BC.Statement.blockRank_lt_blockRank_cons _ _
  | exact BorrowCheck.BC.Statement.blockRank_get_lt_litBranchesRank _ _ _ _
  | exact BorrowCheck.BC.Statement.blockRank_get_lt_ctorBranchesRank _ _ _ _
  | exact BorrowCheck.BC.Statement.litBranchesRank_lt_switch _ _ _
  | exact BorrowCheck.BC.Statement.fallbackRank_lt_switch _ _ _
  | exact BorrowCheck.BC.Statement.ctorBranchesRank_lt_match _ _
  | exact BorrowCheck.BC.Statement.blockRank_lt_fallback _)

/-- Discharge a termination goal for a measure `rank`/`blockRank`, possibly
    paired lexicographically after a fuel component. -/
macro "statement_rank_decreasing" : tactic => `(tactic| first
  | (apply Prod.Lex.left; omega)
  | (subst_vars
     first
       | (apply Prod.Lex.right; statement_rank_lemma)
       | statement_rank_lemma))

end BorrowCheck.BC

end

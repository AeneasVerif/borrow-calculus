import BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin

open BorrowCheck.BC.Tactics

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem borrowChecks' : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · -- create: @out = Invariant(0)
    bc_run
  · -- choose: value = create::<'c>(), for a fresh lifetime 'c:
    -- value holds Invariant<'c>
    bc_fresh 'c
    bc_step
    -- if choice, with the join of the document: the frozen lifetimes 'a and 'b
    -- only; value ↦ ⊥, @out ↦ Result<Invariant<'a>, Invariant<'b>>
    bc_join { value : ⊥(Invariant<'a>), @out : Result<Invariant<'a>, Invariant<'b>> }
    · -- @out = Ok(move value): the field Invariant<'c> must become Invariant<'a>,
      -- and Invariant is invariant in its lifetime: we add 'c ≤ 'a and 'a ≤ 'c,
      -- and fuse 'c with 'a (Reorg-CollapseLifetimes); at the join, Ok(Invariant<'a>)
      -- is a subtype of Result<Invariant<'a>, Invariant<'b>> (Subtype-Cons-Adt)
      bc_step
      bc_constraint 'c 'a
      bc_constraint 'a 'c
      bc_collapse 'c 'a
      bc_step
    · -- @out = Err(move value): similarly, 'c is fused with 'b; at the join,
      -- value : ⊥(Invariant<'b>) becomes ⊥(Invariant<'a>) (Subtype-Bot)
      bc_step
      bc_constraint 'c 'b
      bc_constraint 'b 'c
      bc_collapse 'c 'b
      bc_step
    · -- after the join, evaluated once: return
      bc_run

end BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin

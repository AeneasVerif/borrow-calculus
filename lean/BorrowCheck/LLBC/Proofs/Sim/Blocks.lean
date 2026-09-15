module

public import BorrowCheck.LLBC.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBC

theorem EvalBlock.preReorg {D : BC.DeclCtx} {Ω Ω₁ : Env}
    {n : Nat} {b : BC.Block} {o : Outcome}
    (hr : Reorg D Ω Ω₁) (he : EvalBlock D Ω₁ n b o) :
    EvalBlock D Ω n b o := by
  cases he with
  | empty hb hr' ho => exact .empty hb (hr.trans hr') ho
  | seqContinue hb hr' hs ht => exact .seqContinue hb (hr.trans hr') hs ht
  | seqExit hb hr' hs hn => exact .seqExit hb (hr.trans hr') hs hn

theorem EvalBlock.cons_first {D : BC.DeclCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {tail : BC.Block} {o : Outcome}
    (h : EvalBlock D Ω n (s :: tail) o) :
    ∃ Ω₁ o₁, Reorg D Ω Ω₁ ∧ EvalStmt D Ω₁ n s o₁ := by
  cases h with
  | empty hb hr ho => cases hb
  | seqContinue hb hr hs ht => cases hb; exact ⟨_, _, hr, hs⟩
  | seqExit hb hr hs hn => cases hb; exact ⟨_, _, hr, hs⟩

end BorrowCheck.LLBC

end

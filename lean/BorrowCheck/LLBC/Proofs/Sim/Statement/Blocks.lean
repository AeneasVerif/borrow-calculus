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

theorem EvalBlock.singleton_unit_inv {D : BC.DeclCtx} {Ω Ω' : Env} {n : Nat}
    {s : BC.Statement} (h : EvalBlock D Ω n [s] (.state .unit Ω')) :
    ∃ Ω₁ Ω₂, Reorg D Ω Ω₁ ∧ EvalStmt D Ω₁ n s (.state .unit Ω₂) ∧
      Reorg D Ω₂ Ω' := by
  cases h with
  | empty hb hr ho => cases hb
  | seqContinue hb hr hs ht =>
      cases hb
      cases ht with
      | empty hb ht ho =>
          cases ho
          exact ⟨_, _, hr, hs, ht⟩
      | seqContinue hb => cases hb
      | seqExit hb => cases hb
  | seqExit hb hr hs hn =>
      simp [Outcome.isUnit] at hn

theorem EvalStmt.return_outcome {D : BC.DeclCtx} {Ω : Env} {n : Nat} {o : Outcome}
    (h : EvalStmt D Ω n .return o) : o = .state .return Ω := by
  cases h with
  | «return» hs ho => exact ho
  | abort hs | nop hs | «break» hs | «continue» hs | assign hs | assignAbort hs | free hs
  | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs
  | loopContinue hs | loopExit hs | callOutOfFuel hs | callBodyReturn hs
  | callBodyStop hs | callPtrOutOfFuel hs | callPtrBodyReturn hs
  | callPtrBodyStop hs => cases hs

/-- A legal continuation fragment: put reorganization before the final return,
    not after a standalone return statement or inside a new call-rule slot. -/
theorem EvalBlock.singleton_return_postReorg {D : BC.DeclCtx} {Ω Ω' Ω'' : Env}
    {n : Nat} (h : EvalBlock D Ω n [.return] (.state .return Ω'))
    (hr : Reorg D Ω' Ω'') : EvalBlock D Ω n [.return] (.state .return Ω'') := by
  cases h with
  | empty hb => cases hb
  | seqContinue hb hp hs ht =>
      cases hb
      have he := hs.return_outcome
      cases he
  | seqExit hb hp hs hn =>
      cases hb
      have he := hs.return_outcome
      cases he
      exact .seqExit rfl (hp.trans hr) (.return rfl rfl) (by simp [Outcome.isUnit])

end BorrowCheck.LLBC

end

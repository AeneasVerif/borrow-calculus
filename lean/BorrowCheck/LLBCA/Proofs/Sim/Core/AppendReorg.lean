/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.AppendReorg — a reorganization after the end of a block
  (`reports/callee-o9-design.md` §4, the undo at the callee's exit).

  An evaluation ending in a state `(r, Γ', Ω')` followed by a `Reorg` from `(Γ', Ω')` is an
  evaluation ending in the reorganized state: the `Reorg` is absorbed by the last
  `Eval-Block-Empty` or by the `Reorg` of the last `Eval-Block-Seq-Exit` (in front of
  `Eval-Return`, `Eval-Break` or `Eval-Continue`), through the branches of `Eval-Switch-*`,
  `Eval-Match` and `Eval-Loop-*`. As in `Sim/Core/Fuel.lean`, the mutual recursor
  `EvalStmt.rec` is used directly.
-/
module

public import BorrowCheck.LLBCA.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-- `lift` on a state only reads its result. -/
theorem Outcome.lift_state_inv {r₀ : BC.Result} {Γ : LftCtx} {Ω : Env} {o' : Outcome}
    (h : (Outcome.state r₀ Γ Ω).lift = some o') :
    ∃ r, o' = .state r Γ Ω ∧ ∀ Γ' Ω', (Outcome.state r₀ Γ' Ω').lift = some (.state r Γ' Ω') := by
  cases r₀ with
  | unit => cases h
  | «return» =>
      cases h
      exact ⟨_, rfl, fun _ _ => rfl⟩
  | «break» n =>
      cases n with
      | zero =>
          cases h
          exact ⟨_, rfl, fun _ _ => rfl⟩
      | succ n =>
          cases h
          exact ⟨_, rfl, fun _ _ => rfl⟩
  | «continue» n =>
      cases n with
      | zero => cases h
      | succ n =>
          cases h
          exact ⟨_, rfl, fun _ _ => rfl⟩

private theorem EvalBlock.appendReorg_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
    (h : EvalBlock D Δ Γ Ω n b o) :
    ∀ r Γ' Ω' Γ'' Ω'', o = .state r Γ' Ω' → Reorg D Δ Γ' Ω' Γ'' Ω'' →
      EvalBlock D Δ Γ Ω n b (.state r Γ'' Ω'') := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun Γ Ω n s o _ =>
      ∀ r Γ' Ω' Γ'' Ω'', o = .state r Γ' Ω' → r ≠ .unit → Reorg D Δ Γ' Ω' Γ'' Ω'' →
        ∀ Γ₀ Ω₀, Reorg D Δ Γ₀ Ω₀ Γ Ω →
          ∃ Γ₁ Ω₁, Reorg D Δ Γ₀ Ω₀ Γ₁ Ω₁ ∧ EvalStmt D Δ Γ₁ Ω₁ n s (.state r Γ'' Ω''))
    (motive_2 := fun Γ Ω n b o _ =>
      ∀ r Γ' Ω' Γ'' Ω'', o = .state r Γ' Ω' → Reorg D Δ Γ' Ω' Γ'' Ω'' →
        EvalBlock D Δ Γ Ω n b (.state r Γ'' Ω''))
  case abort =>
      intros
      rename_i ho _ _ _ _ _ he _ _ _ _ _
      rw [ho] at he
      cases he
  case nop =>
      intros
      rename_i ho _ _ _ _ _ he hr _ _ _ _
      rw [ho] at he
      cases he
      exact absurd rfl hr
  case «return» =>
      intros
      rename_i hs ho _ _ _ _ _ he _ hreo _ _ hpre
      rw [ho] at he
      cases he
      exact ⟨_, _, hpre.trans hreo, .return hs rfl⟩
  case «break» =>
      intros
      rename_i hs ho _ _ _ _ _ he _ hreo _ _ hpre
      rw [ho] at he
      cases he
      exact ⟨_, _, hpre.trans hreo, .break hs rfl⟩
  case «continue» =>
      intros
      rename_i hs ho _ _ _ _ _ he _ hreo _ _ hpre
      rw [ho] at he
      cases he
      exact ⟨_, _, hpre.trans hreo, .continue hs rfl⟩
  case assign =>
      intros
      rename_i ho _ _ _ _ _ he hr _ _ _ _
      rw [ho] at he
      cases he
      exact absurd rfl hr
  case assignAbort =>
      intros
      rename_i ho _ _ _ _ _ he _ _ _ _ _
      rw [ho] at he
      cases he
  case free =>
      intros
      rename_i ho _ _ _ _ _ he hr _ _ _ _
      rw [ho] at he
      cases he
      exact absurd rfl hr
  case switchBranch =>
      intros
      rename_i hs hplace hbranch _ ih r Γ' Ω' Γ'' Ω'' he _ hreo _ _ hpre
      exact ⟨_, _, hpre, .switchBranch hs hplace hbranch (ih r Γ' Ω' Γ'' Ω'' he hreo)⟩
  case switchFallback =>
      intros
      rename_i hs hplace hother _ ih r Γ' Ω' Γ'' Ω'' he _ hreo _ _ hpre
      exact ⟨_, _, hpre, .switchFallback hs hplace hother (ih r Γ' Ω' Γ'' Ω'' he hreo)⟩
  case switchSymbolic =>
      intros
      rename_i hs hdom htrue hfalse haccess hplace hexp _ ih r Γ' Ω' Γ'' Ω'' he _ hreo _ _
        hpre
      exact ⟨_, _, hpre, .switchSymbolic hs hdom htrue hfalse haccess hplace hexp
        (ih r Γ' Ω' Γ'' Ω'' he hreo)⟩
  case «match» =>
      intros
      rename_i hs hreorg hplace hbranch hrefine _ ih r Γ' Ω' Γ'' Ω'' he _ hreo _ _ hpre
      exact ⟨_, _, hpre, .match hs hreorg hplace hbranch hrefine (ih r Γ' Ω' Γ'' Ω'' he hreo)⟩
  case loopOutOfFuel =>
      intros
      rename_i ho _ _ _ _ _ he _ _ _ _ _
      rw [ho] at he
      cases he
  case loopContinue =>
      intros
      rename_i hs hn hleΓ hsubΩ hliveΩ _ _ ihblock ihstmt r Γ' Ω' Γ'' Ω'' he hr hreo _ _ hpre
      obtain ⟨Γ₂, Ω₂, hr₂, hst⟩ := ihstmt r Γ' Ω' Γ'' Ω'' he hr hreo _ _ .refl
      exact ⟨_, _, hpre, .loopContinue hs hn hleΓ hsubΩ hliveΩ
        (ihblock (.continue 0) _ _ Γ₂ Ω₂ rfl hr₂) hst⟩
  case loopExit =>
      intros
      rename_i o hs hn hleΓ hsubΩ hliveΩ _ hlift ih r Γ' Ω' Γ'' Ω'' he hr hreo _ _ hpre
      cases o with
      | abort =>
          cases hlift
          cases he
      | outOfFuel =>
          cases hlift
          cases he
      | state r₀ Γx Ωx =>
          obtain ⟨r', ho', hl⟩ := Outcome.lift_state_inv hlift
          rw [he] at ho'
          cases ho'
          refine ⟨_, _, hpre, .loopExit hs hn hleΓ hsubΩ hliveΩ
            (ih r₀ Γ' Ω' Γ'' Ω'' rfl hreo) (hl Γ'' Ω'')⟩
  case callOutOfFuel =>
      intros
      rename_i ho _ _ _ _ _ he _ _ _ _ _
      rw [ho] at he
      cases he
  case callBodyReturn =>
      intros
      rename_i ho _ _ _ _ _ _ he hr _ _ _ _
      rw [ho] at he
      cases he
      exact absurd rfl hr
  case callBodyStop =>
      intros
      rename_i hstop _ _ _ _ _ _ he _ _ _ _ _
      rw [he] at hstop
      rcases hstop with h | h
      · cases h
      · cases h
  case callPtrOutOfFuel =>
      intros
      rename_i ho _ _ _ _ _ he _ _ _ _ _
      rw [ho] at he
      cases he
  case callPtrBodyReturn =>
      intros
      rename_i ho _ _ _ _ _ _ he hr _ _ _ _
      rw [ho] at he
      cases he
      exact absurd rfl hr
  case callPtrBodyStop =>
      intros
      rename_i hstop _ _ _ _ _ _ he _ _ _ _ _
      rw [he] at hstop
      rcases hstop with h | h
      · cases h
      · cases h
  case empty =>
      intros
      rename_i hb hreorg ho _ _ _ _ _ he hreo
      rw [ho] at he
      cases he
      exact .empty hb (hreorg.trans hreo) rfl
  case seqContinue =>
      intros
      rename_i hb hreorg hstmt _ _ ihblock r Γ' Ω' Γ'' Ω'' he hreo
      exact .seqContinue hb hreorg hstmt (ihblock r Γ' Ω' Γ'' Ω'' he hreo)
  case seqExit =>
      intros
      rename_i hb hreorg _ hunit ih r Γ' Ω' Γ'' Ω'' he hreo
      have hr : r ≠ .unit := by
        rintro rfl
        exact hunit ⟨_, _, he⟩
      obtain ⟨Γ₁, Ω₁, hpre, hst⟩ := ih r Γ' Ω' Γ'' Ω'' he hr hreo _ _ hreorg
      refine .seqExit hb hpre hst ?_
      rintro ⟨_, _, h⟩
      cases h
      exact hr rfl

/-- **A reorganization after the end of a block.** -/
theorem EvalBlock.appendReorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' Γ'' : LftCtx} {Ω Ω' Ω'' : Env} {n : Nat} {b : Block} {r : BC.Result}
    (h : EvalBlock D Δ Γ Ω n b (.state r Γ' Ω')) (hr : Reorg D Δ Γ' Ω' Γ'' Ω'') :
    EvalBlock D Δ Γ Ω n b (.state r Γ'' Ω'') :=
  EvalBlock.appendReorg_aux h r Γ' Ω' Γ'' Ω'' rfl hr

end BorrowCheck.LLBCA

end

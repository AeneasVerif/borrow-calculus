module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Fuel

/-!
# Reorganizing before an exit

A block whose execution ends in a state `(r, Γ', Ω')` can end in any `Ω''` reached from `Ω'` by a
reorganization in `Γ'`: when `r` is the unit result, by the reorganization of Eval-Block-Empty;
otherwise by the reorganization of Eval-Block-Seq-Exit before the statement that exits (the
exiting statement `return`, `break` or `continue` keeps the state). Eval-Call-Body-Return has no
reorganization between the callee's `return` and the pop of its frame; this one is placed before
the `return`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- An outcome lifted out of a loop keeps its state. -/
theorem Outcome.lift_state {o : Outcome} {r : BC.Result} {Γ' : BC.LftCtx} {Ω' : Env}
    (h : o.lift = some (.state r Γ' Ω')) :
    ∃ r₀, o = .state r₀ Γ' Ω' ∧
      ∀ Ω'' : Env, (Outcome.state r₀ Γ' Ω'').lift = some (.state r Γ' Ω'') := by
  cases o with
  | abort => simp [Outcome.lift] at h
  | outOfFuel => simp [Outcome.lift] at h
  | state r₀ Γ₀ Ω₀ =>
      cases r₀ with
      | unit => simp [Outcome.lift] at h
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨.return, rfl, fun _ => rfl⟩
      | «break» m =>
          cases m with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨.break 0, rfl, fun _ => rfl⟩
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨.break (m + 1), rfl, fun _ => rfl⟩
      | «continue» m =>
          cases m with
          | zero => simp [Outcome.lift] at h
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨.continue (m + 1), rfl, fun _ => rfl⟩

/-- `EvalBlock.reorg_exit`, with the statement case: a statement exiting with a non-unit result
    is preceded by a reorganization. -/
private theorem EvalStmt.reorg_exit_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) :
    ∀ (r : BC.Result) (Γ' : BC.LftCtx) (Ω' Ω'' : Env), o = .state r Γ' Ω' → r ≠ .unit →
      Reorg D Δ Γ' Ω' Γ' Ω'' →
      ∃ Ω₀, Reorg D Δ Γ Ω Γ Ω₀ ∧ EvalStmt D Δ Γ Ω₀ n s (.state r Γ' Ω'') := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ Ω n s o _ =>
      ∀ (r : BC.Result) (Γ' : BC.LftCtx) (Ω' Ω'' : Env), o = .state r Γ' Ω' → r ≠ .unit →
        Reorg D Δ Γ' Ω' Γ' Ω'' →
        ∃ Ω₀, Reorg D Δ Γ Ω Γ Ω₀ ∧ EvalStmt D Δ Γ Ω₀ n s (.state r Γ' Ω''))
    (motive_2 := fun Γ Ω n b o _ =>
      ∀ (r : BC.Result) (Γ' : BC.LftCtx) (Ω' Ω'' : Env), o = .state r Γ' Ω' →
        Reorg D Δ Γ' Ω' Γ' Ω'' → EvalBlock D Δ Γ Ω n b (.state r Γ' Ω''))
  case abort =>
      intros
      rename_i ho r Γ' Ω' Ω'' he _ _
      rw [ho] at he
      cases he
  case nop =>
      intros
      rename_i ho r Γ' Ω' Ω'' he hne _
      rw [ho] at he
      cases he
      exact absurd rfl hne
  case «return» =>
      intros
      rename_i hs ho r Γ' Ω' Ω'' he _ hr
      rw [ho] at he
      cases he
      exact ⟨Ω'', hr, .return hs rfl⟩
  case «break» =>
      intros
      rename_i hs ho r Γ' Ω' Ω'' he _ hr
      rw [ho] at he
      cases he
      exact ⟨Ω'', hr, .break hs rfl⟩
  case «continue» =>
      intros
      rename_i hs ho r Γ' Ω' Ω'' he _ hr
      rw [ho] at he
      cases he
      exact ⟨Ω'', hr, .continue hs rfl⟩
  case assign =>
      intros
      rename_i ho r Γ' Ω' Ω'' he hne _
      rw [ho] at he
      cases he
      exact absurd rfl hne
  case assignAbort =>
      intros
      rename_i ho r Γ' Ω' Ω'' he _ _
      rw [ho] at he
      cases he
  case free =>
      intros
      rename_i ho r Γ' Ω' Ω'' he hne _
      rw [ho] at he
      cases he
      exact absurd rfl hne
  case switchBranch =>
      intros
      rename_i hs hplace hbranch _ ih r Γ' Ω' Ω'' he _ hr
      exact ⟨_, .refl, .switchBranch hs hplace hbranch (ih r Γ' Ω' Ω'' he hr)⟩
  case switchFallback =>
      intros
      rename_i hs hplace hother _ ih r Γ' Ω' Ω'' he _ hr
      exact ⟨_, .refl, .switchFallback hs hplace hother (ih r Γ' Ω' Ω'' he hr)⟩
  case switchSymbolic =>
      intros
      rename_i hs hdom htrue hfalse haccess hplace hexp _ ih r Γ' Ω' Ω'' he _ hr
      exact ⟨_, .refl,
        .switchSymbolic hs hdom htrue hfalse haccess hplace hexp (ih r Γ' Ω' Ω'' he hr)⟩
  case «match» =>
      intros
      rename_i hs hplace hbranch hη hfresh hρ hU hΓ hnil hwrite hrefine _ hvv ih r Γ' Ω' Ω'' he _ hr
      exact ⟨_, .refl,
        .match hs hplace hbranch hη hfresh hρ hU hΓ hnil hwrite hrefine (ih r Γ' Ω' Ω'' he hr) hvv⟩
  case matchVariants =>
      intros
      rename_i hs hplace hbranch hrefine _ hvv ih r Γ' Ω' Ω'' he _ hr
      exact ⟨_, .refl, .matchVariants hs hplace hbranch hrefine (ih r Γ' Ω' Ω'' he hr) hvv⟩
  case loopOutOfFuel =>
      intros
      rename_i ho r Γ' Ω' Ω'' he _ _
      rw [ho] at he
      cases he
  case loopContinue =>
      intros
      rename_i hs hn hleΓ hsubΩ hliveΩ _ _ hvv ihblock ihstmt r Γ' Ω' Ω'' he hne hr
      obtain ⟨Ω₀, hr₀, hstmt⟩ := ihstmt r Γ' Ω' Ω'' he hne hr
      exact ⟨_, .refl, .loopContinue hs hn hleΓ hsubΩ hliveΩ
        (ihblock (.continue 0) _ _ Ω₀ rfl hr₀) hstmt hvv⟩
  case loopExit =>
      intros
      rename_i hs hn hleΓ hsubΩ hliveΩ _ hlift hvv ih r Γ' Ω' Ω'' he _ hr
      subst he
      obtain ⟨r₀, rfl, hlift'⟩ := Outcome.lift_state hlift
      exact ⟨_, .refl,
        .loopExit hs hn hleΓ hsubΩ hliveΩ (ih r₀ Γ' Ω' Ω'' rfl hr) (hlift' Ω'') hvv⟩
  case callOutOfFuel =>
      intros
      rename_i ho r Γ' Ω' Ω'' he _ _
      rw [ho] at he
      cases he
  case callBodyReturn =>
      intros
      rename_i ho _ _ _ r Γ' Ω' Ω'' he hne _
      rw [ho] at he
      cases he
      exact absurd rfl hne
  case callBodyStop =>
      intros
      rename_i hstop _ _ r Γ' Ω' Ω'' he _ _
      subst he
      rcases hstop with h | h
      · cases h
      · cases h
  case callPtrOutOfFuel =>
      intros
      rename_i ho r Γ' Ω' Ω'' he _ _
      rw [ho] at he
      cases he
  case callPtrBodyReturn =>
      intros
      rename_i ho _ _ _ r Γ' Ω' Ω'' he hne _
      rw [ho] at he
      cases he
      exact absurd rfl hne
  case callPtrBodyStop =>
      intros
      rename_i hstop _ _ r Γ' Ω' Ω'' he _ _
      subst he
      rcases hstop with h | h
      · cases h
      · cases h
  case empty =>
      intros
      rename_i hb hreorg ho r Γ' Ω' Ω'' he hr
      rw [ho] at he
      cases he
      exact .empty hb (hreorg.trans hr) rfl
  case seqContinue =>
      intros
      rename_i hb hreorg hstmt _ _ ihblock r Γ' Ω' Ω'' he hr
      exact .seqContinue hb hreorg hstmt (ihblock r Γ' Ω' Ω'' he hr)
  case seqExit =>
      intros
      rename_i hb hreorg _ hunit ih r Γ' Ω' Ω'' he hr
      subst he
      have hne : r ≠ .unit := by
        rintro rfl
        exact hunit ⟨_, _, rfl⟩
      obtain ⟨Ω₀, hr₀, hstmt⟩ := ih r Γ' Ω' Ω'' rfl hne hr
      refine .seqExit hb (hreorg.trans hr₀) hstmt ?_
      rintro ⟨_, _, he⟩
      cases he
      exact hne rfl

/-- **A reorganization after a block's last state** can be placed inside the block. -/
theorem EvalBlock.reorg_exit {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' Ω'' : Env} {n : Nat} {b : BC.Block} {r : BC.Result}
    (h : EvalBlock D Δ Γ Ω n b (.state r Γ' Ω')) (hr : Reorg D Δ Γ' Ω' Γ' Ω'') :
    EvalBlock D Δ Γ Ω n b (.state r Γ' Ω'') := by
  revert hr
  generalize ho : Outcome.state r Γ' Ω' = o at h
  revert ho
  apply EvalBlock.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Ω n b o _ =>
      Outcome.state r Γ' Ω' = o → Reorg D Δ Γ' Ω' Γ' Ω'' →
        EvalBlock D Δ Γ Ω n b (.state r Γ' Ω''))
  case abort =>
      intros
      trivial
  case nop =>
      intros
      trivial
  case «return» =>
      intros
      trivial
  case «break» =>
      intros
      trivial
  case «continue» =>
      intros
      trivial
  case assign =>
      intros
      trivial
  case assignAbort =>
      intros
      trivial
  case free =>
      intros
      trivial
  case switchBranch =>
      intros
      trivial
  case switchFallback =>
      intros
      trivial
  case switchSymbolic =>
      intros
      trivial
  case «match» =>
      intros
      trivial
  case matchVariants =>
      intros
      trivial
  case loopOutOfFuel =>
      intros
      trivial
  case loopContinue =>
      intros
      trivial
  case loopExit =>
      intros
      trivial
  case callOutOfFuel =>
      intros
      trivial
  case callBodyReturn =>
      intros
      trivial
  case callBodyStop =>
      intros
      trivial
  case callPtrOutOfFuel =>
      intros
      trivial
  case callPtrBodyReturn =>
      intros
      trivial
  case callPtrBodyStop =>
      intros
      trivial
  case empty =>
      intros
      rename_i hb hreorg ho he hr
      rw [ho] at he
      cases he
      exact .empty hb (hreorg.trans hr) rfl
  case seqContinue =>
      intros
      rename_i hb hreorg hstmt _ _ ihblock he hr
      exact .seqContinue hb hreorg hstmt (ihblock he hr)
  case seqExit =>
      intros
      rename_i hb hreorg hstmt hunit _ he hr
      subst he
      have hne : r ≠ .unit := by
        rintro rfl
        exact hunit ⟨_, _, rfl⟩
      obtain ⟨Ω₀, hr₀, hstmt'⟩ := hstmt.reorg_exit_aux r Γ' Ω' Ω'' rfl hne hr
      refine .seqExit hb (hreorg.trans hr₀) hstmt' ?_
      rintro ⟨_, _, he⟩
      cases he
      exact hne rfl

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBC.EvalStatement
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Reorganization
@[expose] public section

namespace BorrowCheck.LLBC

private theorem Outcome.lift_state_transport {o : Outcome} {r : BC.Result} {Ω : Env}
    (h : o.lift = some (.state r Ω)) :
    ∃ r₀, o = .state r₀ Ω ∧
      ∀ Ω', (Outcome.state r₀ Ω').lift = some (.state r Ω') := by
  cases o with
  | abort => cases h
  | outOfFuel => cases h
  | state r₀ Ω₀ =>
      cases r₀ with
      | unit => cases h
      | «return» =>
          cases h
          exact ⟨.return, rfl, fun _ => rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              cases h
              exact ⟨.break 0, rfl, fun _ => rfl⟩
          | succ n =>
              cases h
              exact ⟨.break (n + 1), rfl, fun _ => rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases h
          | succ n =>
              cases h
              exact ⟨.continue (n + 1), rfl, fun _ => rfl⟩

theorem EvalBlock.reorg_suffix {D : BC.DeclCtx} {Ω : Env} {n : Nat}
    {b : BC.Block} {o : Outcome} (h : EvalBlock D Ω n b o) :
    ∀ r Ω' Ω'', o = .state r Ω' → Reorg D Ω' Ω'' →
      EvalBlock D Ω n b (.state r Ω'') := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun Ω n s o _ =>
      ∀ r Ω' Ω'', o = .state r Ω' → r ≠ .unit → Reorg D Ω' Ω'' →
        ∃ Ω₀, Reorg D Ω Ω₀ ∧ EvalStmt D Ω₀ n s (.state r Ω''))
    (motive_2 := fun Ω n b o _ =>
      ∀ r Ω' Ω'', o = .state r Ω' → Reorg D Ω' Ω'' →
        EvalBlock D Ω n b (.state r Ω''))
  case abort =>
    intros
    rename_i hs ho r Ω' Ω'' he hn hr
    subst ho
    cases he
  case nop =>
    intros
    rename_i hs ho r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact (hn rfl).elim
  case «return» =>
    intros
    rename_i hs ho r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact ⟨Ω'', hr, .return hs rfl⟩
  case «break» =>
    intros
    rename_i hs ho r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact ⟨Ω'', hr, .break hs rfl⟩
  case «continue» =>
    intros
    rename_i hs ho r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact ⟨Ω'', hr, .continue hs rfl⟩
  case assign =>
    intros
    rename_i ho r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact (hn rfl).elim
  case assignAbort =>
    intros
    rename_i hs hrv ho r Ω' Ω'' he hn hr
    subst ho
    cases he
  case free =>
    intros
    rename_i ho r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact (hn rfl).elim
  case switchBranch =>
    intros
    rename_i hs hop hb hbody ih r Ω' Ω'' he hn hr
    exact ⟨_, .refl rfl, .switchBranch hs hop hb (ih r Ω' Ω'' he hr)⟩
  case switchFallback =>
    intros
    rename_i hs hop hbranches hbody ih r Ω' Ω'' he hn hr
    exact ⟨_, .refl rfl, .switchFallback hs hop hbranches (ih r Ω' Ω'' he hr)⟩
  case «match» =>
    intros
    rename_i hs hreorg hp hb hbody ih r Ω' Ω'' he hn hr
    exact ⟨_, .refl rfl, .match hs hreorg hp hb (ih r Ω' Ω'' he hr)⟩
  case loopOutOfFuel =>
    intros
    rename_i hs hf ho r Ω' Ω'' he hn hr
    subst ho
    cases he
  case loopContinue =>
    intros
    rename_i hs hf hb ht ihb ihs r Ω' Ω'' he hn hr
    obtain ⟨Ω₀, hpre, ht'⟩ := ihs r Ω' Ω'' he hn hr
    exact ⟨_, .refl rfl, .loopContinue hs hf (ihb (.continue 0) _ Ω₀ rfl hpre) ht'⟩
  case loopExit =>
    intros
    rename_i hs hf hb hlift ih r Ω' Ω'' he hn hr
    rw [he] at hlift
    obtain ⟨r₀, hbody, hlift'⟩ := Outcome.lift_state_transport hlift
    exact ⟨_, .refl rfl, .loopExit hs hf (ih r₀ Ω' Ω'' hbody hr) (hlift' Ω'')⟩
  case callOutOfFuel =>
    intros
    rename_i hs hf ho r Ω' Ω'' he hn hr
    subst ho
    cases he
  case callBodyReturn =>
    intros
    rename_i ho ih r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact (hn rfl).elim
  case callBodyStop =>
    intros
    rename_i hstop ih r Ω' Ω'' he hn hr
    rcases hstop with hstop | hstop
    · rw [he] at hstop
      cases hstop
    · rw [he] at hstop
      cases hstop
  case callPtrOutOfFuel =>
    intros
    rename_i hs hf ho r Ω' Ω'' he hn hr
    subst ho
    cases he
  case callPtrBodyReturn =>
    intros
    rename_i ho ih r Ω' Ω'' he hn hr
    subst ho
    cases he
    exact (hn rfl).elim
  case callPtrBodyStop =>
    intros
    rename_i hstop ih r Ω' Ω'' he hn hr
    rcases hstop with hstop | hstop
    · rw [he] at hstop
      cases hstop
    · rw [he] at hstop
      cases hstop
  case empty =>
    intros
    rename_i hb hpre ho r Ω' Ω'' he hr
    subst ho
    cases he
    exact .empty hb (hpre.trans hr) rfl
  case seqContinue =>
    intros
    rename_i hb hpre hs ht ihs iht r Ω' Ω'' he hr
    exact .seqContinue hb hpre hs (iht r Ω' Ω'' he hr)
  case seqExit =>
    intros
    rename_i hb hpre hs hn ih r Ω' Ω'' he hr
    have hnon : r ≠ .unit := by
      intro hunit
      subst r
      exact hn ⟨Ω', he⟩
    obtain ⟨Ω₀, hpre', hs'⟩ := ih r Ω' Ω'' he hnon hr
    exact .seqExit hb (hpre.trans hpre') hs' (by simp [Outcome.isUnit, hnon])

end BorrowCheck.LLBC

end

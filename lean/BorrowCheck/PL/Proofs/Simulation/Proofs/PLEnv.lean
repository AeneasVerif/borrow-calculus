module

public import BorrowCheck.PL.EvalStatement

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # PL statements keep the environment

PL statements only change the heap; a call allocates a frame and pops it again.
Hence the environment of a state outcome is the initial one. -/

variable {D : BC.DeclCtx}

theorem EvalRv.env_eq {S S' : State} {rv : BC.Rvalue} {v : Value}
    (h : PL.EvalRv D S rv v S') : S'.env = S.env := by
  cases h with
  | operand _ _ hS => rw [hS]
  | mutBorrow _ _ _ _ _ hS => rw [hS]
  | shrBorrow _ _ _ _ _ hS => rw [hS]
  | resBorrow _ _ _ _ _ hS => rw [hS]
  | new _ _ _ _ _ _ hS => rw [hS]
  | boolNot _ _ _ hS => rw [hS]
  | binOpArith _ _ _ _ _ hS => rw [hS]
  | binOpCmp _ _ _ _ hS => rw [hS]
  | binOpBoolCmp _ _ _ _ hS => rw [hS]
  | intNot _ _ _ hS => rw [hS]
  | intNeg _ _ _ _ hS => rw [hS]
  | binOpBit _ _ _ _ hS => rw [hS]
  | binOpBoolBit _ _ _ _ hS => rw [hS]
  | binOpShift _ _ _ _ hS => rw [hS]
  | intCast _ _ _ hS => rw [hS]
  | boolCast _ _ _ hS => rw [hS]
  | fnPtr _ _ _ _ _ hS => rw [hS]

theorem AllocFrame.env {S S' : State} {vars : List (String × Value)}
    (h : PL.AllocFrame S vars S') :
    ∃ bs : Env, (∀ e ∈ bs, e ≠ .frame) ∧ S'.env = bs ++ .frame :: S.env := by
  induction h with
  | empty hS _ hS' =>
      subst hS hS'
      exact ⟨[], (fun _ h => by cases h), rfl⟩
  | cons hS _ _ _ _ hΩ hS'' ih =>
      subst hS hS'' hΩ
      obtain ⟨bs, hbs, he⟩ := ih
      refine ⟨.binding _ _ :: bs, fun e he' => ?_, by rw [List.cons_append, ← he]⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact fun h => by cases h
      · exact hbs e he'

theorem PopFrame.env {S S' : State} (h : PL.PopFrame S S') :
    ∀ (bs E : Env), S.env = bs ++ .frame :: E → (∀ e ∈ bs, e ≠ .frame) → S'.env = E := by
  induction h with
  | frame hS hS' =>
      intro bs E he hbs
      subst hS hS'
      cases bs with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at he
          exact he
      | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd he.1.symm (hbs b (List.mem_cons_self ..))
  | binding hS _ _ hS' ih =>
      intro bs E he hbs
      subst hS hS'
      cases bs with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          cases he.1
      | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact ih bs E he.2 (fun e he' => hbs e (List.mem_cons_of_mem _ he'))

theorem Outcome.lift_state {o : Outcome} {r : BC.Result} {S : State}
    (h : o.lift = some (.state r S)) : ∃ r', o = .state r' S := by
  cases o with
  | abort => cases h
  | outOfFuel => cases h
  | state r' S' =>
      cases r' with
      | unit => cases h
      | «return» =>
          cases h
          exact ⟨_, rfl⟩
      | «break» m =>
          cases m with
          | zero =>
              cases h
              exact ⟨_, rfl⟩
          | succ m =>
              cases h
              exact ⟨_, rfl⟩
      | «continue» m =>
          cases m with
          | zero => cases h
          | succ m =>
              cases h
              exact ⟨_, rfl⟩

theorem EvalStmt.env_eq {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : PL.EvalStmt D S n s o) : ∀ r S', o = .state r S' → S'.env = S.env := by
  induction h using PL.EvalStmt.rec
    (motive_2 := fun S _ _ o _ => ∀ r S', o = .state r S' → S'.env = S.env) with
  | abort _ ho =>
      intro r S' h
      subst ho
      cases h
  | «return» _ ho =>
      intro r S' h
      subst ho
      cases h
      rfl
  | «break» _ ho =>
      intro r S' h
      subst ho
      cases h
      rfl
  | «continue» _ ho =>
      intro r S' h
      subst ho
      cases h
      rfl
  | assign _ hrv _ _ hw ho =>
      intro r S' h
      subst ho
      cases h
      rw [hw.2, EvalRv.env_eq hrv]
  | assignAbort _ _ ho =>
      intro r S' h
      subst ho
      cases h
  | free _ _ _ _ hS' ho =>
      intro r S' h
      subst ho
      cases h
      rw [hS']
  | nop _ ho =>
      intro r S' h
      subst ho
      cases h
      rfl
  | switchBranch _ _ _ _ ih => exact ih
  | switchFallback _ _ _ _ ih => exact ih
  | «match» _ _ _ _ ih => exact ih
  | loopOutOfFuel _ _ ho =>
      intro r S' h
      subst ho
      cases h
  | loopExit _ _ _ hlift ih =>
      intro r S' h
      subst h
      obtain ⟨r', hr'⟩ := Outcome.lift_state hlift
      exact ih r' S' hr'
  | loopContinue _ _ _ _ ih₁ ih₂ =>
      intro r S' h
      rw [ih₂ r S' h, ih₁ _ _ rfl]
  | callOutOfFuel _ _ ho =>
      intro r S' h
      subst ho
      cases h
  | callBodyReturn _ _ hinit _ _ hpop _ _ hw ho ih =>
      intro r S' h
      subst ho
      cases h
      rw [hw.2]
      cases hinit with
      | init _ _ _ _ _ _ _ _ _ _ _ _ halloc _ =>
          obtain ⟨bs, hbs, he⟩ := AllocFrame.env halloc
          exact PopFrame.env hpop bs _ ((ih _ _ rfl).trans he) hbs
  | callBodyStop _ _ _ _ hstop _ =>
      intro r S' h
      subst h
      rcases hstop with h | h
      · cases h
      · cases h
  | callPtrOutOfFuel _ _ ho =>
      intro r S' h
      subst ho
      cases h
  | callPtrBodyReturn _ _ _ _ hinit _ _ hpop _ _ hw ho ih =>
      intro r S' h
      subst ho
      cases h
      rw [hw.2]
      cases hinit with
      | init _ _ _ _ _ _ _ _ _ _ _ _ halloc _ =>
          obtain ⟨bs, hbs, he⟩ := AllocFrame.env halloc
          exact PopFrame.env hpop bs _ ((ih _ _ rfl).trans he) hbs
  | callPtrBodyStop _ _ _ _ _ _ hstop _ =>
      intro r S' h
      subst h
      rcases hstop with h | h
      · cases h
      · cases h
  | empty _ ho =>
      rename_i r S' h
      subst ho
      cases h
      rfl
  | seqContinue _ _ _ ih₁ ih₂ =>
      rename_i r S' h
      rw [ih₂ r S' h, ih₁ _ _ rfl]
  | seqExit _ _ _ ih =>
      rename_i r S' h
      exact ih r S' h

theorem EvalBlock.env_eq {S : State} {n : Nat} {b : BC.Block} {o : Outcome}
    (h : PL.EvalBlock D S n b o) : ∀ r S', o = .state r S' → S'.env = S.env := by
  induction b generalizing S o with
  | nil =>
      cases h with
      | empty _ ho =>
          intro r S' h
          subst ho
          cases h
          rfl
      | seqContinue hb => cases hb
      | seqExit hb => cases hb
  | cons s b' ih =>
      cases h with
      | empty hb => cases hb
      | seqContinue hb hs hrest =>
          injection hb with hs' hb'
          subst hs' hb'
          intro r S' h
          rw [ih hrest r S' h, EvalStmt.env_eq hs _ _ rfl]
      | seqExit hb hs _ =>
          injection hb with hs' hb'
          subst hs' hb'
          exact EvalStmt.env_eq hs

end BorrowCheck.PL.Sim

end

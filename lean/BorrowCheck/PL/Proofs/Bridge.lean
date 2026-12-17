module

public import BorrowCheck.PL.Step
public import BorrowCheck.PL.EvalProgram

@[expose] public section

/-! From the small-step semantics to the big-step one: a block whose small-step runs are
    never stuck has a big-step outcome at every fuel. A run that diverges is out of fuel at
    every fuel. -/

namespace BorrowCheck.PL

variable {D : BC.DeclCtx}

/-- At fuel `n`, a statement that is safe under a stack has an outcome; a `state` outcome is
    reached by steps under that stack. -/
def StmtRuns (D : BC.DeclCtx) (n : Nat) (s : BC.Statement) : Prop :=
  ∀ K S, Safe D (⟨.stmt s, K⟩, S) → ∃ o, EvalStmt D S n s o ∧
    ∀ res S', o = .state res S' → Steps D (⟨.stmt s, K⟩, S) (⟨.fin (.res res), K⟩, S')

/-- `StmtRuns` for a block. -/
def BlockRuns (D : BC.DeclCtx) (n : Nat) (b : BC.Block) : Prop :=
  ∀ K S, Safe D (⟨.block b, K⟩, S) → ∃ o, EvalBlock D S n b o ∧
    ∀ res S', o = .state res S' → Steps D (⟨.block b, K⟩, S) (⟨.fin (.res res), K⟩, S')

mutual

theorem stmtRuns (n : Nat)
    (ih : ∀ m, m < n → (∀ s, StmtRuns D m s) ∧ (∀ b, BlockRuns D m b)) :
    (s : BC.Statement) → StmtRuns D n s
  | .abort => fun K S _ => ⟨.abort, .abort rfl rfl, by intro _ _ h; cases h⟩
  | .«return» => fun K S _ => ⟨.state .«return» S, .«return» rfl rfl,
      fun _ _ h => by cases h; exact .single .«return»⟩
  | .break m => fun K S _ => ⟨.state (.break m) S, .«break» rfl rfl,
      fun _ _ h => by cases h; exact .single .«break»⟩
  | .continue m => fun K S _ => ⟨.state (.continue m) S, .«continue» rfl rfl,
      fun _ _ h => by cases h; exact .single .«continue»⟩
  | .nop => fun K S _ => ⟨.state .unit S, .nop rfl rfl,
      fun _ _ h => by cases h; exact .single .nop⟩
  | .assign p rv => fun K S hsafe => by
    obtain ⟨y, hstep⟩ := hsafe.progress rfl
    cases hstep with
    | assign h₁ h₂ h₃ h₄ =>
      exact ⟨_, .assign rfl h₁ h₂ h₃ h₄ rfl,
        fun _ _ h => by cases h; exact .single (.assign h₁ h₂ h₃ h₄)⟩
    | assignAbort h₁ => exact ⟨.abort, .assignAbort rfl h₁ rfl, by intro _ _ h; cases h⟩
  | .free p => fun K S hsafe => by
    obtain ⟨y, hstep⟩ := hsafe.progress rfl
    cases hstep with
    | free h₁ h₂ h₃ =>
      exact ⟨_, .free rfl h₁ h₂ h₃ rfl rfl,
        fun _ _ h => by cases h; exact .single (.free h₁ h₂ h₃)⟩
  | .switch p branches fallback => fun K S hsafe => by
    have hfb := fallbackRuns n ih fallback
    obtain ⟨y, hstep⟩ := hsafe.progress rfl
    cases hstep with
    | switchBranch h₁ h₂ =>
      obtain ⟨o, he, hr⟩ := litRuns n ih branches _ _ h₂ K S (hsafe.step (.switchBranch h₁ h₂))
      exact ⟨o, .switchBranch rfl h₁ h₂ he,
        fun res S' h => .head (.switchBranch h₁ h₂) (hr res S' h)⟩
    | switchFallback h₁ h₂ =>
      obtain ⟨o, he, hr⟩ := hfb _ rfl K S (hsafe.step (.switchFallback h₁ h₂))
      exact ⟨o, .switchFallback rfl h₁ h₂ he,
        fun res S' h => .head (.switchFallback h₁ h₂) (hr res S' h)⟩
  | .match p branches => fun K S hsafe => by
    obtain ⟨y, hstep⟩ := hsafe.progress rfl
    cases hstep with
    | «match» h₁ h₂ =>
      obtain ⟨o, he, hr⟩ := ctorRuns n ih branches _ _ h₂ K S (hsafe.step (.match h₁ h₂))
      exact ⟨o, .match rfl h₁ h₂ he, fun res S' h => .head (.match h₁ h₂) (hr res S' h)⟩
  | .loop b => fun K S hsafe => by
    cases n with
    | zero => exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, by intro _ _ h; cases h⟩
    | succ n' =>
      have hs := hsafe.step (.loop (b := b))
      obtain ⟨o, he, hr⟩ := (ih n' (Nat.lt_succ_self _)).2 b (.loop b :: K) S hs
      cases o with
      | outOfFuel => exact ⟨.outOfFuel, .loopExit rfl rfl he rfl, by intro _ _ h; cases h⟩
      | abort => exact ⟨.abort, .loopExit rfl rfl he rfl, by intro _ _ h; cases h⟩
      | state res S₁ =>
        have hreach := hr res S₁ rfl
        have hs₁ := hs.steps hreach
        obtain ⟨y, hstep⟩ := hs₁.progress rfl
        cases hstep with
        | loopContinue =>
          obtain ⟨o', he', hr'⟩ := (ih n' (Nat.lt_succ_self _)).1 (.loop b) K S₁
            (hs₁.step .loopContinue)
          exact ⟨o', .loopContinue rfl rfl he he', fun res' S' h =>
            (Relation.ReflTransGen.head .loop hreach).trans
              (.head .loopContinue (hr' res' S' h))⟩
        | loopExit hl =>
          exact ⟨_, .loopExit rfl rfl he (by rw [lift_state, hl]; rfl), fun _ _ h => by
            cases h
            exact (Relation.ReflTransGen.head .loop hreach).tail (.loopExit hl)⟩
  | .call p f αs τs ops => fun K S hsafe => by
    cases n with
    | zero => exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, by intro _ _ h; cases h⟩
    | succ n' =>
      obtain ⟨y, hstep⟩ := hsafe.progress rfl
      cases hstep with
      | call hi =>
        have hs := hsafe.step (.call (p := p) (K := K) hi)
        obtain ⟨o, he, hr⟩ := (ih n' (Nat.lt_succ_self _)).2 _ (.call p :: K) _ hs
        cases o with
        | outOfFuel =>
          exact ⟨.outOfFuel, .callBodyStop rfl rfl hi he (by simp), by intro _ _ h; cases h⟩
        | abort =>
          exact ⟨.abort, .callBodyStop rfl rfl hi he (by simp), by intro _ _ h; cases h⟩
        | state res S₁ =>
          have hreach := hr res S₁ rfl
          obtain ⟨y, hstep⟩ := (hs.steps hreach).progress rfl
          cases hstep with
          | callReturn h₁ h₂ h₃ h₄ h₅ =>
            exact ⟨_, .callBodyReturn rfl rfl hi he h₁ h₂ h₃ h₄ h₅ rfl, fun _ _ h => by
              cases h
              exact (Relation.ReflTransGen.head (.call hi) hreach).tail
                (.callReturn h₁ h₂ h₃ h₄ h₅)⟩
  | .callPtr p op αs ops => fun K S hsafe => by
    cases n with
    | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, by intro _ _ h; cases h⟩
    | succ n' =>
      obtain ⟨y, hstep⟩ := hsafe.progress rfl
      cases hstep with
      | callPtr ho hf hi =>
        have hs := hsafe.step (.callPtr (p := p) (αs := αs) (K := K) ho hf hi)
        obtain ⟨o, he, hr⟩ := (ih n' (Nat.lt_succ_self _)).2 _ (.call p :: K) _ hs
        cases o with
        | outOfFuel =>
          exact ⟨.outOfFuel, .callPtrBodyStop rfl rfl ho hf hi he (by simp),
            by intro _ _ h; cases h⟩
        | abort =>
          exact ⟨.abort, .callPtrBodyStop rfl rfl ho hf hi he (by simp),
            by intro _ _ h; cases h⟩
        | state res S₁ =>
          have hreach := hr res S₁ rfl
          obtain ⟨y, hstep⟩ := (hs.steps hreach).progress rfl
          cases hstep with
          | callReturn h₁ h₂ h₃ h₄ h₅ =>
            exact ⟨_, .callPtrBodyReturn rfl rfl ho hf hi he h₁ h₂ h₃ h₄ h₅ rfl, fun _ _ h => by
              cases h
              exact (Relation.ReflTransGen.head (.callPtr ho hf hi) hreach).tail
                (.callReturn h₁ h₂ h₃ h₄ h₅)⟩

theorem litRuns (n : Nat)
    (ih : ∀ m, m < n → (∀ s, StmtRuns D m s) ∧ (∀ b, BlockRuns D m b)) :
    (m : BC.PartialMap BC.Literal.Val (List BC.Statement)) →
      ∀ (lv : BC.Literal.Val) (b : BC.Block), m[lv]? = some b → BlockRuns D n b
  | ⟨dom, get⟩ => fun lv b h => by
    by_cases hm : lv ∈ dom
    · have hb : get lv hm = b := by
        simpa [getElem?, BC.PartialMap.lookup, hm] using h
      exact hb ▸ blockRuns n ih (get lv hm)
    · simp [getElem?, BC.PartialMap.lookup, hm] at h

theorem ctorRuns (n : Nat)
    (ih : ∀ m, m < n → (∀ s, StmtRuns D m s) ∧ (∀ b, BlockRuns D m b)) :
    (m : BC.PartialMap Nat (List BC.Statement)) →
      ∀ (c : Nat) (b : BC.Block), m[c]? = some b → BlockRuns D n b
  | ⟨dom, get⟩ => fun c b h => by
    by_cases hm : c ∈ dom
    · have hb : get c hm = b := by
        simpa [getElem?, BC.PartialMap.lookup, hm] using h
      exact hb ▸ blockRuns n ih (get c hm)
    · simp [getElem?, BC.PartialMap.lookup, hm] at h

theorem fallbackRuns (n : Nat)
    (ih : ∀ m, m < n → (∀ s, StmtRuns D m s) ∧ (∀ b, BlockRuns D m b)) :
    (o : Option (List BC.Statement)) → ∀ b, o = some b → BlockRuns D n b
  | none => fun _ h => by cases h
  | some b' => fun b h => by
    cases h
    exact blockRuns n ih b'

theorem blockRuns (n : Nat)
    (ih : ∀ m, m < n → (∀ s, StmtRuns D m s) ∧ (∀ b, BlockRuns D m b)) :
    (b : List BC.Statement) → BlockRuns D n b
  | [] => fun K S _ => ⟨.state .unit S, .empty rfl rfl,
      fun _ _ h => by cases h; exact .single .blockEmpty⟩
  | s :: b => fun K S hsafe => by
    have hs := hsafe.step (.blockSeq (s := s) (b := b))
    obtain ⟨o, he, hr⟩ := stmtRuns n ih s (.seq b :: K) S hs
    cases o with
    | outOfFuel =>
      exact ⟨.outOfFuel, .seqExit rfl he (by rintro ⟨S₀, h⟩; cases h), by intro _ _ h; cases h⟩
    | abort =>
      exact ⟨.abort, .seqExit rfl he (by rintro ⟨S₀, h⟩; cases h), by intro _ _ h; cases h⟩
    | state res S₁ =>
      have hreach := hr res S₁ rfl
      by_cases hres : res = .unit
      · subst hres
        obtain ⟨o', he', hr'⟩ := blockRuns n ih b K S₁ ((hs.steps hreach).step .seqUnit)
        exact ⟨o', .seqContinue rfl he he', fun res' S' h =>
          (Relation.ReflTransGen.head .blockSeq hreach).trans
            (.head .seqUnit (hr' res' S' h))⟩
      · exact ⟨_, .seqExit rfl he (by rintro ⟨S₀, h⟩; cases h; exact hres rfl), fun _ _ h => by
          cases h
          exact (Relation.ReflTransGen.head .blockSeq hreach).tail (.seqExit hres)⟩

end

theorem runs (D : BC.DeclCtx) (n : Nat) : (∀ s, StmtRuns D n s) ∧ (∀ b, BlockRuns D n b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact ⟨stmtRuns n ih, blockRuns n ih⟩

/-- The bridge: a block that is safe has an outcome at every fuel, and a `state` outcome is
    a terminal configuration that its steps reach. -/
theorem evalBlock_of_safe {b : BC.Block} {S : State} (h : Safe D (Cfg.init b, S)) (n : Nat) :
    ∃ o, EvalBlock D S n b o ∧
      ∀ res S', o = .state res S' → Steps D (Cfg.init b, S) (⟨.fin (.res res), []⟩, S') :=
  (runs D n).2 b [] S h

/-- The bridge, as a statement on the reachable configurations. -/
theorem evalBlock_of_not_stuck {b : BC.Block} {S : State}
    (h : ∀ c S', Steps D (Cfg.init b, S) (c, S') → ¬ Stuck D (c, S')) (n : Nat) :
    ∃ o, EvalBlock D S n b o :=
  let ⟨o, he, _⟩ := evalBlock_of_safe (fun y hy => h y.1 y.2 hy) n
  ⟨o, he⟩

/-- The bridge for a program: its body is safe, and where it ends it has returned with a
    `u32` in the output variable. -/
theorem evalProgram_of_safe {f : String} {v : UInt32} {S_e : State} {b : BC.Block}
    (hinit : ProgramInit D f v S_e b) (hsafe : Safe D (Cfg.init b, S_e))
    (hret : ∀ res S', Steps D (Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
      res = .«return» ∧ ∃ v' : UInt32,
        EvalOp D S' (.move BC.outPlace) (.lit (.int .u32 v'.toBitVec)))
    (n : Nat) : ∃ o_p, EvalProgram D n f v o_p := by
  obtain ⟨o, he, hr⟩ := evalBlock_of_safe hsafe n
  cases o with
  | outOfFuel => exact ⟨_, .stop hinit he (by simp) rfl⟩
  | abort => exact ⟨_, .stop hinit he (by simp) rfl⟩
  | state res S₁ =>
    obtain ⟨hres, v', hop⟩ := hret res S₁ (hr res S₁ rfl)
    subst hres
    exact ⟨.value v', .«return» hinit he hop rfl⟩

end BorrowCheck.PL

end

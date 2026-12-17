module

public import BorrowCheck.PL.EvalStatement
public import Mathlib.Logic.Relation

@[expose] public section

/-! A small-step semantics of PL: one step per atomic statement, under a control stack.
    The big-step semantics (`EvalStmt`, `EvalBlock`) stays the specification. -/

namespace BorrowCheck.PL

/-- A result seen from one loop level further out (`Outcome.lift` on results): `none` for
    the two results that do not leave the loop, the end of its body and `continue 0`. -/
def liftResult : BC.Result → Option BC.Result
  | .unit => none
  | .«return» => some .«return»
  | .break 0 => some .unit
  | .break (m + 1) => some (.break m)
  | .continue 0 => none
  | .continue (m + 1) => some (.continue m)

theorem lift_state (res : BC.Result) (S : State) :
    (Outcome.state res S).lift = (liftResult res).map (Outcome.state · S) := by
  cases res with
  | unit => rfl
  | «return» => rfl
  | «break» m => cases m <;> rfl
  | «continue» m => cases m <;> rfl

/-- How a statement or a block ends: an abort, or a result to propagate. -/
inductive Final where
  | abort : Final
  | res : BC.Result → Final

/-- What a configuration runs: a statement, a block, or an end to propagate. -/
inductive Code where
  | stmt : BC.Statement → Code
  | block : BC.Block → Code
  | fin : Final → Code

/-- A frame of the control stack: the rest of a block, an enclosing loop, or a pending call
    with its destination. -/
inductive Kont where
  | seq : BC.Block → Kont
  | loop : BC.Block → Kont
  | call : BC.Place → Kont

/-- A configuration of a program with declarations `D`: what runs, under a control stack. -/
structure Cfg (D : BC.DeclCtx) where
  code : Code
  stack : List Kont

variable {D : BC.DeclCtx}

/-- The configuration that runs a block. -/
def Cfg.init (b : BC.Block) : Cfg D := ⟨.block b, []⟩

/-- The end of a terminal configuration: an end under the empty stack. -/
def Cfg.final? : Cfg D → Option Final
  | ⟨.fin o, []⟩ => some o
  | _ => none

/-- A configuration under a deeper stack. -/
def Cfg.under (K₀ : List Kont) (c : Cfg D) : Cfg D := ⟨c.code, c.stack ++ K₀⟩

/-- One step. A statement steps to its end, or to a block under a new frame; an end pops
    one frame. -/
inductive Step (D : BC.DeclCtx) : Cfg D × State → Cfg D × State → Prop where
  | blockEmpty {K : List Kont} {S : State} :
      Step D (⟨.block [], K⟩, S) (⟨.fin (.res .unit), K⟩, S)
  | blockSeq {s : BC.Statement} {b : BC.Block} {K : List Kont} {S : State} :
      Step D (⟨.block (s :: b), K⟩, S) (⟨.stmt s, .seq b :: K⟩, S)
  | abort {K : List Kont} {S : State} :
      Step D (⟨.stmt .abort, K⟩, S) (⟨.fin .abort, K⟩, S)
  | «return» {K : List Kont} {S : State} :
      Step D (⟨.stmt .«return», K⟩, S) (⟨.fin (.res .«return»), K⟩, S)
  | «break» {m : Nat} {K : List Kont} {S : State} :
      Step D (⟨.stmt (.break m), K⟩, S) (⟨.fin (.res (.break m)), K⟩, S)
  | «continue» {m : Nat} {K : List Kont} {S : State} :
      Step D (⟨.stmt (.continue m), K⟩, S) (⟨.fin (.res (.continue m)), K⟩, S)
  | nop {K : List Kont} {S : State} :
      Step D (⟨.stmt .nop, K⟩, S) (⟨.fin (.res .unit), K⟩, S)
  | assign {p : BC.Place} {rv : BC.Rvalue} {K : List Kont} {S S₁ S₂ : State}
      {v_rv v_dest : Value} {π : Path} :
      EvalRv D S rv v_rv S₁ → Place D S₁ p v_dest π → ValuesCompatible D v_rv v_dest →
      StateWrite D S₁ π v_rv S₂ →
      Step D (⟨.stmt (.assign p rv), K⟩, S) (⟨.fin (.res .unit), K⟩, S₂)
  | assignAbort {p : BC.Place} {rv : BC.Rvalue} {K : List Kont} {S : State} :
      EvalRvAbort D S rv →
      Step D (⟨.stmt (.assign p rv), K⟩, S) (⟨.fin .abort, K⟩, S)
  | free {p : BC.Place} {K : List Kont} {S : State} {id_block : BlockId} {τ : BC.Ty}
      {π : Path} {v : Value} :
      Place D S p (.ptr ⟨id_block, []⟩ τ) π → S.heap.lookup id_block = some (.value v) →
      (∀ x, EnvElem.binding x id_block ∉ S.env) →
      Step D (⟨.stmt (.free p), K⟩, S)
        (⟨.fin (.res .unit), K⟩, ⟨S.heap.update id_block .freed, S.env⟩)
  | switchBranch {p : BC.Place} {branches : BC.PartialMap Literal BC.Block}
      {fallback : Option BC.Block} {K : List Kont} {S : State} {π : Path} {lv : Literal}
      {b : BC.Block} :
      Place D S p (.lit lv) π → branches[lv]? = some b →
      Step D (⟨.stmt (.switch p branches fallback), K⟩, S) (⟨.block b, K⟩, S)
  | switchFallback {p : BC.Place} {branches : BC.PartialMap Literal BC.Block}
      {K : List Kont} {S : State} {π : Path} {lv : Literal} {b : BC.Block} :
      Place D S p (.lit lv) π → lv ∉ branches →
      Step D (⟨.stmt (.switch p branches (some b)), K⟩, S) (⟨.block b, K⟩, S)
  | «match» {p : BC.Place} {branches : BC.PartialMap Nat BC.Block} {K : List Kont}
      {S : State} {T : String} {c : Nat} {τs : List BC.Ty} {vs : List Value} {π : Path}
      {b : BC.Block} :
      Place D S p (.adt T c τs vs) π → branches[c]? = some b →
      Step D (⟨.stmt (.match p branches), K⟩, S) (⟨.block b, K⟩, S)
  | loop {b : BC.Block} {K : List Kont} {S : State} :
      Step D (⟨.stmt (.loop b), K⟩, S) (⟨.block b, .loop b :: K⟩, S)
  | call {p : BC.Place} {f : String} {αs : List BC.Lifetime} {τs : List BC.Ty}
      {ops : List BC.Operand} {K : List Kont} {S S_e : State} {b : BC.Block} :
      CallInit D S f αs τs ops S_e b →
      Step D (⟨.stmt (.call p f αs τs ops), K⟩, S) (⟨.block b, .call p :: K⟩, S_e)
  | callPtr {p : BC.Place} {op : BC.Operand} {αs : List BC.Lifetime} {ops : List BC.Operand}
      {K : List Kont} {S S_e : State} {f : String} {f_d : BC.FunDecl} {τs : List BC.Ty}
      {b : BC.Block} :
      EvalOp D S op (.fnPtr f τs) → D.HasFunDecl f f_d →
      CallInit D S f (FunDecl.erasedArgs f_d) τs ops S_e b →
      Step D (⟨.stmt (.callPtr p op αs ops), K⟩, S) (⟨.block b, .call p :: K⟩, S_e)
  | seqUnit {b : BC.Block} {K : List Kont} {S : State} :
      Step D (⟨.fin (.res .unit), .seq b :: K⟩, S) (⟨.block b, K⟩, S)
  | seqExit {r : BC.Result} {b : BC.Block} {K : List Kont} {S : State} :
      r ≠ .unit →
      Step D (⟨.fin (.res r), .seq b :: K⟩, S) (⟨.fin (.res r), K⟩, S)
  | loopContinue {b : BC.Block} {K : List Kont} {S : State} :
      Step D (⟨.fin (.res (.continue 0)), .loop b :: K⟩, S) (⟨.stmt (.loop b), K⟩, S)
  | loopExit {r r' : BC.Result} {b : BC.Block} {K : List Kont} {S : State} :
      liftResult r = some r' →
      Step D (⟨.fin (.res r), .loop b :: K⟩, S) (⟨.fin (.res r'), K⟩, S)
  | callReturn {p : BC.Place} {K : List Kont} {S₁ S₂ S₃ : State} {v_out v_dest : Value}
      {π : Path} :
      EvalOp D S₁ (.move BC.outPlace) v_out → PopFrame S₁ S₂ → Place D S₂ p v_dest π →
      ValuesCompatible D v_out v_dest → StateWrite D S₂ π v_out S₃ →
      Step D (⟨.fin (.res .«return»), .call p :: K⟩, S₁) (⟨.fin (.res .unit), K⟩, S₃)
  | unwind {k : Kont} {K : List Kont} {S : State} :
      Step D (⟨.fin .abort, k :: K⟩, S) (⟨.fin .abort, K⟩, S)

/-- Zero or more steps. -/
abbrev Steps (D : BC.DeclCtx) : Cfg D × State → Cfg D × State → Prop :=
  Relation.ReflTransGen (Step D)

/-- Terminal: an end under the empty stack, an abort included. -/
def Terminal (c : Cfg D) : Prop := c.final?.isSome

/-- Stuck: neither terminal nor able to step. -/
def Stuck (D : BC.DeclCtx) (x : Cfg D × State) : Prop :=
  x.1.final? = none ∧ ∀ y, ¬ Step D x y

/-- Safe: no reachable configuration is stuck. -/
def Safe (D : BC.DeclCtx) (x : Cfg D × State) : Prop :=
  ∀ y, Steps D x y → ¬ Stuck D y

theorem Cfg.final?_eq_some {c : Cfg D} {o : Final} : c.final? = some o ↔ c = ⟨.fin o, []⟩ := by
  obtain ⟨code, K⟩ := c
  cases code with
  | stmt s => simp [Cfg.final?]
  | block b => simp [Cfg.final?]
  | fin o' => cases K <;> simp [Cfg.final?]

/-- A terminal configuration does not step. -/
theorem Step.not_final {x y : Cfg D × State} (h : Step D x y) : x.1.final? = none := by
  cases h <;> rfl

/-- A configuration is terminal, or steps, or is stuck. -/
theorem terminal_or_step_or_stuck (x : Cfg D × State) :
    Terminal x.1 ∨ (∃ y, Step D x y) ∨ Stuck D x := by
  by_cases ht : x.1.final? = none
  · by_cases hs : ∃ y, Step D x y
    · exact .inr (.inl hs)
    · exact .inr (.inr ⟨ht, fun y hy => hs ⟨y, hy⟩⟩)
  · exact .inl (Option.isSome_iff_ne_none.mpr ht)

theorem Safe.step {x y : Cfg D × State} (h : Safe D x) (hs : Step D x y) : Safe D y :=
  fun z hz => h z (Relation.ReflTransGen.head hs hz)

theorem Safe.steps {x y : Cfg D × State} (h : Safe D x) (hs : Steps D x y) : Safe D y :=
  fun z hz => h z (hs.trans hz)

/-- A safe configuration that is not terminal steps. -/
theorem Safe.progress {x : Cfg D × State} (h : Safe D x) (hf : x.1.final? = none) :
    ∃ y, Step D x y :=
  Classical.byContradiction fun hn =>
    h x .refl ⟨hf, fun y hy => hn ⟨y, hy⟩⟩

/-- A step looks at the top of the stack only. -/
theorem Step.under (K₀ : List Kont) {c c' : Cfg D} {S S' : State}
    (h : Step D (c, S) (c', S')) : Step D (c.under K₀, S) (c'.under K₀, S') := by
  cases h <;> first
    | exact .blockEmpty | exact .blockSeq | exact .abort | exact .return | exact .break
    | exact .continue | exact .nop | exact .assign ‹_› ‹_› ‹_› ‹_› | exact .assignAbort ‹_›
    | exact .free ‹_› ‹_› ‹_› | exact .switchBranch ‹_› ‹_› | exact .switchFallback ‹_› ‹_›
    | exact .match ‹_› ‹_› | exact .loop | exact .call ‹_› | exact .callPtr ‹_› ‹_› ‹_›
    | exact .seqUnit | exact .seqExit ‹_› | exact .loopContinue | exact .loopExit ‹_›
    | exact .callReturn ‹_› ‹_› ‹_› ‹_› ‹_› | exact .unwind

theorem Steps.under (K₀ : List Kont) {c c' : Cfg D} {S S' : State}
    (h : Steps D (c, S) (c', S')) : Steps D (c.under K₀, S) (c'.under K₀, S') := by
  generalize hx : (c, S) = x at h
  generalize hy : (c', S') = y at h
  induction h generalizing c' S' with
  | refl => cases hx; cases hy; exact .refl
  | @tail z y _ hzy ih =>
    cases hx; cases hy
    obtain ⟨c₁, S₁⟩ := z
    exact (ih rfl).tail (hzy.under K₀)

/-- A step of a configuration that is not terminal, under a deeper stack, is a step of it. -/
theorem Step.under_inv {K₀ : List Kont} {c : Cfg D} {S S' : State} {c'' : Cfg D}
    (hf : c.final? = none) (h : Step D (c.under K₀, S) (c'', S')) :
    ∃ c', c'' = c'.under K₀ ∧ Step D (c, S) (c', S') := by
  obtain ⟨code, K⟩ := c
  cases code with
  | stmt s =>
    simp only [Cfg.under] at h
    cases h with
    | abort => exact ⟨⟨_, K⟩, rfl, .abort⟩
    | «return» => exact ⟨⟨_, K⟩, rfl, .return⟩
    | «break» => exact ⟨⟨_, K⟩, rfl, .break⟩
    | «continue» => exact ⟨⟨_, K⟩, rfl, .continue⟩
    | nop => exact ⟨⟨_, K⟩, rfl, .nop⟩
    | assign h₁ h₂ h₃ h₄ => exact ⟨⟨_, K⟩, rfl, .assign h₁ h₂ h₃ h₄⟩
    | assignAbort h₁ => exact ⟨⟨_, K⟩, rfl, .assignAbort h₁⟩
    | free h₁ h₂ h₃ => exact ⟨⟨_, K⟩, rfl, .free h₁ h₂ h₃⟩
    | switchBranch h₁ h₂ => exact ⟨⟨_, K⟩, rfl, .switchBranch h₁ h₂⟩
    | switchFallback h₁ h₂ => exact ⟨⟨_, K⟩, rfl, .switchFallback h₁ h₂⟩
    | «match» h₁ h₂ => exact ⟨⟨_, K⟩, rfl, .match h₁ h₂⟩
    | loop => exact ⟨⟨_, _ :: K⟩, rfl, .loop⟩
    | call h₁ => exact ⟨⟨_, _ :: K⟩, rfl, .call h₁⟩
    | callPtr h₁ h₂ h₃ => exact ⟨⟨_, _ :: K⟩, rfl, .callPtr h₁ h₂ h₃⟩
  | block b =>
    simp only [Cfg.under] at h
    cases h with
    | blockEmpty => exact ⟨⟨_, K⟩, rfl, .blockEmpty⟩
    | blockSeq => exact ⟨⟨_, _ :: K⟩, rfl, .blockSeq⟩
  | fin o =>
    cases K with
    | nil => simp [Cfg.final?] at hf
    | cons k K =>
      simp only [Cfg.under, List.cons_append] at h
      cases h with
      | seqUnit => exact ⟨⟨_, K⟩, rfl, .seqUnit⟩
      | seqExit h₁ => exact ⟨⟨_, K⟩, rfl, .seqExit h₁⟩
      | loopContinue => exact ⟨⟨_, K⟩, rfl, .loopContinue⟩
      | loopExit h₁ => exact ⟨⟨_, K⟩, rfl, .loopExit h₁⟩
      | callReturn h₁ h₂ h₃ h₄ h₅ => exact ⟨⟨_, K⟩, rfl, .callReturn h₁ h₂ h₃ h₄ h₅⟩
      | unwind => exact ⟨⟨_, K⟩, rfl, .unwind⟩

end BorrowCheck.PL

end

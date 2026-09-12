module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.EndableInstantiation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.DeclaredEntry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FrameNormalize

@[expose] public section

/-! A checked polymorphic body exercising lifetime ending while retaining `T`.
    Its non-endable actual argument is rejected by BC Eval-Call. The independent
    body/prefix witnesses describe conditional transport, not a valid-call failure. -/

namespace BorrowCheck.LLBCA.Call.BorrowingBody

def β : Lifetime := ⟨"local"⟩

def callee : BC.FunDecl :=
  ⟨[], ["T"], [("arg", .var "T"), ("x", .lit .bool)], .lit .bool,
    [("b", .mutBorrow (some β) (.lit .bool) (.lit .bool)), ("y", .lit .bool)],
    [.assign ⟨"b", []⟩ (.mutBorrow ⟨"x", []⟩),
      .assign ⟨"y", []⟩ (.op (.copy ⟨"x", []⟩)), .abort],
    [true], [none], ∅⟩

def declarations : BC.DeclCtx := ⟨fun _ => none, fun _ => some callee⟩

def context : BC.LftCtx := BC.LftCtx.empty.addLive β

noncomputable def finishedContext : BC.LftCtx := context.killSet {β}

def borrowed : BC.Env :=
  ⟨[("y", .bot (.lit .bool)),
    ("b", .mutBorrow (some β) (.lit .bool) (.lit .bool)),
    ("x", .mutLoan (some β) (.lit .bool)), ("arg", .var "T"),
    (BC.outVar, .bot (.lit .bool))]⟩

def ended : BC.Env :=
  ⟨[("y", .bot (.lit .bool)),
    ("b", .mutBorrow none (.lit .bool) (.lit .bool)),
    ("x", .mutLoan none (.lit .bool)), ("arg", .var "T"),
    (BC.outVar, .bot (.lit .bool))]⟩

def copied : BC.Env :=
  ⟨[("y", .lit .bool),
    ("b", .mutBorrow none (.lit .bool) (.lit .bool)),
    ("x", .mutLoan none (.lit .bool)), ("arg", .var "T"),
    (BC.outVar, .bot (.lit .bool))]⟩

theorem callee_wf (D : BC.DeclCtx) : callee.WellFormed D := by
  simp [BC.FunDecl.WellFormed, callee, BC.FunDecl.tyVarCtx,
    BC.Value.allLifetimes, BC.Value.typeVars, BC.Value.noEmptyLifetime,
    BC.Value.isMoveable, BC.outVar]
  exact .refl rfl

theorem declarations_wf : declarations.WellFormed := by
  constructor
  · intro T T_d h
    cases h
  · intro f f_d h
    have heq : callee = f_d := Option.some.inj h
    subst f_d
    exact callee_wf declarations

private theorem callee_context {D : BC.DeclCtx} (hwf : callee.WellFormed D) :
    callee.lftCtx hwf.validLftCtx = BC.LftCtx.empty := by
  apply BC.LftCtx.ext
  · rfl
  · rfl
  · ext c
    simp [BC.FunDecl.lftCtx, callee, BC.LftCtx.empty, BC.LftConstraint.mem_toFinset]

private theorem borrow_at_type (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (τ : BC.Value) :
    BC.EvalStmt D Δ context
      ⟨[("y", .bot (.lit .bool)),
        ("b", .bot (.mutBorrow (some β) (.lit .bool) (.lit .bool))),
        ("x", .lit .bool), ("arg", τ), (BC.outVar, .bot (.lit .bool))]⟩
      (.assign ⟨"b", []⟩ (.mutBorrow ⟨"x", []⟩))
      {.state .unit context
        ⟨[("y", .bot (.lit .bool)),
          ("b", .mutBorrow (some β) (.lit .bool) (.lit .bool)),
          ("x", .mutLoan (some β) (.lit .bool)), ("arg", τ),
          (BC.outVar, .bot (.lit .bool))]⟩} := by
  let Ω₁ : BC.Env :=
    ⟨[("y", .bot (.lit .bool)),
      ("b", .bot (.mutBorrow (some β) (.lit .bool) (.lit .bool))),
      ("x", .mutLoan (some β) (.lit .bool)), ("arg", τ),
      (BC.outVar, .bot (.lit .bool))]⟩
  refine .assign (Ω₁ := Ω₁) (π_dest := ⟨1, []⟩)
    (τ_dest := .bot (.mutBorrow (some β) (.lit .bool) (.lit .bool))) rfl ?_
    (.base rfl rfl (.base rfl rfl rfl) rfl) (.bot rfl)
    (.symm (.bot rfl (.refl rfl))) (.base rfl (.base rfl rfl) rfl) rfl
  refine .mutBorrow (α := β) (β := β) (π := ⟨2, []⟩)
    rfl (.base rfl rfl (.base rfl rfl rfl) rfl) (.refl rfl) ?_ ?_
    (.refl rfl) (.base rfl (.base rfl rfl) rfl) rfl
  · trivial
  · simp [BC.LftLive, context, BC.LftCtx.addLive]

theorem borrow_step (D : BC.DeclCtx) :
    BC.EvalStmt D callee.tyVarCtx context callee.env
      (.assign ⟨"b", []⟩ (.mutBorrow ⟨"x", []⟩))
      {.state .unit context borrowed} :=
  borrow_at_type D callee.tyVarCtx (.var "T")

theorem borrowed_endable (D : BC.DeclCtx) :
    BC.Endable D callee.tyVarCtx context {β} borrowed := by
  intro p hp
  simp only [borrowed, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp only [BC.Value.Endable]
  · exact ⟨fun _ => .refl rfl, trivial⟩
  · trivial
  · trivial
  · trivial

theorem end_step (D : BC.DeclCtx) :
    BC.DirectReorg D callee.tyVarCtx context borrowed finishedContext ended := by
  have hd : BC.LftDead finishedContext (some β) := BC.LftDead.killed context (some β)
  refine .endLifetimes ?_ (borrowed_endable D) ?_ rfl
  · simp [BC.EndableLifetimeCtx, context, BC.LftCtx.addLive, BC.LftCtx.empty]
  · exact .cons ⟨rfl, .bot rfl rfl (.refl rfl)⟩
      (.cons ⟨rfl, .mutBorrowDead rfl rfl hd (.lit rfl rfl) (.lit rfl rfl)⟩
        (.cons ⟨rfl, .mutLoanDead rfl rfl hd (.lit rfl rfl)⟩
          (.cons ⟨rfl, .var rfl rfl⟩
            (.cons ⟨rfl, .bot rfl rfl (.refl rfl)⟩ .nil))))

theorem copy_step (D : BC.DeclCtx) :
    BC.EvalStmt D callee.tyVarCtx finishedContext ended
      (.assign ⟨"y", []⟩ (.op (.copy ⟨"x", []⟩)))
      {.state .unit finishedContext copied} := by
  refine .assign (Ω₁ := ended) (π_dest := ⟨0, []⟩) (τ_dest := .bot (.lit .bool)) rfl ?_
    (.base rfl rfl (.base rfl rfl rfl) rfl) (.bot rfl)
    (.symm (.bot rfl (.refl rfl))) (.base rfl (.base rfl rfl) rfl) rfl
  exact .op rfl (.copy (π := ⟨2, [.loan]⟩) rfl
    (.base rfl rfl (.enterMutableLoan rfl .empty rfl rfl
      (.base rfl rfl rfl)) rfl) (.lit rfl rfl) rfl)

private theorem unit_prefix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ₁ Γ₂ : BC.LftCtx} {Ω Ω₁ Ω₂ : BC.Env} {s : BC.Statement}
    {b : BC.Block} {Out : Set BC.Outcome}
    (hr : BC.Reorg D Δ Γ Ω Γ₁ Ω₁)
    (hs : BC.EvalStmt D Δ Γ₁ Ω₁ s {.state .unit Γ₂ Ω₂})
    (hb : BC.EvalBlock D Δ Γ₂ Ω₂ b Out) :
    BC.EvalBlock D Δ Γ Ω (s :: b) Out := by
  refine .seq (cont := fun _ => Out) rfl hr hs ?_ ?_ ?_
  · intro o ho Γ_o Ω_o heq
    have ho' : o = .state .unit Γ₂ Ω₂ := ho
    rw [ho'] at heq
    cases heq
    exact hb
  · intro o ho hn
    exact (hn Γ₂ Ω₂ ho).elim
  · ext o
    simp

theorem body_check (D : BC.DeclCtx) :
    BC.EvalBlock D callee.tyVarCtx BC.LftCtx.empty callee.env callee.body {.abort} := by
  have habort : BC.EvalBlock D callee.tyVarCtx finishedContext copied [.abort] {.abort} := by
    refine .seq (cont := fun o => {o}) rfl .refl (.abort rfl rfl) ?_ ?_ ?_
    · intro o ho Γ_o Ω_o heq
      have ho' : o = .abort := ho
      rw [ho'] at heq
      cases heq
    · intro o ho hn
      rfl
    · ext o
      simp
  have hcopy := unit_prefix (Relation.ReflTransGen.single (end_step D)) (copy_step D) habort
  apply unit_prefix (Γ₁ := context) ?_ (borrow_step D) hcopy
  exact Relation.ReflTransGen.single
    (.freshLifetime (by simp [BC.LftCtx.fresh, BC.LftCtx.empty]) rfl rfl)

theorem borrowChecks {D : BC.DeclCtx} (hwf : callee.WellFormed D) :
    callee.BorrowChecks D hwf := by
  refine ⟨{.abort}, ?_, ?_⟩
  · rw [callee_context hwf]
    exact body_check D
  · intro o ho
    exact Or.inl ho

theorem declarations_borrowChecks :
    ∀ f f_d, declarations.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed declarations, f_d.BorrowChecks declarations hwf := by
  intro f f_d h hwf
  have heq : callee = f_d := Option.some.inj h
  subst f_d
  exact borrowChecks hwf

def source : Env :=
  ⟨[.binding (.named "arg") EndableInstantiation.value,
    .binding (.named "dest") (.lit (.bool false))]⟩

def afterArgs : BC.Env :=
  ⟨[("arg", .bot EndableInstantiation.argument), ("dest", .lit .bool)]⟩

def operands : List BC.Operand := [.move ⟨"arg", []⟩, .lit (.bool false)]

theorem source_image :
    source.toBC =
      ⟨[("arg", EndableInstantiation.argument), ("dest", .lit .bool)]⟩ := by
  simp [source, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    EndableInstantiation.value_image, Value.toBC, BC.Literal.Val.toType, BC.Literal.Val.ty]

theorem source_invariant_acyclic :
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty [] source ∧
      source.BorrowDepAcyclic := by
  have hleaves : ∀ p ∈ (Env.mk []).bindings,
      (∃ l, p.2 = Value.lit l) ∨ ∃ τ, p.2 = Value.bot none τ := by
    intro p hp
    simp [Env.bindings] at hp
  have he : Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty [] ⟨[]⟩ :=
    literal_bottom_invariant declarations_wf
      (TyVarCtx.WellFormed.empty _ _) hleaves
      (by intro p hp; simp [Env.bindings] at hp)
      (by intro p hp; simp [Env.outFrames, Env.bindings] at hp)
  have hfw : ∀ {π v}, EnvRead ⟨[]⟩ π v → EnvRead source (rootPath id π) v := by
    intro π v hr
    cases hr with
    | base hl hr => simp [Env.lookup, Env.bindings] at hl
  have hbw : ∀ {π v}, v.loans ≠ [] → EnvRead source π v →
      ∃ π₀, EnvRead ⟨[]⟩ π₀ v ∧ rootPath id π₀ = π := by
    intro π v hn hr
    have hs : v.loanSet ⊆ (∅ : Finset LoanId) := by
      simpa [source, Env.loanSet, Env.loans, Env.bindings,
        EndableInstantiation.value, Value.loans] using hr.loanSet_subset
    have hnil : v.loans = [] := by
      simpa [Value.loanSet] using Finset.subset_empty.mp hs
    exact (hn hnil).elim
  have hw : ∀ p ∈ source.bindings,
      p.2.WellFormed declarations TyVarCtx.empty BC.LftCtx.empty ∅ := by
    intro p hp
    simp [source, Env.bindings] at hp
    rcases hp with rfl | rfl
    · exact EndableInstantiation.value_wellFormed _ _ _
    · simp [Value.WellFormed]
  have hl : Env.AllValidLifetimes BC.LftCtx.empty source := by
    intro p hp
    simp [source, Env.bindings] at hp
    rcases hp with rfl | rfl
    · exact EndableInstantiation.value_allLive _
    · trivial
  have hw' := wellFormed_relocate id he.core.wellFormedAndLive hw hl hfw hbw
  have hc : source.ClosedCycles := closedCycles_relocate id he.closedCycles hfw hbw
  have ha : (Env.mk []).BorrowDepAcyclic := literal_bottom_acyclic hleaves
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, acyclic_relocate id ha hbw⟩
  · rw [Env.consAnonList_nil]
    exact hw'
  · intro b v hp hb
    subst b
    simp [source, Env.bindings] at hp
  · intro p hp
    simp [source, Env.outFrames, Env.bindings] at hp
  · rw [Env.consAnonList_nil]
    exact hc

theorem bc_call_rejected (Out : Set BC.Outcome) :
    ¬ BC.EvalStmt declarations TyVarCtx.empty.toBC BC.LftCtx.empty source.toBC
      (.call ⟨"dest", []⟩ "f" [] [EndableInstantiation.argument] operands)
      Out := by
  intro h
  cases h with
  | call heq hd hl ht hm hi hα hτ hwf hend hc hmove hforget
      hstart hsteps hargs hout hacc hdrop hcompat hwrite hOut =>
      cases heq
      exact EndableInstantiation.argument_not_endable _ _ _ ∅
        (hend _ (List.mem_singleton_self _))
  | assign hs hr hp hf hc hw ho => cases hs
  | abort hs ho => cases hs
  | nop hs ho => cases hs
  | «return» hs ho => cases hs
  | «break» hs ho => cases hs
  | «continue» hs ho => cases hs
  | free hs hp hf hc hw ho => cases hs
  | switch hs hop hb hc hfb hc' ho => cases hs
  | matchCons hs ha hb ho hc => cases hs
  | matchAdt hs ha hd hc hw hb ho hb' => cases hs
  | loop hs hg ht hb hc ho => cases hs

def substitution : BC.Subst :=
  ⟨id, fun a => if a = "T" then EndableInstantiation.argument else .var a⟩

def residual : Env :=
  ⟨[.binding (.named "arg") (.bot none EndableInstantiation.argument),
    .binding (.named "dest") (.lit (.bool false))]⟩

def instantiatedBorrowed : BC.Env :=
  ⟨borrowed.bindings.map (fun p => (p.1, p.2.subst substitution))⟩

theorem substitution_fresh :
    SubstFresh substitution callee BC.LftCtx.empty []
      [EndableInstantiation.argument] residual := by
  simp [SubstFresh, substitution, BC.Subst.applyLft, callee, BC.LftLive,
    BC.LftCtx.empty, residual, Env.lifetimeSet, Env.bindings, Value.allLifetimes,
    EndableInstantiation.argument, BC.Value.allLifetimes]

theorem substitution_signature :
    (∀ (i : Nat) α, callee.lifetimes[i]? = some α →
      ([] : List Lifetime)[i]? = some (substitution.applyLft α)) ∧
    (∀ (j : Nat) a, callee.typeVars[j]? = some a →
      [EndableInstantiation.argument][j]? = some (substitution.applyTy a)) := by
  constructor
  · simp [callee]
  · intro j a hj
    cases j with
    | zero => cases hj; rfl
    | succ j => simp [callee] at hj

theorem body_subst :
    BC.Block.subst substitution callee.body = callee.body := by
  simp [callee, BC.Block.subst, BC.Statement.subst, BC.Rvalue.subst, BC.Operand.subst]

theorem instantiatedBorrowed_allValid :
    BC.Env.AllValidLifetimes context instantiatedBorrowed := by
  simp [BC.Env.AllValidLifetimes, instantiatedBorrowed, borrowed, substitution,
    BC.Value.subst, EndableInstantiation.argument, BC.Value.AllValidLifetimes,
    BC.LftLiveOpt, BC.LftLive, context, BC.LftCtx.addLive]

theorem instantiatedBorrowed_not_endable (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    ¬ BC.Endable D Δ Γ Alpha instantiatedBorrowed := by
  intro h
  have hm : ("arg", EndableInstantiation.argument) ∈ instantiatedBorrowed.bindings := by
    simp [instantiatedBorrowed, borrowed, BC.Value.subst, substitution]
  exact EndableInstantiation.argument_not_endable D Δ Γ Alpha (h _ hm)

theorem instantiated_borrow_step (D : BC.DeclCtx) (Δ : BC.TyVarCtx) :
    BC.EvalStmt D Δ context (declaredEnv callee substitution)
      (.assign ⟨"b", []⟩ (.mutBorrow ⟨"x", []⟩))
      {.state .unit context instantiatedBorrowed} := by
  simpa [declaredEnv_eq, callee, instantiatedBorrowed, borrowed, BC.Value.subst,
    substitution, BC.Subst.applyLft, BC.Subst.applyTy] using
    borrow_at_type D Δ EndableInstantiation.argument

theorem instantiated_prefix (D : BC.DeclCtx) (Δ : BC.TyVarCtx) :
    BC.EvalBlock D Δ BC.LftCtx.empty (declaredEnv callee substitution)
      [.assign ⟨"b", []⟩ (.mutBorrow ⟨"x", []⟩)]
      {.state .unit context instantiatedBorrowed} := by
  apply unit_prefix (Γ₁ := context) ?_ (instantiated_borrow_step D Δ)
    (.empty rfl .refl rfl)
  exact Relation.ReflTransGen.single
    (.freshLifetime (by simp [BC.LftCtx.fresh, BC.LftCtx.empty]) rfl rfl)

theorem finished_not_live (α : Lifetime) : ¬ BC.LftLive finishedContext α := by
  classical
  intro h
  have hsrc : BC.LftLive context α := (Finset.mem_filter.mp h).1
  have he : α = β := by
    simpa [BC.LftLive, context, BC.LftCtx.addLive, BC.LftCtx.empty] using hsrc
  subst α
  exact (BC.LftDead.killed context (some β)).not_live h

/-- No other direct rule can replace the failed instantiated ending step.
This does not exclude a multi-step reorganization or a different body derivation. -/
theorem instantiated_no_direct_end (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Ω' : BC.Env) :
    ¬ BC.DirectReorg D Δ context instantiatedBorrowed finishedContext Ω' := by
  have hl : BC.LftLive context β := by
    simp [BC.LftLive, context, BC.LftCtx.addLive]
  intro h
  cases h with
  | subtype hg hs hv =>
      apply finished_not_live β
      rw [hg]
      exact hl
  | equiv hle hge he => exact finished_not_live β (hle.1 β hl)
  | freshLifetime hf hg he =>
      apply finished_not_live β
      rw [hg]
      exact Finset.mem_insert_of_mem hl
  | addConstraint ha hb hg he =>
      apply finished_not_live β
      rw [hg]
      exact hl
  | collapseLifetimes hm he hf hfixed hg hv =>
      rename_i σ α β'
      apply finished_not_live (σ β)
      rw [hg]
      exact Finset.mem_image.mpr ⟨β, hl, rfl⟩
  | substLifetimes hi hf hg he =>
      rename_i σ
      apply finished_not_live (σ β)
      rw [← hg]
      exact Finset.mem_image.mpr ⟨β, hl, rfl⟩
  | endLifetimes hc he hv hg =>
      exact instantiatedBorrowed_not_endable D Δ context _ he

/-- The checked source and generic body remain valid, but BC rejects the
    non-endable actual type. The independent ending evidence is conditional
    transport evidence, not a counterexample for a permitted CALL. -/
theorem checked_argument_rejection :
    declarations.WellFormed ∧
    (∀ f f_d, declarations.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed declarations, f_d.BorrowChecks declarations hwf) ∧
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty [] source ∧
    source.BorrowDepAcyclic ∧
    (∀ Out, ¬ BC.EvalStmt declarations TyVarCtx.empty.toBC BC.LftCtx.empty source.toBC
      (.call ⟨"dest", []⟩ "f" [] [EndableInstantiation.argument] operands)
      Out) ∧
    SubstFresh substitution callee BC.LftCtx.empty []
      [EndableInstantiation.argument] residual ∧
    BC.EvalBlock declarations callee.tyVarCtx BC.LftCtx.empty callee.env
      callee.body {.abort} ∧
    BC.DirectReorg declarations callee.tyVarCtx context borrowed finishedContext ended ∧
    BC.Env.AllValidLifetimes context instantiatedBorrowed ∧
    ¬ BC.Endable declarations TyVarCtx.empty.toBC context {β} instantiatedBorrowed :=
  ⟨declarations_wf, declarations_borrowChecks,
    source_invariant_acyclic.1, source_invariant_acyclic.2, bc_call_rejected,
    substitution_fresh, body_check declarations, end_step declarations,
    instantiatedBorrowed_allValid, instantiatedBorrowed_not_endable _ _ _ _⟩

end BorrowCheck.LLBCA.Call.BorrowingBody

end

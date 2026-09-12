module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Normalize
public import BorrowCheck.LLBCA.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA.Call.Return

def declaration (b : Bool) : BC.FunDecl :=
  { lifetimes := [], typeVars := [], inputs := [], locals := []
    output := .lit .bool, lifetimeConstraints := ∅
    move := [], forget := []
    body := [.assign BC.outPlace (.op (.lit (.bool b))), .return] }

def caller (old : Bool) (tail : Env) : Env :=
  ⟨.binding (.named "x") (.lit (.bool old)) :: tail.elems⟩

def entry (old : Bool) (tail : Env) : Env :=
  ⟨.binding (.named BC.outVar) (.bot none (.lit .bool)) ::
    .frame :: (caller old tail).elems⟩

def returned (b old : Bool) (tail : Env) : Env :=
  (⟨.binding (.named BC.outVar) (.lit (.bool b)) ::
    .frame :: (caller old tail).elems⟩ : Env).pushAnon
      (.bot none (.lit .bool))

def moved (old : Bool) (tail : Env) : Env :=
  (entry old tail).pushAnon (.bot none (.lit .bool))

def popped (old : Bool) (tail : Env) : Env :=
  ⟨.binding .anon (.bot none (.lit .bool)) ::
    .binding .anon (.bot none (.lit .bool)) :: (caller old tail).elems⟩

def written (b : Bool) (tail : Env) : Env :=
  ⟨.binding .anon (.bot none (.lit .bool)) ::
    .binding .anon (.bot none (.lit .bool)) :: (caller b tail).elems⟩

def result (b old : Bool) (tail : Env) : Env :=
  (written b tail).pushAnon (.lit (.bool old))

theorem declaration_wf (D : BC.DeclCtx) (b : Bool) :
    (declaration b).WellFormed D := by
  simp [BC.FunDecl.WellFormed, declaration, BC.FunDecl.tyVarCtx,
    BC.Value.allLifetimes, BC.Value.typeVars,
    BC.Value.noEmptyLifetime, BC.Value.isMoveable, BC.outVar]

theorem borrowChecks {D : BC.DeclCtx} (b : Bool)
    (hwf : (declaration b).WellFormed D) :
    (declaration b).BorrowChecks D hwf := by
  let Γ := (declaration b).lftCtx hwf.validLftCtx
  let Ω : BC.Env := ⟨[(BC.outVar, .lit .bool)]⟩
  have ha : BC.EvalStmt D (declaration b).tyVarCtx Γ (declaration b).env
      (.assign BC.outPlace (.op (.lit (.bool b)))) {.state .unit Γ Ω} := by
    exact .assign (π_dest := ⟨0, []⟩) (τ_dest := .bot (.lit .bool)) rfl
      (.op rfl (.lit rfl rfl rfl)) (.base rfl rfl (.base rfl rfl rfl) rfl)
      (.bot rfl) (BC.Compat.symm (.bot rfl (.refl rfl)))
      (.base rfl (.base rfl rfl) rfl) rfl
  have hr : BC.EvalBlock D (declaration b).tyVarCtx Γ Ω [.return]
      {.state .return Γ Ω} := by
    refine .seq (cont := fun o => {o}) rfl Relation.ReflTransGen.refl
      (.return rfl rfl) ?_ ?_ ?_
    · intro o ho Γ_o Ω_o heq
      have ho' : o = .state .return Γ Ω := ho
      rw [ho'] at heq
      cases heq
    · intro o ho hnot
      rfl
    · ext o
      simp
  refine ⟨{.state .return Γ Ω}, ?_, ?_⟩
  · refine .seq (cont := fun _ => {.state .return Γ Ω}) rfl
      Relation.ReflTransGen.refl ha ?_ ?_ ?_
    · intro o ho Γ_o Ω_o heq
      have ho' : o = .state .unit Γ Ω := ho
      rw [ho'] at heq
      cases heq
      exact hr
    · intro o ho hnot
      exact (hnot Γ Ω ho).elim
    · ext o
      simp
  · intro o ho
    exact Or.inr ⟨Γ, Ω, ho, by simp [declaration],
      ⟨.lit .bool, rfl, .refl rfl⟩,
      fun _ h => h, fun _ h => h, fun _ _ h => h⟩

theorem caller_toBC (b : Bool) (tail : Env) :
    (caller b tail).toBC = ⟨("x", .lit .bool) :: tail.toBC.bindings⟩ := by
  simp [caller, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC,
    BC.Literal.Val.toType, BC.Literal.Val.ty]

theorem result_toBC (b old : Bool) (tail : Env) :
    (result b old tail).toBC = (caller old tail).toBC := by
  simp [result, written, caller, Env.pushAnon, Env.toBC, Env.curFrame,
    Env.bindings, bindingsToBC, Value.toBC, BC.Literal.Val.toType, BC.Literal.Val.ty]

theorem result_outFrames (b old : Bool) (tail : Env) :
    (result b old tail).outFrames = (caller old tail).outFrames := by
  simp [result, written, caller, Env.pushAnon, Env.outFrames]

theorem typechecking {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (Γ : BC.LftCtx)
    (b old : Bool) (tail : Env) {f : String}
    (hdecl : D.HasFunDecl f (declaration b)) :
    BC.EvalStmt D Δ Γ (caller old tail).toBC (.call ⟨"x", []⟩ f [] [] [])
      {.abort, .state .unit Γ (result b old tail).toBC} := by
  rw [result_toBC, caller_toBC]
  refine .call (f_d := declaration b) (m := 0)
    (Ωs := fun _ => ⟨("x", .lit .bool) :: tail.toBC.bindings⟩)
    (υs := fun _ => .lit .bool) (τ_out := .lit .bool)
    (τ_dest := .lit .bool) (π_dest := ⟨0, []⟩)
    rfl hdecl rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
    (by simp [declaration])
    (by simp) (by simp) rfl (by simp) (by simp) ?_
    (.base rfl rfl (.base rfl rfl rfl) rfl) (.lit rfl) (.refl rfl)
    (.base rfl (.base rfl rfl) rfl) rfl
  simp [BC.Value.substFunDecl, BC.Value.substDecl, declaration]

theorem body_evaluation {D : BC.DeclCtx} {Δ : TyVarCtx} (Γ : BC.LftCtx)
    (b old : Bool) (tail : Env) (n : Nat) (σ : BC.Subst) :
    EvalBlock D Δ Γ.freeze (entry old tail) n
      (BC.Block.subst σ (declaration b).body)
      (.state .return Γ.freeze (returned b old tail)) := by
  have hto : ToBC (.lit (.bool b)) (.lit .bool) := .lit rfl rfl
  have hassign : EvalStmt D Δ Γ.freeze (entry old tail) n
      (.assign BC.outPlace (.op (.lit (.bool b))))
      (.state .unit Γ.freeze (returned b old tail)) := by
    refine .assign (π_dest := ⟨0, []⟩) (τ_dest := .bot (.lit .bool))
      (Ω₁ := entry old tail)
      (Ω₂ := ⟨.binding (.named BC.outVar) (.lit (.bool b)) ::
        .frame :: (caller old tail).elems⟩)
      rfl (.op rfl (.lit rfl rfl rfl)) ?_ (.bot rfl)
      (.bot rfl rfl) ?_ ?_ rfl rfl
    · exact .base rfl rfl (.base rfl rfl)
    · exact ⟨_, _, hto, .bot rfl rfl, BC.Compat.symm (.bot rfl (.refl rfl))⟩
    · exact .base rfl (.base rfl rfl) rfl
  simpa [declaration, BC.Block.subst, BC.Statement.subst, BC.Rvalue.subst,
    BC.Operand.subst] using
    (EvalBlock.seqContinue rfl
      Relation.ReflTransGen.refl hassign
      (EvalBlock.seqExit (b_tail := []) rfl Relation.ReflTransGen.refl
        (EvalStmt.return rfl rfl) (by simp [Outcome.isUnit])))

/-- A legal body-entry prefix can normalize the caller without changing the
    fixed initial call frame or freshness against the original caller. -/
theorem evaluation_after_entry_reorg {D : BC.DeclCtx} {Δ : TyVarCtx} (Γ : BC.LftCtx)
    (b old : Bool) (tail tail' : Env) (n : Nat) {f : String}
    (hdecl : D.HasFunDecl f (declaration b))
    (hentry : Reorg D Δ Γ.freeze (entry old tail) Γ.freeze (entry old tail')) :
    EvalStmt D Δ Γ (caller old tail) (n + 1) (.call ⟨"x", []⟩ f [] [] [])
      (.state .unit Γ (result b old tail')) := by
  obtain ⟨σ, hσlft, hσty, hfresh⟩ :=
    exists_freshSubst (declaration b) Γ [] [] (caller old tail)
      (by simp [declaration]) (by simp [declaration]) rfl rfl
  have hframe :
      (FunDecl.envCall (declaration b) σ (fun _ => .lit (.bool b))).pushCallFrame
        (caller old tail) = entry old tail := by
    simp [FunDecl.envCall, declaration, BC.Value.subst, Env.pushCallFrame, entry]
  have hto : ToBC (.lit (.bool b)) (.lit .bool) := .lit rfl rfl
  have hbody := (body_evaluation Γ b old tail' n σ).reorg_prefix hentry
  refine .callBodyReturn (f_d := declaration b) (σ := σ)
    (Ωs := fun _ => caller old tail) (υs := fun _ => .lit (.bool b))
    (m := 0) (Γ₁ := Γ.freeze)
    (Ω_e := entry old tail)
    (Ω_c := ⟨[.binding (.named BC.outVar) (.bot none (.lit .bool))]⟩)
    (Γ' := Γ.freeze) (Ω'₁ := returned b old tail')
    (v_o := .lit (.bool b)) (v_out := .lit (.bool b))
    (π_o := ⟨1, []⟩) (Ω'₂ := returned b old tail')
    (Ω'₃ := moved old tail') (Ω'₄ := popped old tail')
    (π_dest := ⟨2, []⟩) (v_dest := .lit (.bool old)) (τ_dest := .lit .bool)
    (Ω'₅ := written b tail')
    rfl rfl hdecl rfl rfl rfl rfl hσlft hσty rfl (by simp) hfresh rfl
    ?_ rfl hbody ?_ ?_ (.refl rfl) ?_ ?_ ?_ rfl ?_ (.lit rfl rfl) ?_
    (.lit rfl) ?_ rfl rfl
  · rw [← hframe]
    exact EnvSubtypeAux.refl _ _
  · exact ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩
  · exact .base rfl rfl (.base rfl rfl)
  · exact .base rfl (.base rfl rfl) rfl
  · exact .move rfl (.base rfl rfl (.base rfl rfl))
      (.lit rfl) hto (.refl rfl) (.base rfl (.base rfl rfl) rfl)
  · intro p hp
    simp [moved, entry, Env.pushAnon, Env.curFrame, Env.bindings] at hp
    rcases hp with rfl | rfl
    · exact .bot rfl
    · exact .bot rfl
  · exact .base rfl rfl (.base rfl rfl)
  · exact ⟨_, _, hto, .lit rfl rfl, .refl rfl⟩
  · exact .base rfl (.base rfl rfl) rfl

/-- Full return execution: output widening, move, cleanup, pop, caller-context
    write, and retention of both the callee bottom and overwritten destination. -/
theorem evaluation {D : BC.DeclCtx} {Δ : TyVarCtx} (Γ : BC.LftCtx)
    (b old : Bool) (tail : Env) (n : Nat) {f : String}
    (hdecl : D.HasFunDecl f (declaration b)) :
    EvalStmt D Δ Γ (caller old tail) (n + 1) (.call ⟨"x", []⟩ f [] [] [])
      (.state .unit Γ (result b old tail)) :=
  evaluation_after_entry_reorg Γ b old tail tail n hdecl Relation.ReflTransGen.refl

end BorrowCheck.LLBCA.Call.Return

end

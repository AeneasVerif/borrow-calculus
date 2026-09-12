import BorrowCheck.BC.EvalStatement
import BorrowCheck.LLBCA.EvalStatement
import BorrowCheck.BC.Proofs.Lifetime
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Pending
import BorrowCheck.DocGen.ToTypst

/-!
# Proof-argument rendering regressions

Run with `lake build BorrowCheck.DocGen.Tests`. This module is not imported by
production document sections, so its synthetic mappings never enter the figures.
-/

open Lean Lean.Meta

namespace BorrowCheck.DocGen.Tests

open scoped Classical

#guard formatEquationRow "l" "r" 1000 == "l &::= r"

#guard formatEquationRow "l" "r" 0 == "& l ::= \\\n  & quad r"

#guard formatEquationRow "l" "p arrow.r.double q and r" 0 ==
  "& l ::= \\\n  & quad p \\\n  & quad arrow.r.double q \\\n  & quad and r"

#guard wrapPremises #["forall x, P(x) arrow.r.double Q(x) and R(x)"] 0 ==
  #["& forall x, P(x) \\\n  & quad arrow.r.double Q(x) \\\n  & quad and R(x)"]

#guard wrapPremises #["f(p and q)"] 0 == #["f(p and q)"]

#guard estWidth "#pwfvariance($a$)" > estWidth "#symbol($a$)" + 5

#guard estWidth "#pstrongendable($a$)" > estWidth "#symbol($a$)" + 10

section LifetimeContexts

open BC

example : LftCtx → Finset Lifetime := LftCtx.live
example : LftCtx → Finset Lifetime := LftCtx.frozen
example : LftCtx → Finset LftConstraint := LftCtx.constraints
example : FunDecl → Set LftConstraint := FunDecl.lifetimeConstraints
example : TypeDecl → Set LftConstraint := TypeDecl.lifetimeConstraints

example (Γ : LftCtx) (α : Lifetime) :
    (Γ.addLive α).live = insert α Γ.live := rfl

example (Γ : LftCtx) (α β : Lifetime)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) :
    (Γ.addConstraint ⟨α, β⟩).constraints = insert ⟨α, β⟩ Γ.constraints := rfl

example (D : DeclCtx) (f_d : FunDecl) (hwf : f_d.WellFormed D) :
    f_d.lftCtx.live = f_d.lifetimes.toFinset := rfl

example (σ : Lifetime → Lifetime) (Γ : LftCtx) :
    (LftCtx.substLifetimes σ Γ).live = Γ.live.image σ := rfl

example (α β γ : Lifetime) :
    (LftCtx.substLifetimes (fun _ => γ) ((LftCtx.empty.addLive α).addLive β)).live =
      {γ} := by
  simp [LftCtx.substLifetimes, LftCtx.empty, LftCtx.addLive]

example (Γ : LftCtx) (α : Lifetime) :
    ((Γ.addLive α).addLive α).live = (Γ.addLive α).live := by
  simp [LftCtx.addLive]

example (Γ : LftCtx) (α β γ : Lifetime)
    (hα : α ∈ Γ.frozen) (hγ : γ ∈ Γ.frozen)
    (hαβ : LftLe Γ (some α) (some β))
    (hβγ : LftLe Γ (some β) (some γ)) :
    (⟨α, γ⟩ : LftConstraint) ∈ Γ.frozenOnly.constraints :=
  LftCtx.mem_constraints_frozenOnly.mpr ⟨hα, hγ, .trans hαβ hβγ⟩

example (f_d : FunDecl)
    (hvalid : ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (c : LftConstraint) :
    c ∈ f_d.lftCtx.constraints ↔ c ∈ f_d.lifetimeConstraints :=
  LftConstraint.mem_toFinset f_d.lifetimes.toFinset _ (by grind) c

private theorem inst_constraints_exact (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (c' : LftConstraint) :
    c' ∈ (T_d.instLftCtx αs).constraints ↔
      ∃ c ∈ T_d.lifetimeConstraints,
        T_d.lftArg αs c.shorter = some c'.shorter ∧
        T_d.lftArg αs c.longer = some c'.longer :=
  LftConstraint.mem_toFinset (T_d.instLifetimes αs) _ (by grind) c'

private def malformedDecl : TypeDecl :=
  { TypeDecl.default with
    lifetimes := [⟨⟨"a"⟩, .covariant⟩, ⟨⟨"b"⟩, .covariant⟩]
    lifetimeConstraints := {⟨⟨"a"⟩, ⟨"b"⟩⟩, ⟨⟨"unbound"⟩, ⟨"a"⟩⟩} }

example (x y : Lifetime) (c : LftConstraint) :
    c ∈ (malformedDecl.instLftCtx [some x, some y]).constraints ↔ c = ⟨x, y⟩ := by
  rw [inst_constraints_exact]
  have ha : malformedDecl.lftArg [some x, some y] ⟨"a"⟩ = some x := rfl
  have hb : malformedDecl.lftArg [some x, some y] ⟨"b"⟩ = some y := rfl
  have hu : malformedDecl.lftArg [some x, some y] ⟨"unbound"⟩ = none := rfl
  have hc : malformedDecl.lifetimeConstraints =
      {⟨⟨"a"⟩, ⟨"b"⟩⟩, ⟨⟨"unbound"⟩, ⟨"a"⟩⟩} := rfl
  cases c
  simp [hc, ha, hb, hu, eq_comm]

example (Γ : LftCtx) (c : LftConstraint) (hc : c ∈ Γ.constraints) :
    LftLive Γ c.shorter ∧ LftLive Γ c.longer := Γ.liveValid c hc

example (Γ : LftCtx) : ¬ LftLiveNonempty Γ none := id

example (Γ : LftCtx) : LftLiveOpt Γ none := True.intro

example (Γ : LftCtx) (Alpha : Finset Lifetime) (c : LftConstraint)
    (γ : Lifetime) (hγ : γ ∈ Alpha)
    (hpre : LftLe Γ (some c.shorter) (some γ)) :
    c ∉ (Γ.killSet Alpha).constraints := by
  intro hc
  exact (Finset.mem_filter.mp hc).2 ⟨γ, hγ, Or.inl hpre⟩

example (Γ : LftCtx) (α β γ : Lifetime)
    (hαβ : LftLe Γ (some α) (some β))
    (hβγ : LftLe Γ (some β) (some γ)) :
    LftDead (Γ.killSet {γ}) (some α) := by
  apply LftDead.mem
  intro hlive
  exact (Finset.mem_filter.mp hlive).2
    ⟨γ, Finset.mem_singleton_self γ, .trans hαβ hβγ⟩

example (Γ : LftCtx) (α β γ : Lifetime)
    (hαβ : ⟨α, β⟩ ∈ Γ.constraints)
    (hβγ : ⟨β, γ⟩ ∈ Γ.constraints) :
    (⟨α, β⟩ : LftConstraint) ∉ (Γ.killSet {γ}).constraints ∧
      (⟨β, γ⟩ : LftConstraint) ∉ (Γ.killSet {γ}).constraints ∧
      LftDead (Γ.killSet {γ}) (some α) := by
  have hαγ : LftLe Γ (some α) (some γ) :=
    .trans (.assum hαβ) (.assum hβγ)
  refine ⟨?_, ?_, .mem ?_⟩
  · intro hc
    exact (Finset.mem_filter.mp hc).2 ⟨γ, Finset.mem_singleton_self γ, Or.inl hαγ⟩
  · intro hc
    exact (Finset.mem_filter.mp hc).2
      ⟨γ, Finset.mem_singleton_self γ, Or.inl (.assum hβγ)⟩
  · intro hlive
    exact (Finset.mem_filter.mp hlive).2 ⟨γ, Finset.mem_singleton_self γ, hαγ⟩

example (Γ : LftCtx) : endLftArgs Γ [none] = [none] := by
  simp [endLftArgs, LftDead.empty]

example (Γ : LftCtx) (α : Lifetime) (hα : LftLive Γ α) :
    endLftArgs Γ [some α] = [some α] := by
  simp [endLftArgs, hα]

example (Γ : LftCtx) (α : Lifetime) (hα : LftDead Γ (some α)) :
    endLftArgs Γ [some α] = [none] := by
  simp [endLftArgs, hα]

example (D : DeclCtx) (Γ : LftCtx) (l : Literal.Ty) :
    Value.EndLifetimes D Γ (.shrBorrow none (.lit l)) (.shrBorrow none (.lit l)) :=
  .shrBorrowDead rfl rfl .empty (.lit rfl rfl)

example (D : DeclCtx) (Γ : LftCtx) (α : Lifetime) (l : Literal.Ty)
    (hα : LftLive Γ α) :
    Value.EndLifetimes D Γ
      (.shrBorrow (some α) (.lit l)) (.shrBorrow (some α) (.lit l)) :=
  .shrBorrowLive rfl rfl hα (.lit rfl rfl)

example (D : DeclCtx) (Γ : LftCtx) (α : Lifetime) (l : Literal.Ty)
    (hα : LftDead Γ (some α)) :
    Value.EndLifetimes D Γ
      (.shrBorrow (some α) (.lit l)) (.shrBorrow none (.lit l)) :=
  .shrBorrowDead rfl rfl hα (.lit rfl rfl)

end LifetimeContexts

section RuntimeContexts

open BC

example (Γ : LftCtx) (Alpha : Finset Lifetime) (α₀ : Lifetime)
    (ℓ : LLBCA.LoanId) (τ : BC.Value) (v : LLBCA.Value)
    (hgroup : EndableLifetimeCtx Γ Alpha) (hα₀ : α₀ ∈ Γ.frozen)
    (hv : v.noLifetimeFor (Γ.killSet Alpha)) :
    (LLBCA.Value.mutBorrow ℓ α₀ none τ v).noLifetimeFor (Γ.killSet Alpha) := by
  simp only [LLBCA.Value.noLifetimeFor]
  exact ⟨hgroup.frozen_live hα₀, True.intro, hv⟩

example (Γ : LftCtx) (τ : BC.Value) :
    (LLBCA.Value.deadShrBorrow none τ none).noLifetimeFor Γ := by
  simp only [LLBCA.Value.noLifetimeFor, LftLiveOpt]

example (Γ : LftCtx) (α : Lifetime) (τ : BC.Value) (hα : LftLive Γ α) :
    (LLBCA.Value.deadShrBorrow (some α) τ none).noLifetimeFor Γ := by
  simpa only [LLBCA.Value.noLifetimeFor, LftLiveOpt] using hα

example (Γ : LftCtx) (α : Lifetime) (τ : BC.Value) (hα : LftDead Γ (some α)) :
    ¬ (LLBCA.Value.deadShrBorrow (some α) τ none).noLifetimeFor Γ := by
  simpa only [LLBCA.Value.noLifetimeFor, LftLiveOpt] using hα.not_live

example (D : BC.DeclCtx) (Γ : LftCtx) (α : Lifetime) (l : Literal.Ty)
    (hα : LftDead Γ (some α)) :
    LLBCA.Value.EndLifetimes D Γ
      (.deadShrBorrow none (.shrBorrow (some α) (.lit l)) none)
      (.deadShrBorrow none (.shrBorrow none (.lit l)) none) :=
  .deadShrBorrowNone rfl rfl (.shrBorrowDead rfl rfl hα (.lit rfl rfl))

example (Γ : LftCtx) (l : Literal.Ty) :
    (LLBCA.Value.cyclicMutLoan true ⟨0⟩ none (.lit l) []).pendingCount Γ = 0 := by
  simp [LLBCA.Value.pendingCount, LftLiveOpt]

example (Γ : LftCtx) (c : LftConstraint) (hc : c ∈ Γ.constraints)
    (hne : c.shorter ≠ c.longer) (l : Literal.Ty) :
    (LLBCA.Value.cyclicMutLoan true ⟨0⟩ (some c.shorter) (.lit l) []).hardCount
        {c.longer} = 0 ∧
    (LLBCA.Value.cyclicMutLoan true ⟨0⟩ (some c.shorter) (.lit l) []).hardCountIn
        (Γ.killSet {c.longer}) = 1 := by
  have hdead : LftDead (Γ.killSet {c.longer}) (some c.shorter) := by
    apply LftDead.mem
    intro hlive
    exact (Finset.mem_filter.mp hlive).2
      ⟨c.longer, Finset.mem_singleton_self c.longer, .assum hc⟩
  constructor
  · simp [LLBCA.Value.hardCount, hne]
  · simp [LftLiveOpt, hdead.not_live]

end RuntimeContexts

section BinderFreeEnvironments

open LLBCA

example : Binder → Value → EnvElem := EnvElem.binding
example : Env → List (Binder × Value) := Env.bindings
example : LLBC.Env → List (LLBC.TypedBinder × LLBC.Value) := LLBC.Env.bindings
example : LLBC.TypedBinder → BC.Value := LLBC.TypedBinder.ty

example (Ω : Env) (v : Value) : Ω.pushAnon v = Env.consAnon v Ω := rfl

example (Ω : Env) (v w : Value) :
    ((Env.mk [.binding (.named "callee") v, .binding .anon w]).pushCallFrame Ω).popFrame =
      Env.mk (.binding .anon v :: .binding .anon w :: Ω.elems) := rfl

example (v w : Value) :
    (Env.mk [.binding (.named "current") v, .frame,
      .binding (.named "outer") w]).findVarPos "outer" = none := rfl

example (v w : Value) :
    (Env.mk [.binding (.named "current") v, .frame,
      .binding (.named "outer") w]).lookup 1 = some w := rfl

example (σ : Lifetime → Lifetime) (v w : Value) :
    (Env.mk [.binding (.named "x") v, .frame, .binding .anon w]).substLifetimes σ =
      Env.mk [.binding (.named "x") (v.substLifetimes σ), .frame,
        .binding .anon (w.substLifetimes σ)] := rfl

example (α : Lifetime) :
    (Env.mk [.binding (.named "x")
      (.bot none (.shrBorrow (some α) (.lit .bool)))]).lifetimeSet = {α} := by
  simp [Env.lifetimeSet, Env.bindings, Value.allLifetimes, BC.Value.allLifetimes]

example (τ : BC.Value) (σ : BC.Subst) (v : Value) :
    (FunDecl.envCall
      ⟨[], [], [("input", τ)], τ, [("local", τ)], [], [], [], ∅⟩
      σ (fun _ => v)).elems =
      [.binding (.named "local") (.bot none (τ.subst σ)),
        .binding (.named "input") v,
        .binding (.named BC.outVar) (.bot none (τ.subst σ))] := rfl

end BinderFreeEnvironments

@[typst "testCompound" [true] true]
def compound (n : Nat) : Nat := n

@[typst "testTrailing" [true, false] false]
def trailing (n : Nat) (h : n = n) : Nat :=
  Eq.ndrec (motive := fun _ => Nat) n h

@[typst "testMiddle" [true, true, false] false]
def middle (n : Nat) (h : n = n) (m : Nat) : Nat :=
  Eq.ndrec (motive := fun _ => Nat) (n + m) h

@[typst "testPropData" [true, false] false]
def propData (P : Prop) (h : P) : Prop := h = h

@[typst "testJudgement" [true] false]
inductive Judgement (P : Prop) : Prop where
  | step : P → Judgement P

private def checkOutput (label : String) (render : TypstM String)
    (expected : String) : MetaM String := do
  let (actual, warnings) ← render.run #[]
  unless warnings.isEmpty do
    throwError "{label}: unexpected unmapped constants {warnings}"
  unless actual == expected do
    throwError "{label}: expected {expected}, got {actual}"
  return actual

private def checkBorrowChecks : MetaM String :=
  withLocalDeclD `D (mkConst ``BC.DeclCtx) fun D =>
    withLocalDeclD `f_d (mkConst ``BC.FunDecl) fun f_d =>
      withLocalDeclD `hwf (mkApp2 (mkConst ``BC.FunDecl.WellFormed) D f_d) fun hwf => do
        let hvalid := mkApp3 (mkConst ``BC.FunDecl.WellFormed.validLftCtx) D f_d hwf
        discard <| checkOutput "Function context with its WF-derived certificate"
          (ppTypst (mkApp2 (mkConst ``BC.FunDecl.lftCtx) f_d hvalid))
          "#dlftctx($f_(d)$)"
        checkOutput "BorrowChecks with a local WF proof"
          (ppTypst (mkApp3 (mkConst ``BC.FunDecl.BorrowChecks) D f_d hwf))
          "#jborrowchecks($D$, $f_(d)$)"

private def checkProofPositions : MetaM (Array String) :=
  withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `m (mkConst ``Nat) fun m => do
      let a := mkApp (mkConst ``compound) n
      let b := mkApp (mkConst ``compound) m
      withLocalDeclD `h (← mkEq a a) fun h => do
        let trailingOutput ← checkOutput "Trailing proof"
          (ppTypst (mkApp2 (mkConst ``trailing) a h))
          "#testTrailing($#testCompound($n$)$)"
        /- After erasing explicit argument 1, argument 2 must still use the
           ungrouped metadata at index 2, not the grouped metadata at index 1. -/
        let middleOutput ← checkOutput "Middle proof and asymmetric grouping"
          (ppTypst (mkApp3 (mkConst ``middle) a h b))
          "#testMiddle($#testCompound($n$)$, $(#testCompound($m$))$)"
        return #[trailingOutput, middleOutput]

private def checkPropData : MetaM String :=
  withLocalDeclD `P (mkSort .zero) fun P =>
    withLocalDeclD `h P fun h =>
      checkOutput "Prop-valued data is not a proof"
        (ppTypst (mkApp2 (mkConst ``propData) P h))
        "#testPropData($P$)"

private def checkRulePremise : MetaM String := do
  let info ← getConstInfo ``Judgement.step
  forallTelescopeReducing info.type fun xs _ => do
    let (vars, premises) ← classifyBinders xs
    unless vars.size == 1 && premises == #[xs[0]!] do
      throwError "The proposition must remain data and its proof a rule premise"
  checkOutput "Proof premises remain in inference rules"
    (do return (← renderCtor "Test-Proof-Premise" ``Judgement.step).2)
    "$ #nrule(\n      name: [Test-Proof-Premise],\n      $P$,\n      $#testJudgement($P$)$,\n    ) $"

private def checkEquationLayout : MetaM Unit := do
  let (actual, warnings) ← (renderEquationBlock {
    decl := ``BC.Value.StrongEndable
    title := "Strong endability"
  }).run #[]
  unless warnings.isEmpty do
    throwError "Strong-endability equations have unmapped constants {warnings}"
  unless actual.contains "#grid(columns: 1, align: left" do
    throwError "Equation branches must have independent alignment scopes"
  if actual.contains "&::= \\" then
    throwError "Wide continuations must not inherit the left-hand-side column width"
  unless actual.contains "  & quad arrow.r.double " do
    throwError "Long quantified implications must split without dropping the implication"

private def checkEndingRules : MetaM Unit := do
  for ctor in [``BC.DirectReorg.endLifetimes, ``LLBCA.DirectReorg.endLifetimes] do
    let (rendered, warnings) ← (renderCtor "Reorg-EndLifetimes" ctor).run #[]
    unless warnings.isEmpty do
      throwError "Lifetime-ending rule has unmapped constants {warnings}"
    unless rendered.2.contains "#pendablelifetimectx(" &&
        rendered.2.contains "#lkillset($Gamma$, $Alpha$)" do
      throwError "Lifetime-ending rule lost its source endability or exact killed target"
    if rendered.2.contains "autoParam" || rendered.2.contains "liveValid" ||
        rendered.2.contains "LftMem" then
      throwError "Lifetime-ending rule leaked proof certificates or obsolete membership"

private def checkCallRules : MetaM Unit := do
  for ctor in [``LLBCA.EvalStmt.callBodyReturn, ``LLBCA.EvalStmt.callBodyStop] do
    let (rendered, warnings) ← (renderCtor "Eval-Call" ctor).run #[]
    unless warnings.isEmpty do
      throwError "Call rule has unmapped constants {warnings}"
    let heldPrefix := "#kw(\"consAnonList\")\\(#kw(\"reverse\")\\(#kw(\"map\")\\(" ++
      "upsilon s, #kw(\"range\")\\(k\\)\\)\\), "
    unless (rendered.2.splitOn heldPrefix).length == 3 do
      throwError "Call rule must retain the exact reversed range/map prefix on both sides"

private def checkBinderFree : MetaM (Array String) :=
  withLocalDeclD `b (mkConst ``LLBCA.Binder) fun b =>
    withLocalDeclD `v (mkConst ``LLBCA.Value) fun v =>
      withLocalDeclD `E (mkConst ``LLBCA.Env) fun E =>
        withLocalDeclD `τ (mkConst ``BC.Value) fun τ => do
          let binding ← checkOutput "Bare LLBCα binding"
            (ppTypst (mkApp2 (mkConst ``LLBCA.EnvElem.binding) b v))
            "#ebinding($b$, $v$)"
          let push ← checkOutput "Value-only anonymous push"
            (ppTypst (mkApp2 (mkConst ``LLBCA.Env.pushAnon) E v))
            "#epushanon($E$, $v$)"
          let (bottom, warnings) ← (ppTypst (mkApp2 (mkConst ``LLBCA.Value.bot)
            (mkApp (mkConst ``Option.none [.zero]) (mkConst ``LLBCA.Value)) τ)).run #[]
          unless warnings.isEmpty && bottom.contains "#avbot(" && bottom.contains "tau" do
            throwError "Bottom layout type must remain visible: {bottom}; {warnings}"
          return #[binding, push, bottom]

/-- Checked snippets for an optional standalone Typst rendering artifact. -/
def renderSamples : MetaM String := do
  checkEquationLayout
  checkEndingRules
  checkCallRules
  let expressions := #[← checkBorrowChecks] ++ (← checkProofPositions) ++
    #[← checkPropData] ++ (← checkBinderFree)
  let snippets := expressions.map (fun e => s!"$ {e} $") |>.push (← checkRulePremise)
  return String.intercalate "\n\n" snippets.toList

#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  discard renderSamples

end BorrowCheck.DocGen.Tests

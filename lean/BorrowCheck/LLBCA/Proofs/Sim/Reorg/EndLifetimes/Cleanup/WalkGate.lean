module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsCarry

/-!
# The crossing gate of the post-phase walk (design R27.36 §2.1)

A step of the post-phase walk (`Env.PostWalkStep`) rewrites, at the anchor `⟨i, Q⟩`, the contents
of the mutable borrows its path crosses. Which crossed borrows must carry the crossing fact is
`Env.WalkGate`, a predicate of the borrow's initial lifetime and view:

* every crossing at an outer anchor deep below `⊥` (`Value.BelowBotD`, M3);
* the tracked lifetimes of the caller carry at the depths whose frames contain the binding, and
  the FKS subjects (the selector of the deleted `Env.PostWrapStep`);
* the (O) class at an outer anchor (`Env.OClass`, fix F3);
* the dead borrows with a hidden initial lifetime (`Call.Env.WrapCrossHAt`'s class, round 28).

The crossing fact is context-relative (`Value.CrossTransfer`, fix F5): a crossed borrow's content
before and after the step are related by `Value.WalkCrossTracked`, stated over the anchor's value
before and after the step (so it serves a ⊥ leaf, a VML leaf and a chain raise alike). The old
selector-and-leaf form (`Value.WrapCrossTracked`, `Call.Env.WrapCrossHAt`) gives it
(`Value.WrapCrossTracked.toWalk`, `Call.Env.WrapCrossHAt.toWalk`). Proof-only.

The design's widening of the hidden slice to any view (R27.37 §5, Y10) is not adopted: the attack
(`reports/bc3-atk-r2737.md`, Y7/Y10) left resident progress under the widened gate UNKNOWN.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **which crossed mutable borrows of a walk step at the anchor `⟨i, Q⟩` of the
    binding `root` carry the crossing fact** (design R27.36 §2.1; round 50, F-K11a of
    `reports/bc3-design-k11.md` §1.3: the outer views are gated too).
    Round m440B (G-IFHC, plan step 1 of `reports/bc3-wI-m429.md` cp. 3 / cp. 5): the FKS disjunct
    selects only the subjects NOT inside a fold hiding their chain on the anchor's spine
    (`¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀`: a fold at a prefix of `Q`, the anchor
    included, hides `α₀` or a lifetime of its chain). FKS v2 (`Env.FksMain`), the pre-wrap FKS
    and F‴ₕ constrain `¬ InsideFoldedHidingChain` subjects only, so no carry reads the crossing
    fact of such a borrow; inside a fold hiding its chain, the fold's own field type can give the
    borrow a LIVE node with a bad header in a self-referential declaration, where neither the
    crossing fact nor a Dead-Right one level out exists (m429I cp. 3). -/
def Env.WalkGate (D : BC.DeclCtx) (Γ : BC.LftCtx) (Tr : Nat → Lifetime → Prop) (Ω : Env)
    (i : Nat) (root : Value) (Q : PathElems) (α₀ : Lifetime) (α : Option Lifetime) : Prop :=
  (Ω.curFrame.bindings.length ≤ i ∧ root.BelowBotD D Q) ∨
    (∃ d, Call.Env.outOffset (d + 1) Ω ≤ i ∧ (Tr d α₀ ∨ ∃ b, α = some b ∧ Tr d b)) ∨
    (Env.FksSubject Γ Ω ⟨i, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀) ∨
    (Ω.curFrame.bindings.length ≤ i ∧ Env.OClass Γ Ω α₀ α) ∨ (α = none ∧ α₀ ∈ Ω.hidden) ∨
    (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
      ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ a)

/-- **G-IFHC selects every FKS subject off the folds hiding its chain** (round m440B; m429I's
    scratch `Env.WalkGateNH_m429I.of_fks`): a crossed borrow at `⟨i, Q⟩ ++ (e :: S)` that is not
    inside a fold hiding its chain is selected whenever it is an FKS subject. -/
theorem Env.WalkGate.of_fks_m440B {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
    {i : Nat} {root : Value} {Q S : PathElems} {e : PathElem} {α₀ : Lifetime}
    {α : Option Lifetime} (hs : Env.FksSubject Γ Ω ⟨i, Q⟩ α₀)
    (hnh : ¬ Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ (e :: S)) α₀) :
    Env.WalkGate D Γ Tr Ω i root Q α₀ α :=
  .inr (.inr (.inl ⟨hs, fun hi => hnh hi.field0_m440B⟩))

/-- Proof-only: **the crossing fact of a walk step** rewriting `K` into `K'` along `P`: every
    mutable borrow crossed by `P` (read in `K` at `P₁` with `P = P₁ ++ deref :: P₂`) and selected by
    `Sel`, whose content is `w` before and `w'` after, keeps every typing of its content at its
    promise in a context at least as dead as `Θ` (`Value.CrossTransfer`). -/
def Value.WalkCrossTracked (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx)
    (Sel : Lifetime → Option Lifetime → Prop) (K K' : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
    Read K P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read K' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    Sel α₀ α → Value.CrossTransfer D Δ Θ w w' τ_p

namespace Value.WalkCrossTracked

variable {Δ : TyVarCtx} {Θ : BC.LftCtx} {Sel : Lifetime → Option Lifetime → Prop}
  {K K' : Value} {P : PathElems}

/-- A smaller selection. -/
theorem mono_sel (h : Value.WalkCrossTracked D Δ Θ Sel K K' P)
    {Sel' : Lifetime → Option Lifetime → Prop} (hs : ∀ a b, Sel' a b → Sel a b) :
    Value.WalkCrossTracked D Δ Θ Sel' K K' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS => h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ (hs _ _ hS)

/-- A context at least as dead. -/
theorem mono_ctx (h : Value.WalkCrossTracked D Δ Θ Sel K K' P) {Θ' : BC.LftCtx}
    (hle : BC.Ctx.Le Θ Θ') : Value.WalkCrossTracked D Δ Θ' Sel K K' P :=
  fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS => (h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS).mono hle

/-- Two selections, each with its fact. -/
theorem or (h₁ : Value.WalkCrossTracked D Δ Θ Sel K K' P)
    {Sel' : Lifetime → Option Lifetime → Prop} (h₂ : Value.WalkCrossTracked D Δ Θ Sel' K K' P) :
    Value.WalkCrossTracked D Δ Θ (fun a b => Sel a b ∨ Sel' a b) K K' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hS
  rcases hS with hS | hS
  · exact h₁ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hS
  · exact h₂ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hS

end Value.WalkCrossTracked

/-- A write through a crossed mutable borrow rewrites its content by the rest of the write and
    keeps its header. -/
theorem Write.crossed_content {f f' nd : Value} {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hw : Write f (P₁ ++ .deref :: P₂) nd f') (hr : Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ w', Write w P₂ nd w' ∧ Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  obtain rfl := Read.det hr₁ hr
  cases hw₁ with
  | derefMutBorrow he hp ho hwc =>
      cases he
      cases hp
      subst ho
      exact ⟨_, hwc, hw₀.readback⟩
  | base hp _ => cases hp
  | var he => cases he
  | derefBox he => cases he
  | cyclicMutBorrow he => cases he
  | pinnedMutBorrow he => cases he
  | virtualMutLoan he => cases he
  | fakeMutLoan he => cases he
  | bot he => cases he
  | deadMutBorrow he => cases he
  | deadShrBorrow he => cases he
  | shrLoan he => cases he
  | activatedResBorrow he => cases he
  | resLoan he => cases he
  | activatedResLoan he => cases he
  | cyclicResLoan he => cases he
  | fieldTuple he => cases he
  | fieldAdt he => cases he
  | fieldVariants he => cases he
  | ifThenElse he => cases he

/-- **The old crossing fact gives the walk's** (a ⊥ leaf, `Value.WrapCrossTracked.transfer`): the
    tracked crossed borrows of a well-formed field keep their typings. -/
theorem Value.WrapCrossTracked.toWalk {Δ : TyVarCtx} {Θ Γ₀ : BC.LftCtx} {Α₀ : BC.LftSet}
    {allowDead : Bool} {f f' c : Value} {P : PathElems} {τ_b : BC.Ty} {Tr : Lifetime → Prop}
    (hD : D.WellFormed) (hcr : f.WrapCrossTracked D Tr P τ_b)
    (hwf : f.WellFormed D Δ Γ₀ Α₀ allowDead) (hP : f.BoxBorrowAlong P) (hrc : Read f P c)
    (hc : CompatType D c τ_b) (hwP : Write f P (.bot (some c) τ_b) f') :
    Value.WalkCrossTracked D Δ Θ (fun a _ => Tr a) f f' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hT G _ hG
  subst hPe
  obtain ⟨w'', hw'', hr''⟩ := Write.crossed_content hwP h₁
  have he : w'' = w' := by
    have h := Read.det hr'' h₂
    injection h
  subst he
  exact hcr.transfer hD hwf hP hrc hc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w'' rfl h₁ hw'' (.inl hT) G hG

/-- **The hidden-chain crossing fact of round 28 gives the walk's** at the dead hidden-`α₀`
    slice of the gate. -/
theorem Call.Env.WrapCrossHAt.toWalk {Δ : TyVarCtx} {Θ : BC.LftCtx} {Ω : Env}
    {f f' c : Value} {P : PathElems} {τ_b : BC.Ty}
    (h : Call.Env.WrapCrossHAt D Δ Ω f P c τ_b) (hwP : Write f P (.bot (some c) τ_b) f') :
    Value.WalkCrossTracked D Δ Θ (fun a b => b = none ∧ a ∈ Ω.hidden) f f' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hS G _ hG
  obtain ⟨rfl, hh⟩ := hS
  subst hPe
  obtain ⟨w'', hw'', hr''⟩ := Write.crossed_content hwP h₁
  have he : w'' = w' := by
    have h := Read.det hr'' h₂
    injection h
  subst he
  exact h P₁ P₂ ℓ α₀ τ_p_0 τ_p w w'' rfl h₁ hw'' hh G hG

/-- The walk's crossing fact at a ⊥ leaf, read in the old shape (the content rewritten by the rest
    of the leaf write). -/
theorem Value.WalkCrossTracked.leaf {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Sel : Lifetime → Option Lifetime → Prop} {f f' nd : Value} {P : PathElems}
    (h : Value.WalkCrossTracked D Δ Θ Sel f f' P) (hwP : Write f P nd f') :
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nd w' → Sel α₀ α →
      Value.CrossTransfer D Δ Θ w w' τ_p := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ hw hS
  subst hPe
  obtain ⟨w'', hw'', hr''⟩ := Write.crossed_content hwP h₁
  obtain rfl := Write.det hw hw''
  exact h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' rfl h₁ hr'' hS

end BorrowCheck.LLBCA

end

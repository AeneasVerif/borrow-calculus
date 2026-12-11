module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActDefs

@[expose] public section

/-!
# The cover witness of a terminal step of the End exit walk (round m441A)

`reports/bc3-wA-m441.md`, `reports/bc3-wA-m437.md` cp. 4. The walk's cover (`Env.WalkCov_m437A`,
`WalkCover437.lean`) is carried by a terminal WRAP / WRAP-V / W-DR when the step is the rewrite of
one node at a position the root does not see and, in the current frame, the position has (CF)
(`Env.CrossNonSubj_m230I`): no subject lies strictly above it. The step relations are shared with
the fold pass, which records the kept form instead of (CF) in the current frame, so the walk's
producers record the witness separately (`Env.CovWit_m437A`). The witness is a fact about the pair
of states, not about the step's own decomposition, so a producer may build it from any write it
knows. This file holds the definitions the step builders need (moved here from `WalkCover437.lean`
in round m441A, names kept), below every builder file.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck

/-- Proof-only (round m437A): **the node conditions of a one-node rewrite** `old ↦ nt` for the
    cover: the new node's pin children are the old one's, and along them its visible children too;
    it blocks pinning wherever the old one does; it is no mutable borrow with a view. Every write of
    the End exit pass meets them at its position (a pin-blocking new node has no pin child).
    Round m454A (`reports/bc3-wA-m454.md`): two more fields, read by the backward transport of the
    cover's subject class `Value.ArlSpine_m454A`: an activated reserved loan written is one rewritten
    (same content, `arl`: the pass creates no ARL), and a loan-spine step of the new node is one of
    the old node (`spine`). Round m456A (`reports/bc3-wA-m456.md`, item (b)): one more field, read by
    the backward transport of the narrowed class `Value.ArlFml_m456A`: a fake mutable loan written is
    one rewritten, with the same child (`fml`: the pass creates no fake mutable loan). -/
structure Value.CovRw_m437A (old nt : Value) : Prop where
  pin : ∀ e c, nt.pinChildAt e = some c → old.pinChildAt e = some c
  vis : ∀ e c d, nt.pinChildAt e = some c → old.visibleChildAt e = some d →
    nt.visibleChildAt e = some d
  block : ∀ H, old.PinBlocks H → nt.PinBlocks H
  notMB : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w
  arl : ∀ a τ_p τ_c β τ_f c, nt = .activatedResLoan a τ_p τ_c β τ_f c →
    ∃ a' τ_p' τ_c' β' τ_f', old = .activatedResLoan a' τ_p' τ_c' β' τ_f' c
  spine : ∀ e, nt.LoanSpineAlong false [e] → old.LoanSpineAlong false [e]
  fml : ∀ γ v, nt = .fakeMutLoan γ v → ∃ γ', old = .fakeMutLoan γ' v

/-- A pin-blocking new node with no pin child (the de-reserved loan, `⊥`, VML, a dead wrap, a
    pinned borrow). -/
theorem Value.covRw_block_m437A {old nt : Value} (hp : ∀ e, nt.pinChildAt e = none)
    (hb : ∀ H, nt.PinBlocks H)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
    (ha : ∀ a τ_p τ_c β τ_f c, nt ≠ .activatedResLoan a τ_p τ_c β τ_f c)
    (hs : ∀ e, ¬ nt.LoanSpineAlong false [e]) :
    Value.CovRw_m437A old nt where
  pin e c hc := by rw [hp e] at hc; cases hc
  vis e c _ hc _ := by rw [hp e] at hc; cases hc
  block H _ := hb H
  notMB := hm
  arl a τ_p τ_c β τ_f c he := absurd he (ha a τ_p τ_c β τ_f c)
  spine e h := absurd h (hs e)
  fml γ v he := by
    have h := hp .loan
    rw [he] at h
    cases h

/-- A `⊥`-wrap (WRAP). -/
theorem Value.covRw_bot_m437A {old n : Value} {τ_b : BC.Ty} :
    Value.CovRw_m437A old (.bot (some n) τ_b) :=
  Value.covRw_block_m437A
    (fun e => by cases e with | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl)
    (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with
      | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong])

/-- A virtual mutable loan (WRAP-V). -/
theorem Value.covRw_vml_m437A {old N : Value} {ρ : Lifetime} {τ_N : BC.Ty} :
    Value.CovRw_m437A old (.virtualMutLoan ρ ρ N τ_N []) :=
  Value.covRw_block_m437A
    (fun e => by cases e with | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl)
    (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with
      | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong])

/-- A dead wrap (W-DR). -/
theorem Value.covRw_deadWrap_m437A {old n d : Value} (hdw : d.DeadWrapOf n) :
    Value.CovRw_m437A old d := by
  rcases hdw with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · exact Value.covRw_block_m437A
      (fun e => by cases e with | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl)
      (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with
        | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong])
  · exact Value.covRw_block_m437A
      (fun e => by cases e with | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl)
      (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with
        | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong])

/-- An activated reserved node converts none of its children. -/
theorem Value.actStored_visibleChildAt_m437A {u : Value} {τ : BC.Ty}
    (hs : u.actStored = some τ) (e : PathElem) : u.visibleChildAt e = none := by
  cases u with
  | activatedResBorrow => simp [Value.visibleChildAt]
  | activatedResLoan => simp [Value.visibleChildAt]
  | _ => simp [Value.actStored] at hs

/-- A position inside a folded value is not visible. -/
theorem Value.notVisible_fold_m437A {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (e : PathElem) (P : PathElems) : ¬ root.VisibleAlong (Q ++ e :: P) := fun hv => by
  obtain ⟨-, hv'⟩ := (Read.visibleAlong_append hrK (e :: P)).mp hv
  obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv'
  simp [Value.visibleChildAt] at hc

/-- A position inside an activated reserved node is not visible. -/
theorem Value.notVisible_act_m437A {root u : Value} {Q : PathElems} {τ : BC.Ty}
    (hrK : Read root Q u) (hs : u.actStored = some τ) (e : PathElem) (P : PathElems) :
    ¬ root.VisibleAlong (Q ++ e :: P) := fun hv => by
  obtain ⟨-, hv'⟩ := (Read.visibleAlong_append hrK (e :: P)).mp hv
  obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv'
  rw [Value.actStored_visibleChildAt_m437A hs e] at hc
  cases hc

/-- Proof-only (round m437A; round m441A: the current-frame clause is (CF) itself): **a witness
    write of a terminal step for the cover**: the step is the rewrite of one node of one named
    binding (`Value.CovRw_m437A`), at a position the root does not see, and in the current frame
    the position has (CF) (`Env.CrossNonSubj_m230I`: no subject lies strictly above it). -/
def Env.CovWit_m437A (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out old nt : Value) (W : PathElems),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root W old ∧ Write root W nt out ∧
    Ω' = Ω.update i out ∧ Value.CovRw_m437A old nt ∧ ¬ root.VisibleAlong W ∧
    (¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩)

/-- **A witness of an activated arm** (the write inside the activated node's content). -/
theorem Env.CovWit_m437A.act {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root out u c c' : Value} {Q : PathElems} {τ_s : BC.Ty} {P : PathElems} {old nt : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hcu : u.childAt .loan = some c) (hrc : Read c P old) (hwP : Write c P nt c')
    (hc : Value.CovRw_m437A old nt)
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩) :
    Env.CovWit_m437A Γ Ω (Ω.update i out) := by
  obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hcu hrc hwP
  exact ⟨i, x, root, out, old, nt, _, hget, hr, hw, rfl, hc,
    Value.notVisible_act_m437A hrK hs _ _, hcf⟩

/-- **(CF) at a position gives it at every prefix** (a borrow strictly above the prefix is strictly
    above the position). -/
theorem Env.CrossNonSubj_m230I.prefix_m441A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {W S : PathElems} (h : Env.CrossNonSubj_m230I Γ Ω ⟨i, W ++ S⟩) :
    Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩ := by
  intro q S' ℓ β₀ β' σ_0 σ u₀ hq hS' hr hβ₀ hβ₀p
  refine h q (S' ++ S) ℓ β₀ β' σ_0 σ u₀ ?_ (fun he => hS' (List.append_eq_nil_iff.mp he).1) hr
    hβ₀ hβ₀p
  obtain ⟨qp, qs⟩ := q
  have hpos : i = qp := congrArg Path.pos hq
  have hprj : W = qs ++ S' := congrArg Path.projs hq
  subst hpos hprj
  rw [List.append_assoc]
  rfl

end BorrowCheck.LLBCA

end

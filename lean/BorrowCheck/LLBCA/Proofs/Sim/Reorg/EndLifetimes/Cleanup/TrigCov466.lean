module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinAlong
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ResGood504

/-!
# The trigger cover of the post-phase walk (round m466B)

`reports/bc3-wB-m466.md`. Row `Env.ProgressOpen.candidateT_m206C`'s dead-node case (`hdn`) asks, at a
current-frame trigger `M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` failing (R), for `M`'s forgettability
(F_M, DEAD-RIGHT-F at `M`) or a dead-good node above it (G_vis, which refutes the case). Both, and
(R) itself, are functions of the BC view `w.toBC` of `M`'s content (`HasType` is BC subtyping of
`toBC`). This file states, upstream of the dispatcher:

* the class of subjects (`Env.TrigSubj_m466B`): a current-frame mutable borrow with a view, at a pin
  path pinnable for its initial lifetime's chain, the initial lifetime hidden and unprotected — every
  current-frame TR trigger is one;
* the cover (`Env.TrigCov_m466B`): every subject passes (R) or is covered
  (`Env.TrigCovAt_m466B`: a dead-good node at a VISIBLE prefix, G_vis — round m537A: no F_M —, and a
  res-good one, R_vis);
* the ORDERED steps (`Env.OrdStep_m466B`): walk steps keeping the cover (round m471B; round m466B
  asked them to keep the content view of every subject failing (R)). Every step the dispatcher takes
  is ordered (`Cleanup/TrigCovKit471.lean`, `reports/bc3-wB-m471.md`); the cover holds at the walk's
  start (`Call/Frame/TrigCovStart466.lean`), so it holds at every walk state.

Round m471B: the cover's subjects are narrowed to the IFR positions (the class of the TR triggers).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m466B): **a subject of the trigger cover** — a mutable borrow
    `MB(ℓ, α₀, some α, τ_p_0, τ_p, w)` at the path `π` of a CURRENT-frame binding named `x`, along a pin
    path pinnable for `α₀`'s chain, `α₀` hidden and unprotected (in `Γ`). -/
def Env.TrigSubj_m466B (Γ : BC.LftCtx) (Ω : Env) (π : Path) (x : String) (root : Value)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
    α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω

/-- Proof-only: **a view-pinnable subject of the trigger cover** — a mutable borrow
    `MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` at the path `π` of a current-frame binding named `x`, along
    a pin path pinnable for `a`'s chain, with `a` hidden and unprotected in `Γ`. -/
def Env.TrigSubjV_m625A (Γ : BC.LftCtx) (Ω : Env) (π : Path) (x : String) (root : Value)
    (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = a ∨ η ∈ Ω.chain a) π.projs ∧
    a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω

/-- Proof-only (round m466B; round m537A, `reports/bc3-wA-m537.md`, R-COV + P5a): **the cover of a
    subject** at the path `P` of `root` in the context `G`: a node at a VISIBLE prefix of `P` is
    dead-good (G_vis) and a node at a visible prefix of `P` is res-good (R_vis). Round m537A drops the
    former F_M disjunct (`M` forgettable): at the call-return End no relevant pinnable subject lies
    outside the destination's entry cover (`ReorgEnd.walkStartTrig_m466B`), so every walk-start subject
    is covered by G_vis, and every step keeps the cover disjunct-wise; R_vis is m534I's res-good twin
    (`BC.Ty.ResGood_m504B`, down-closed), carried by the same visible-node transport. -/
def Env.TrigCovAt_m466B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  (∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
      BC.Ty.DeadGood_m256A D Δ.toBC G n.toBC) ∧
    ∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
      BC.Ty.ResGood_m504B D Δ.toBC G n.toBC

/-- Proof-only (round m466B): **the trigger cover** — every subject of `Ω` passes (R) in `Γ^Ω` or is
    covered. Round m471B (`reports/bc3-wB-m471.md`): only the subjects at an IFR position
    (`Env.InsideFoldedRevealable_m140D`: the last opaque node above the subject is a fold not hiding
    `α₀`), the class of the walk's TR triggers. The ARB dispatch's steps may cross a failing
    subject directly in activated content (their purpose), but at its states every IFR subject
    passes (R) (`Env.FksV2RW_m140D`), so every step keeps this narrower cover. -/
def Env.TrigCov_m466B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    Ω.InsideFoldedRevealable_m140D π α₀ →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      Env.TrigCovAt_m466B D Δ (Env.hctx Γ Ω) root π.projs

/-- Proof-only (round m620A, `reports/bc3-wA-m620.md`; m614I / m616C C4): **the UNRESTRICTED trigger
    cover** — every subject of `Ω` (IFR or not, e.g. ARB-direct) passes (R) in `Γ^Ω` or is covered.
    It holds at the walk's start (`ReorgEnd.walkStartTrigAll_m620A`) and is kept by RC-W
    (`M620A.trigCovAll_rcw`). -/
def Env.TrigCovAll_m620A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      Env.TrigCovAt_m466B D Δ (Env.hctx Γ Ω) root π.projs

/-- Proof-only: **the unrestricted trigger cover for view-pinnable subjects** — every
    `Env.TrigSubjV_m625A` has a dead-good and res-good visible ancestor (`Env.TrigCovAt_m466B`). -/
def Env.TrigCovAllV_m625A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.TrigSubjV_m625A Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w →
    Env.TrigCovAt_m466B D Δ (Env.hctx Γ Ω) root π.projs

/-- The unrestricted cover gives the IFR one. -/
theorem Env.TrigCovAll_m620A.toTrigCov {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.TrigCovAll_m620A D Δ Γ Ω) : Env.TrigCov_m466B D Δ Γ Ω :=
  fun π x root ℓ α₀ α τ_p_0 τ_p w hs _ => h π x root ℓ α₀ α τ_p_0 τ_p w hs

/-- Proof-only (round m466B; round m471B): **an ordered step of the post-phase walk** — a walk step
    keeping the trigger cover. Round m466B asked the step to keep the content view of every subject
    failing (R); round m471B asks the cover itself, which every step the dispatcher takes is shown
    to keep (`Cleanup/TrigCovKit471.lean`: the subjects after the step are subjects before, at the
    same path, crossed only at a `deref`-prefix of the step's location, and every failing subject
    there has a dead-good node at a visible prefix). -/
def Env.OrdStep_m466B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  Env.PostWalkStep D Δ Γ Tr Ω Ω' ∧ (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω')

/-- An ordered walk is a walk. -/
theorem Env.OrdStep_m466B.reach {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Relation.ReflTransGen (Env.OrdStep_m466B D Δ Γ Tr) Ω Ω') :
    Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.1

/-- A revealable step is a pin step. -/
theorem Value.revealableChildAt_pin_m466B {v c : Value} {e : PathElem}
    (h : v.revealableChildAt e = some c) : v.pinChildAt e = some c := by
  unfold Value.revealableChildAt at h
  split at h
  next => exact h
  next =>
    unfold Value.upToFoldedChildAt at h
    split at h
    next => exact h
    next => exact h
    next => exact h
    next => exact h
    next => exact h
    next => exact h
    next => exact h
    next => exact h
    next => exact h
    next => cases h

/-- A revealable path is a pin path. -/
theorem Value.RevealableAlong.pinAlong_m466B : ∀ {v : Value} {P : PathElems},
    v.RevealableAlong P → v.PinAlong P
  | _, [], _ => trivial
  | _, _ :: _, h => by
      obtain ⟨c, hc, hP⟩ := Value.revealableAlong_cons.mp h
      exact ⟨c, Value.revealableChildAt_pin_m466B hc, Value.RevealableAlong.pinAlong_m466B hP⟩

end BorrowCheck.LLBCA

end

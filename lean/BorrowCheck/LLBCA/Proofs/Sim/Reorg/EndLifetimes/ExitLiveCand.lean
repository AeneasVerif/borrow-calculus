module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlShapes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCrossKeep133
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross

/-!
# The End exit's activated WRAP candidate (round m150D, plan P4 of `reports/bc3-wD-m147.md`)

The first mechanized slice of the residue row `Env.ActOtherOpen.rest` (a violator `M` below an
activated node `u`, on a loan-spine path `P'` of `u`'s content `c` that crosses loan nodes).
m147D (Checkpoint 3) designs the shared producer of the End exit and the fold pass: a
**candidate** is a node `n` at a prefix `P` of `P'` whose `⊥`-wrap passes two tests,
(R) the re-check of `u` against its stored type after the wrap and (K) every mutable borrow
crossed by `P` keeps its typings in every killed context of `Γ^Ω`
(`Env.ActWrapCand_m147D`, ported from `Tests/M147DClimbScratch.lean`). Here:

* `Env.ActWrapSide_m150D`: the two side clauses of `Env.ExitWrapStepAct` the candidate's test does
  not cover — the hard initial lifetimes along `P` frozen or hidden (P37) and, in an outer frame,
  no hard initial lifetime strictly above `n` (on a loan spine: no live reservation strictly
  above `n`, `Value.LoanSpineAlong.hardInitLfts_m83I`).
* `Env.ActHasCandAt_m150D`: "some prefix of `P'` carries a candidate with its side clauses";
  `Env.ActHasCandAt_m150D.deepest`: then there is a deepest one (`deepest_m147D`).
* `Env.ExitWrapStepAct.of_cand_m150D`: **a candidate is an `Env.ExitWrapStepAct` in the kept
  form** (the outer clause's second disjunct): its kill carry reads no residue row
  (`Env.ExitWrapStepAct.killCarry_m133A`, `Env.ActCrossKeptT_m131A.thaw_m147D`).
* `Env.fksFresh_actWrapKept_m150D`: **the fresh kill-steps of a kept activated WRAP**: below the
  `⊥` by the position transport (`Env.FksAt.insertBot_arlShapes`), at the crossed borrows by the
  kept typings (`Env.FksAt.of_retyped`), nothing else moves
  (`EnvWrite.mutBorrow_notKept_cases`, moved here from `ExitLive.lean`).

The walk outcome (`Env.WalkOutcome`'s WRAP disjunct) is assembled in `ExitLive.lean`
(`Env.exitLiveWalk_actCand_m150D`). Proof-only; no rule, invariant or definition of the
simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Where a mutable borrow not kept by a write is** (`EnvWrite.mutBorrow_kept_or_below`
    without the same-children premise): in the written value, or strictly above the write, below
    the content container `K`, a mutable borrow there before. (Round m150D: moved unchanged from
    `ExitLive.lean`.) -/
theorem EnvWrite.mutBorrow_notKept_cases {Ω Ω' : Env} {π : Path} {new root K : Value}
    {Q P : PathElems} {e₀ : PathElem} (hw : EnvWrite Ω π new Ω')
    (hl : Ω.lookup π.pos = some root)
    (hπ : π.projs = Q ++ e₀ :: P)
    (hK : Read root Q K) (hct : K.IsContentContainer) {q : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hr : EnvRead Ω' q (.mutBorrow ℓ β₀ β σ_0 σ u))
    (hnk : ¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ β₀ β σ_0 σ u₀) ∧ u.toBC = u₀.toBC) :
    (∃ S, q = π ++ S ∧ Read new S (.mutBorrow ℓ β₀ β σ_0 σ u)) ∨
      (q.pos = π.pos ∧ (∃ u₀, EnvRead Ω q (.mutBorrow ℓ β₀ β σ_0 σ u₀)) ∧
        ∃ S S', S ≠ [] ∧ π.projs = q.projs ++ S ∧ q.projs = Q ++ e₀ :: S') := by
  rcases hw.read_cases hr with ⟨-, h₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, old_q, hold, hwq⟩
  · exact absurd ⟨u, h₀, rfl⟩ hnk
  · exact .inl ⟨S, rfl, hn⟩
  · have hpos : q.pos = π.pos := by rw [hS]; rfl
    have hproj : π.projs = q.projs ++ S := by rw [hS]; rfl
    have hlq : Ω.lookup q.pos = some root := hpos ▸ hl
    have hrq : Read root q.projs old_q := by
      cases hold with
      | base hl' hr' =>
          rw [hlq] at hl'
          cases hl'
          exact hr'
    obtain ⟨e, S₁, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨u₀, rfl, hwu, rfl⟩ := Write.cons_inv_mutBorrow hwq
    refine .inr ⟨hpos, ⟨u₀, hold⟩, ?_⟩
    have hproj' := hproj
    rw [hπ] at hproj'
    rcases List.append_eq_append_iff.mp hproj' with ⟨a', hq', he⟩ | ⟨c', hQ, he⟩
    · cases a' with
      | nil =>
          exfalso
          simp only [List.append_nil] at hq'
          rw [hq'] at hrq
          cases Read.det hK hrq
          exact (show False from hct)
      | cons e' a'' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact ⟨_, a'', hSne, hproj, hq'⟩
    · exfalso
      cases c' with
      | nil =>
          simp only [List.append_nil] at hQ
          subst hQ
          cases Read.det hK hrq
          exact (show False from hct)
      | cons e' c'' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨K₁, hK₁, hK₁K⟩ := Read.split (hQ ▸ hK)
          cases Read.det hK₁ hrq
          obtain ⟨c₀, hc₀, hc₀K⟩ := Read.cons_iff.mp hK₁K
          simp only [Value.childAt, Option.some.injEq] at hc₀
          subst hc₀
          obtain ⟨K₀, K', hK₀, hwK, hwo⟩ := Write.split hwu
          cases Read.det hK₀ hc₀K
          obtain ⟨-, c', -, -, hwo₂⟩ := Write.split (π₀ := [e₀]) (π₁ := P) hwK
          have hKK : K'.toBC = K.toBC := Write.toBC_container hct hwo₂
          exact hnk ⟨u₀, hold, Write.toBC_congr hwo hc₀K hKK⟩

/-- **One candidate of the climb** (m147D, `Tests/M147DClimbScratch.lean`, ported unchanged): the
    `⊥`-wrap of the node `n` at `P` in the content `c` of the activated node read at `Q` in
    `root` (stored type `τ_s`), with the test (R) — the activated node's re-check after the wrap —
    and (K) — every mutable borrow crossed by `P` keeps its typings in every killed context of
    `Γ^Ω` (`Env.ActCrossKeptT_m131A` at the trivial class). -/
def Env.ActWrapCand_m147D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (c : Value) (τ_s : BC.Ty) (P : PathElems) (n : Value)
    (τ_b : BC.Ty) (c' : Value) : Prop :=
  c.LoanSpineAlong false P ∧ Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
  Forgettable D Δ (Env.hctx Γ Ω)
    (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) false n ∧
  CompatType D n τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
  /- (R) -/
  BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
  /- (K) -/
  Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P

/-- Proof-only (round m150D): **the side clauses of an activated WRAP that the candidate's test
    does not cover** (fields of `Env.ExitWrapStepAct`): when the binding `i` is in an outer
    frame, the hard initial lifetimes of the nodes of `P` (the wrapped node included) read along
    a forget-free prefix are frozen or hidden (P37), and no node strictly above the wrapped node
    has a hard initial lifetime (on a loan spine: no live reservation strictly above it).
    Round m527B: P37 is asked in an OUTER frame only, as in `Env.ExitWrapStepAct` since round
    m233A (its one reader there, `Env.OuterRevealedCovered`, is kept by a current-frame write
    without it; the fold pass's `Env.SimInvariant.actWrapKept_m152A` splits on the frame). So a
    live reservation crossed above the wrapped node in the CURRENT frame no longer blocks the
    pass's activated WRAP. (The End exit's current-frame row `Env.ActOtherOpen.rest` is not
    narrowed by this: its `hncR` already refutes every candidate with no side clause.) -/
def Env.ActWrapSide_m150D (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (c : Value) (P : PathElems) :
    Prop :=
  (Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read c P' y →
    c.ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
  (Ω.curFrame.bindings.length ≤ i →
    ∀ P' S y, P = P' ++ S → S ≠ [] → Read c P' y → y.hardInitLfts = ∅)

/-- Proof-only (round m150D): **some prefix of the violator's path `P'` (in the content `c` of the
    activated node `u` read at `Q` in the binding `i`) carries a candidate with its side clauses**.
    Its negation is the hypothesis `hnc` of the residue row `Env.ActOtherOpen.rest`. -/
def Env.ActHasCandAt_m150D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) (Q : PathElems) (u c : Value) (P' : PathElems) : Prop :=
  ∃ (P S : PathElems) (τ_s : BC.Ty) (n : Value) (τ_b : BC.Ty) (c' : Value),
    P' = P ++ S ∧ u.actStored = some τ_s ∧
    Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s P n τ_b c' ∧ Env.ActWrapSide_m150D Γ Ω i c P

/-- **The selection** (m147D, ported unchanged): among the prefixes of a path of length `m`, if one
    passes the test there is a deepest one. (The climb from `M`: test `m`, `m - 1`, …; stop at
    the first success.) -/
theorem deepest_m147D (good : Nat → Prop) (m : Nat) (h : ∃ k, k ≤ m ∧ good k) :
    ∃ k, k ≤ m ∧ good k ∧ ∀ j, k < j → j ≤ m → ¬ good j := by
  classical
  induction m with
  | zero =>
      obtain ⟨k, hk, hg⟩ := h
      exact ⟨k, hk, hg, fun j hkj hj => by omega⟩
  | succ m ih =>
      by_cases hg : good (m + 1)
      · exact ⟨m + 1, le_refl _, hg, fun j hkj hj => by omega⟩
      · obtain ⟨k, hk, hgk⟩ := h
        have hk' : k ≤ m := by
          rcases Nat.lt_or_ge k (m + 1) with h' | h'
          · omega
          · have : k = m + 1 := by omega
            exact absurd (this ▸ hgk) hg
        obtain ⟨k₀, hk₀, hg₀, hmax⟩ := ih ⟨k, hk', hgk⟩
        refine ⟨k₀, by omega, hg₀, fun j hkj hj => ?_⟩
        rcases Nat.lt_or_ge j (m + 1) with h' | h'
        · exact hmax j hkj (by omega)
        · have : j = m + 1 := by omega
          exact this ▸ hg

/-- **The deepest candidate** (round m150D, `deepest_m147D` at the prefix lengths): when some
    prefix of `P'` carries a candidate, one of maximal length does, and no longer prefix does. -/
theorem Env.ActHasCandAt_m150D.deepest {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root : Value} {Q : PathElems} {u c : Value} {P' : PathElems}
    (h : Env.ActHasCandAt_m150D D Δ Γ Ω i root Q u c P') :
    ∃ (P S : PathElems) (τ_s : BC.Ty) (n : Value) (τ_b : BC.Ty) (c' : Value),
      P' = P ++ S ∧ u.actStored = some τ_s ∧
      Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s P n τ_b c' ∧ Env.ActWrapSide_m150D Γ Ω i c P ∧
      ∀ (P₁ S₁ : PathElems), P' = P₁ ++ S₁ → P.length < P₁.length →
        ¬ ∃ (τ_s₁ : BC.Ty) (n₁ : Value) (τ_b₁ : BC.Ty) (c₁ : Value), u.actStored = some τ_s₁ ∧
          Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s₁ P₁ n₁ τ_b₁ c₁ ∧
          Env.ActWrapSide_m150D Γ Ω i c P₁ := by
  let good : Nat → Prop := fun k => ∃ (P S : PathElems) (τ_s : BC.Ty) (n : Value) (τ_b : BC.Ty)
    (c' : Value), P' = P ++ S ∧ P.length = k ∧ u.actStored = some τ_s ∧
    Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s P n τ_b c' ∧ Env.ActWrapSide_m150D Γ Ω i c P
  obtain ⟨P, S, τ_s, n, τ_b, c', hPS, hs, hcand, hside⟩ := h
  have hex : ∃ k, k ≤ P'.length ∧ good k :=
    ⟨P.length, by rw [hPS, List.length_append]; omega,
      P, S, τ_s, n, τ_b, c', hPS, rfl, hs, hcand, hside⟩
  obtain ⟨k, -, ⟨P₀, S₀, τ_s₀, n₀, τ_b₀, c₀, hPS₀, hlen₀, hs₀, hcand₀, hside₀⟩, hmax⟩ :=
    deepest_m147D good P'.length hex
  refine ⟨P₀, S₀, τ_s₀, n₀, τ_b₀, c₀, hPS₀, hs₀, hcand₀, hside₀, fun P₁ S₁ hPS₁ hlt hex₁ => ?_⟩
  obtain ⟨τ_s₁, n₁, τ_b₁, c₁, hs₁, hcand₁, hside₁⟩ := hex₁
  refine hmax P₁.length (by omega) (by rw [hPS₁, List.length_append]; omega) ?_
  exact ⟨P₁, S₁, τ_s₁, n₁, τ_b₁, c₁, hPS₁, rfl, hs₁, hcand₁, hside₁⟩

/-- **A candidate is an activated WRAP in the kept form** (round m150D): the candidate's data, the
    activated node's context (binding, folded spine, re-check context), its side clauses and a
    mutable borrow held by the wrapped node off a `⊥` (the measure) give an
    `Env.ExitWrapStepAct` whose outer clause is the kept disjunct; the dead-view crossing fact
    (F-H, `Env.WrapCrossHAtIn`) is (K) at the view `none` in `Γ.thaw^Ω`. -/
theorem Env.ExitWrapStepAct.of_cand_m150D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root out : Value} {Q : PathElems} {u c c' : Value} {τ_s : BC.Ty}
    {P : PathElems} {n : Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcand : Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s P n τ_b c')
    (hside : Env.ActWrapSide_m150D Γ Ω i c P)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    Env.ExitWrapStepAct D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hP, hrc, hwP, hforg, hcomp, hτb, hre, hkT⟩ := hcand
  obtain ⟨hP37, hhf⟩ := hside
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hnwf := Value.WellFormed.read_at_spine hrc (Value.actStored_wellFormed hs hc hwfK)
    (Value.LoanSpineAlong.foldedSpine P hP)
  have hcH : Env.WrapCrossHAtIn D Δ Ω c P n τ_b (Env.hctx Γ.thaw Ω) Γ.frozen := by
    intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hPe hr₁ hw₂ _ ht
    have hr₁' : Read c' P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
      Read.write_cross_m133A hr₁ (hPe ▸ hwP) hw₂
    exact hkT.thaw_m147D hhw (fun _ _ => True) P₁ P₂ ℓ α₀ none τ_p_0 τ_p w w' hPe hr₁ hr₁'
      trivial none ht
  exact ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hwP, hnwf, hforg, hcomp, hτb, hre, hP37, hmb, fun _ => hcH, hhf, .of_kept hkT, rfl⟩

/-- **The fresh kill-steps of a kept activated WRAP** (round m150D): the `⊥`-wrap of `n` at the
    loan-spine path `P` of the content `c` of the activated node read at `Q` in the binding `i`,
    keeping the hidden lifetimes and the anchor pairs, with every crossed borrow kept in every
    killed context of `Γ^Ω` (`hkT`), moves only the mutable borrows below the new `⊥` (their
    clauses at the old position, `Env.FksAt.insertBot_arlShapes`) and the crossed borrows (their
    clauses at the old current, transferred by `hkT`, `Env.FksAt.of_retyped`). -/
theorem Env.fksFresh_actWrapKept_m150D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out u c c' n : Value} {Q P : PathElems}
    {τ_s τ_b : BC.Ty}
    (hfks : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.FksAt D Δ Γ Ω q α₀ α τ_p w)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hrc : Read c P n) (hwP : Write c P (.bot (some n) τ_b) c')
    (hkT : Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) :
    Env.FksFresh D Δ Γ Ω (Ω.update i out) := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hPr : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hch : ∀ a, Env.chain Ω a = Env.chain (Ω.update i out) a :=
    Env.chain_congr_perm (fun z => by rw [hhid]) fun q => by rw [hanc]
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : u.IsContentContainer := (Value.actStored_contentContainer hs c').1
  have hwE : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ (.bot (some n) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  have hget₁ : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget₁]
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: P⟩ := fun ⟨x', v', hv', hvis'⟩ => by
    change Ω.bindings[i]? = _ at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    have h' := ((Read.visibleAlong_append hrK _).mp hvis').2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h'
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  intro q ℓ' β₀ β' σ_0 σ w hr hnk
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := P) rfl hrK hctK hr
      hnk with ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · /- below the new `⊥` -/
    cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e T =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            exact Env.FksAt.insertBot_arlShapes (.base hl hrAll) hwE hK hhid hanc hnvπ hfks hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hd
  · /- a crossed borrow: at `S'` of `c`, the write going through its current -/
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hproj hq'
    subst hqpos hq'
    have hPS : P = S' ++ S := by
      simp only [List.append_assoc, List.cons_append] at hproj
      exact (List.cons.inj (List.append_cancel_left hproj)).2
    have hrq : Read root (Q ++ .loan :: S') (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hrq' : Read out (Q ++ .loan :: S') (.mutBorrow ℓ' β₀ β' σ_0 σ w) := by
      cases hr with
      | base hl' hr' =>
          rw [hl₁] at hl'
          cases hl'
          exact hr'
    have hcS : Read c S' (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      obtain ⟨y, hy, hyr⟩ := hrq.split
      cases Read.det hy hrK
      obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
      rw [hc] at hc₁
      cases hc₁
      exact hcr
    /- the write below the crossed borrow -/
    rw [hPS] at hwAll
    have hwAll' : Write root ((Q ++ .loan :: S') ++ S) (.bot (some n) τ_b) out := by
      simpa only [List.append_assoc, List.cons_append] using hwAll
    obtain ⟨v₁, v₁', hr₁, hw₁, hw₂⟩ := Write.split hwAll'
    cases Read.det hr₁ hrq
    cases Read.det (Write.readback hw₂) hrq'
    obtain ⟨e, S₂, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨u₁, hu₁, hww, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    simp only [Value.mutBorrow.injEq] at hu₁
    obtain ⟨-, -, -, -, -, rfl⟩ := hu₁
    have hcS' : Read c' S' (.mutBorrow ℓ' β₀ β' σ_0 σ w) :=
      Read.write_cross_m133A hcS (hPS ▸ hwP) hww
    refine Env.FksAt.of_retyped (hfks _ ℓ' β₀ β' σ_0 σ u₀ hold)
      (Env.posKept_of_write hwE _ fun e' T hqe => ?_) hhid hK hPr
      (fun ho => by
        unfold Env.OutsideCurFrame at ho ⊢
        rw [Env.curFrame_bindings_length_update] at ho
        exact ho)
      (fun η hη => hch β₀ ▸ hη)
      (fun b ht => hkT S' S₂ ℓ' β₀ β' σ_0 σ u₀ w hPS hcS hcS' trivial b ht)
    have h₁ := congrArg (fun p : Path => p.projs.length) hqe
    simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
    have h₂ := congrArg List.length hPS
    simp only [List.length_append, List.length_cons] at h₂
    omega

end BorrowCheck.LLBCA

end
